/** names. every name stores a string (for me to read) and a symbol (for programs to read).
the symbols are useful when I want to avoid accidentally causing name collisions. */
export class Name {
    constructor(public name: string, public id: symbol = Symbol(name)) {}
    toString() { return this.name; }
}

/** terms, one of the fundamental part of the language. they're analogous to `Expression`s but they each come
with a type as well. the type has to be lazily evaluated, because EVERYTHING has a type, going on and on
infinitely without any base case... */
export abstract class Term {
    abstract toString(): string;
    /** which metavariables this term depends on (used for cycle detection, and maybe other stuff in the future) */
    abstract dependencies: ReadonlySet<symbol>;
    /** which regular variables this term depends on (also used for cycle detection, and maybe other stuff in the future) */
    abstract freeVariables: ReadonlySet<symbol>;
    /** returns `true` if this is definitionally equal to `other` */
    abstract isDefEq(other: Term, scopes: Scopes): boolean;
    /** determines the type of this value */
    abstract type(scopes: Scopes): Term;
    /** evaluates this term. this may be non-pure. by default it does nothing... */
    evaluate(vc: ValueContext): Term { return this; }
    /** Evaluate with access to ALL contexts. most classes won't care. */
    evaluateIn(scopes: Scopes) { return this.evaluate(scopes.vc); }
    /** turns this term into "weak head normal form", basically `evaluate` but it does a little more work */
    whnf(scopes: Scopes): Term {
        const evaluated = this.evaluateIn(scopes);
        if(evaluated == this) return this; // `evaluate` made no progress
        return evaluated.whnf(scopes);
    }
    /** ok, now REALLY normalize it. one step up from `whnf` */
    normalize(scopes: Scopes): Term {
        const head = this.whnf(scopes);
        if(head == this) return this; // `whnf` made no progress
        return head.normalize(scopes);
    }
    unifyInner(right: Term, scopes: Scopes) { return this.isDefEq(right, scopes); }
    /** attempt to make these definitionally equal by assigning metavariables. make sure you roll
    back if it doesn't work, or use `tryUnify()` instead */
    unify(other: Term, scopes: Scopes): boolean {
        const left = this.whnf(scopes), right = other.whnf(scopes);
        if(left == right) return true;
        // optimizing a common case (`isDefEq` is expensive on `PiType`)
        if(left instanceof PiType && right instanceof PiType) return left.unifyInner(right, scopes);
        // if they're already definitionally equal, no work is necessary
        if(left.isDefEq(right, scopes)) return true;
        // metavariables are weird so they get their own section.
        if(left instanceof Metavariable && right instanceof Metavariable && left.name.id == right.name.id) return true;
        if(left instanceof Metavariable && scopes.mc.assign(left, right)) return true;
        if(right instanceof Metavariable && scopes.mc.assign(right, left)) return true;
        if(left instanceof Call && left.tryUnifyMetaApplication(right, scopes)) return true;
        if(right instanceof Call && right.tryUnifyMetaApplication(left, scopes)) return true;
        // otherwise, call this term's specialized `unifyInner`
        return left.unifyInner(right, scopes);
    }
    /** attempt to make these definitionally equal by assigning metavariables, roll back on failure. */
    tryUnify(other: Term, scopes: Scopes) {
        return scopes.mc.transaction(() => this.unify(other, scopes));
    }
}

/** the universe type is special. it represents the "type of types". it turns out that it can't be its own
type, because that would cause Girard's paradox. however, since the universe level system is somewhat of its
own thing, I'll come back to it later. TODO: this. */
export class Universe extends Term {
    dependencies: ReadonlySet<symbol>;
    freeVariables: ReadonlySet<symbol>;
    /** TODO: make a better system to handle universe levels (universe level metavariables, etc etc) */
    constructor(public level = 0) { super(); this.dependencies = new Set(); this.freeVariables = new Set(); }
    toString() { return "Type " + this.level; }
    isDefEq(other: Term, scopes: Scopes) {
        const left = this.whnf(scopes), right = other.whnf(scopes);
        return left instanceof Universe && right instanceof Universe && left.level == right.level;
    }
    type() { return new Universe(this.level + 1); }
    override normalize() { return this; }
}

/** the type context stores variables and their assigned types. */
export class TypeContext {
    constructor(
        public map: Map<symbol, Term> = new Map(),
        public parent?: TypeContext,
        /** A lower-priority context used by overlays without copying the parent chain. */
        public fallback?: TypeContext
    ) {}
    get(id: symbol): Term | undefined {
        return this.map.get(id) ?? this.parent?.get(id) ?? this.fallback?.get(id);
    }
    has(id: symbol) { return this.get(id) != undefined; }
    extend(id: symbol, type: Term) { return new TypeContext(new Map([[id, type]]), this); }
    ids(): Set<symbol> {
        const result = new Set<symbol>();
        const pending: TypeContext[] = [this];
        const visited = new Set<TypeContext>();
        while(pending.length) {
            const current = pending.pop()!;
            if(visited.has(current)) continue;
            visited.add(current);
            for(const id of current.map.keys()) result.add(id);
            if(current.parent != undefined) pending.push(current.parent);
            if(current.fallback != undefined) pending.push(current.fallback);
        }
        return result;
    }
    containsContext(other: TypeContext) {
        // The common case is a direct parent chain; avoid building identifier sets.
        for(let current: TypeContext | undefined = this; current != undefined; current = current.parent) {
            if(current == other) return true;
        }
        const available = this.ids();
        for(const id of other.ids()) if(!available.has(id)) return false;
        return true;
    }
    overlayTypeContext(fallback: TypeContext): TypeContext {
        for(let current: TypeContext | undefined = this; current != undefined; current = current.parent) {
            if(current == fallback) return this;
        }
        // Preserve the caller's entire context chain as the higher-priority
        // branch, then consult the captured context only for missing IDs.
        return new TypeContext(new Map(), this, fallback);
    }
}
/** The value context stores local substitutions and global references. Global definitions are
kept separately so references can remain named until reduction explicitly unfolds them. */
export class ValueContext {
    constructor(
        public map: Map<symbol, Term> = new Map(),
        public parent?: ValueContext,
        /** definitions are kept separately from the references stored in `map` */
        public definitions: Map<symbol, Term> = new Map(),
        /** A lower-priority context used by overlays without copying the parent chain. */
        public fallback?: ValueContext
    ) {}
    get(id: symbol): Term | undefined {
        return this.map.get(id) ?? this.parent?.get(id) ?? this.fallback?.get(id);
    }
    getDefinition(id: symbol): Term | undefined {
        return this.definitions.get(id) ?? this.parent?.getDefinition(id) ?? this.fallback?.getDefinition(id);
    }
    /** ok I have to admit I just looked this one up.
    it's apparently more efficient than just generating the whole array and then returning it,
    presumably because there's not always a need to return the whole array */
    *frames(): IterableIterator<ValueContext> {
        const pending: ValueContext[] = [this];
        const visited = new Set<ValueContext>();
        while(pending.length) {
            const current = pending.pop()!;
            if(visited.has(current)) continue;
            visited.add(current);
            yield current;
            if(current.fallback != undefined) pending.push(current.fallback);
            if(current.parent != undefined) pending.push(current.parent);
        }
    }
    containsContext(other: ValueContext) {
        for(let current: ValueContext | undefined = this; current != undefined; current = current.parent) {
            if(current == other) return true;
        }
        const values = new Set<symbol>();
        const definitions = new Set<symbol>();
        const pending: ValueContext[] = [this];
        const visited = new Set<ValueContext>();
        while(pending.length) {
            const current = pending.pop()!;
            if(visited.has(current)) continue;
            visited.add(current);
            for(const id of current.map.keys()) values.add(id);
            for(const id of current.definitions.keys()) definitions.add(id);
            if(current.parent != undefined) pending.push(current.parent);
            if(current.fallback != undefined) pending.push(current.fallback);
        }
        const pendingOther: ValueContext[] = [other];
        const visitedOther = new Set<ValueContext>();
        while(pendingOther.length) {
            const current = pendingOther.pop()!;
            if(visitedOther.has(current)) continue;
            visitedOther.add(current);
            for(const id of current.map.keys()) if(!values.has(id)) return false;
            for(const id of current.definitions.keys()) if(!definitions.has(id)) return false;
            if(current.parent != undefined) pendingOther.push(current.parent);
            if(current.fallback != undefined) pendingOther.push(current.fallback);
        }
        return true;
    }
    extend(id: symbol, value: Term) { return new ValueContext(new Map([[id, value]]), this); }
    extendConstant(id: symbol, constant: Constant, definition: Term) {
        return new ValueContext(new Map([[id, constant]]), this, new Map([[id, definition]]));
    }
    overlayValueContext(fallback: ValueContext): ValueContext {
        for(let current: ValueContext | undefined = this; current != undefined; current = current.parent) {
            if(current == fallback) return this;
        }
        return new ValueContext(new Map(), this, new Map(), fallback);
    }
    overlayDefinitions(fallback: ValueContext): ValueContext {
        if(this == fallback) return this;
        const definitions = new Map<symbol, Term>();
        const pending = [fallback, this];
        const visited = new Set<ValueContext>();
        while(pending.length) {
            const current = pending.pop()!;
            if(visited.has(current)) continue;
            visited.add(current);
            for(const [id, definition] of current.definitions) {
                if(!definitions.has(id)) definitions.set(id, definition);
            }
            if(current.fallback != undefined) pending.push(current.fallback);
            if(current.parent != undefined) pending.push(current.parent);
        }
        return new ValueContext(new Map(this.map), this.parent, definitions, this.fallback);
    }
}
/** the meta context stores metavariables' assigned values (if they have them). */
export class MetaContext {
    private map = new Map<symbol, Term>();
    private dependencies = new Map<symbol, Set<symbol>>();
    private declarations = new Map<symbol, Metavariable>();
    variableAliases = new Map<symbol, {fresh: Variable; originals: Variable[]}>();
    register(meta: Metavariable) {
        const id = meta.name.id;
        if(this.declarations.has(id)) throw new Error(`Metavariable ${meta.toString()} is already registered`);
        this.declarations.set(id, meta);
        this.dependencies.set(id, new Set());
    }
    get(id: symbol) { return this.map.get(id); }
    getDeclaration(id: symbol) { return this.declarations.get(id); }
    getAllDeclarations(): Metavariable[] { return [...this.declarations.values()]; }
    /** imports only reachable and solved metavariables */
    importSolved(source: MetaContext, roots: Iterable<symbol>) {
        const pending = [...roots];
        const imported = new Map<symbol, {declaration: Metavariable; solution: Term; dependencies: Set<symbol>}>();
        while(pending.length) {
            const id = pending.pop()!;
            if(imported.has(id)) continue;
            if(this.declarations.has(id)) {
                const declaration = source.getDeclaration(id);
                const solution = source.get(id);
                if(declaration == undefined || solution == undefined || this.declarations.get(id) != declaration || this.map.get(id) != solution) {
                    throw new Error(`Cannot import compiled metavariable ${declaration?.toString() ?? String(id)} because it conflicts with an existing declaration`);
                }
                continue;
            }
            const declaration = source.getDeclaration(id);
            if(declaration == undefined) {
                throw new Error(`Compiled library term depends on unregistered metavariable ${String(id)}`);
            }
            const solution = source.get(id);
            if(solution == undefined) {
                throw new Error(`Compiled library contains unresolved metavariable ${declaration.toString()}`);
            }
            const dependencies = new Set(source.dependenciesOf(id));
            imported.set(id, {declaration, solution, dependencies});
            for(const dependency of declaration.expectedType.dependencies) pending.push(dependency);
            for(const dependency of solution.dependencies) pending.push(dependency);
            for(const dependency of dependencies) pending.push(dependency);
        }

        for(const [id, entry] of imported) {
            this.declarations.set(id, entry.declaration);
            this.map.set(id, entry.solution);
            this.dependencies.set(id, new Set(entry.dependencies));
        }
    }
    dependsOn(start: symbol, target: symbol, visited = new Set<symbol>()): boolean {
        if(start == target) return true;
        if(visited.has(start)) return false;
        visited.add(start);
        return Array.from(this.dependencies.get(start)?.values() ?? []).some(d => this.dependsOn(d, target, visited));
    }
    dependenciesOf(id: symbol): ReadonlySet<symbol> {
        return this.dependencies.get(id) ?? new Set();
    }
    /** determines whether an assignment is valid without actually doing it */
    canAssign(meta: Metavariable, solution: Term) {
        const id = meta.name.id;
        if(this.declarations.get(id) != meta) return false;
        if(this.map.has(id)) return false;
        if(Array.from(solution.freeVariables.values()).some(vid => !meta.localTC.has(vid))) return false;
        for(const dependency of solution.dependencies) {
            const dependencyMeta = this.declarations.get(dependency);
            if(this.dependsOn(dependency, id)) return false;
            else if(dependencyMeta == undefined) return false;
            else if(!meta.localTC.containsContext(dependencyMeta.localTC)) return false;
        }
        const localScopes: Scopes = {tc: meta.localTC, vc: meta.localVC, mc: this};
        const actualType = solution.type(localScopes);
        const expectedType = meta.expectedType.evaluate(meta.localVC);
        return actualType.isDefEq(expectedType, localScopes);
    }
    /** temporarily record aliases for given variables */
    withVariableAliases<T>(fresh: Variable, originals: readonly Variable[], action: () => T): T {
        const id = fresh.name.id;
        const previous = this.variableAliases.get(id);
        const unique = [...new Map(originals.map(variable => [variable.name.id, variable])).values()];
        this.variableAliases.set(id, {fresh, originals: unique});
        try {
            return action();
        } finally {
            if(previous == undefined) this.variableAliases.delete(id);
            else this.variableAliases.set(id, previous);
        }
    }
    /** commits a new assignment if it is valid, returns `false` if not */
    assign(meta: Metavariable, solution: Term) {
        const id = meta.name.id;
        let candidate = solution;
        for(const {fresh, originals} of this.variableAliases.values()) {
            if(!candidate.freeVariables.has(fresh.name.id)) continue;
            const available = originals.filter(variable => meta.localTC.has(variable.name.id));
            const alreadyMapped = available.filter(variable => {
                const value = meta.localVC.get(variable.name.id);
                return value instanceof Variable && value.name.id == fresh.name.id;
            });
            // there must be exactly one possibility for assigning to work
            const original = alreadyMapped.length == 1
                ? alreadyMapped[0]
                : available.length == 1 ? available[0] : undefined;
            if(original == undefined) continue;
            const replacement = new Variable(original.name, original.declaredType);
            const localScopes: Scopes = {
                tc: meta.localTC,
                vc: new ValueContext(new Map([[fresh.name.id, replacement]]), meta.localVC),
                mc: this
            };
            candidate = candidate.evaluateIn(localScopes);
        }

        if(!this.canAssign(meta, candidate)) return false;
        this.map.set(id, candidate);
        this.dependencies.set(id, new Set(candidate.dependencies));
        return true;
    }
    /** save a copy of this `MetaContext` to be restored later in case of failure */
    snapshot(): MetaSnapshot {
        return {
            solutions: new Map(this.map),
            dependencies: new Map([...this.dependencies].map(([id, deps]) => [id, new Set(deps)]))
        };
    }
    /** restore the earlier snapshot */
    restore(snapshot: MetaSnapshot) {
        this.map = new Map(snapshot.solutions);
        this.dependencies = new Map([...snapshot.dependencies].map(([id, deps]) => [id, new Set(deps)]));
    }
    /** combination of `snapshot` and `restore`. calls a function, undoing its changes if it returns
    `false` or an error */
    transaction(action: () => boolean): boolean {
        const before = this.snapshot();
        try {
            const result = action();
            if(!result) this.restore(before);
            return result;
        } catch(error) {
            this.restore(before);
            throw error;
        }
    }
    /** helper for showing which metavariables haven't been solved yet */
    findUnsolvedMetavariables(terms: Term[]): Metavariable[] {
        const pending: symbol[] = [];
        for(const term of terms) pending.push(...term.dependencies);
        const visited = new Set<symbol>(), found = new Map<symbol, Metavariable>();
        while(pending.length) {
            const id = pending.pop()!;
            if(visited.has(id)) continue; else visited.add(id);
            const declaration = this.getDeclaration(id);
            if(declaration == undefined) continue;
            else if(this.get(id) == undefined) found.set(id, declaration);
            for(const dependency of this.dependenciesOf(id)) pending.push(dependency);
            for(const dependency of declaration.expectedType.dependencies) pending.push(dependency);
        }
        return [...found.values()];
    }
    formatTerm(term: Term) {
        const resolving = new Set<symbol>();
        const mc = this;
        function render(current: Term): string {
            let result = current.toString();
            for(const id of current.dependencies) {
                const declaration = mc.getDeclaration(id);
                const solution = mc.get(id);
                if(declaration == undefined || solution == undefined || resolving.has(id)) continue;
                resolving.add(id);
                const replacement = render(solution);
                resolving.delete(id);
                result = declaration.replaceMetaToken(result, replacement);
            }
            return result;
        }
        return render(term);
    }
    formatMetavariables(text: string) {
        let result = text;
        const declarations = [...this.getAllDeclarations()].sort((a, b) => b.toString().length - a.toString().length);
        for(const declaration of declarations) {
            if(this.get(declaration.name.id) == undefined) continue;
            result = declaration.replaceMetaToken(result, this.formatTerm(declaration));
        }
        return result;
    }
}
/** sometimes the `MetaContext` needs to be reverted to its previous state after a partial assignment */
interface MetaSnapshot {
    solutions: Map<symbol, Term>;
    dependencies: Map<symbol, Set<symbol>>;
}

/** all scopes combined into one! the ultimate scope! */
export interface Scopes { tc: TypeContext; vc: ValueContext; mc: MetaContext; }
export const emptyScopes: () => Scopes = () => ({tc: new TypeContext(), vc: new ValueContext(), mc: new MetaContext()})
function overlayScopes(scopes: Scopes, captured: Scopes): Scopes {
    return {
        tc: scopes.tc.overlayTypeContext(captured.tc),
        vc: scopes.vc.overlayValueContext(captured.vc),
        mc: scopes.mc
    };
}

/** metavariables, probably the part of this that I've rewritten the most times. they're complicated!
metavariables hold the `Environment` in which they were defined, because they can only reference
those. wouldn't want something to go out of scope before it gets resolved... */
export class Metavariable extends Term {
    dependencies: ReadonlySet<symbol>;
    freeVariables: ReadonlySet<symbol>;
    constructor(public name: Name, public expectedType: Term, public localTC: TypeContext, public localVC: ValueContext) {
        super();
        this.dependencies = new Set([this.name.id, ...this.expectedType.dependencies]);
        this.freeVariables = new Set(this.expectedType.freeVariables);
    }
    toString() { return "?" + this.name.name; }
    isDefEq(other: Term, scopes: Scopes) {
        const left = this.whnf(scopes), right = other.whnf(scopes);
        if(left != this || right != other) return left.isDefEq(right, scopes);
        else return right instanceof Metavariable && this.name.id == right.name.id;
    }
    type() { return this.expectedType; }
    private solutionScopes(scopes: Scopes): Scopes | undefined {
        const declaration = scopes.mc.getDeclaration(this.name.id);
        if(declaration == undefined) throw new Error(`Metavariable ${this.name.name} is not registered`);
        const values = new Map<symbol, Term>();
        const definitions = new Map<symbol, Term>();
        for(const current of scopes.vc.frames()) {
            for(const [variable, value] of current.map) {
                if(!values.has(variable)) values.set(variable, value);
            }
            for(const [id, definition] of current.definitions) {
                if(!definitions.has(id)) definitions.set(id, definition);
            }
        }
        for(const current of declaration.localVC.frames()) {
            for(const [variable, value] of current.map) {
                if(!values.has(variable)) values.set(variable, value);
            }
            for(const [id, definition] of current.definitions) {
                if(!definitions.has(id)) definitions.set(id, definition);
            }
        }
        let localTC = declaration.localTC;
        for(const {fresh, originals} of scopes.mc.variableAliases.values()) {
            const available = originals.filter(variable => declaration.localTC.has(variable.name.id));
            const alreadyMapped = available.filter(variable => {
                const value = declaration.localVC.get(variable.name.id);
                return value instanceof Variable && value.name.id == fresh.name.id;
            });
            const original = alreadyMapped.length == 1
                ? alreadyMapped[0]
                : available.length == 1 ? available[0] : undefined;
            if(original == undefined) continue;
            values.set(original.name.id, fresh);
            localTC = localTC.extend(fresh.name.id, original.declaredType);
        }
        return {...scopes, tc: localTC, vc: new ValueContext(values, undefined, definitions)};
    }
    override evaluateIn(scopes: Scopes): Term {
        const solution = scopes.mc.get(this.name.id);
        if(solution == undefined) return this;
        return solution.evaluateIn(this.solutionScopes(scopes)!);
    }
    override whnf(scopes: Scopes): Term {
        const evaluated = this.evaluateIn(scopes);
        return evaluated == this ? this : evaluated.whnf(scopes);
    }
    replaceMetaToken(text: string, replacement: string): string {
        const escaped = this.toString().replace(/[.*+?^${}()|[\]\\]/g, "\\$&");
        return text.replace(new RegExp(`${escaped}(?![\\w])`, "g"), () => replacement);
    }
    static fresh(expectedType: Term, scopes: Scopes) {
        const meta = new Metavariable(new Name(`m${nextMetaId++}`), expectedType, scopes.tc, scopes.vc);
        scopes.mc.register(meta);
        return meta;
    }
}
let nextMetaId = 0; // increment when a metavariable is created
export function resetMetaCounter() { nextMetaId = 0; }

/** regular variables. these are a little bit simpler than the meta kind. */
export class Variable extends Term {
    dependencies: ReadonlySet<symbol>;
    freeVariables: ReadonlySet<symbol>;
    constructor(public name: Name, public declaredType: Term) {
        super();
        // analogous to `Metavariable`...
        this.dependencies = new Set(this.declaredType.dependencies);
        this.freeVariables = new Set([this.name.id, ...this.declaredType.freeVariables]);
    }
    toString() { return this.name.name; }
    isDefEq(other: Term, scopes: Scopes) {
        const left = this.whnf(scopes), right = other.whnf(scopes);
        if(left instanceof Variable && right instanceof Variable) {
            return left.name.id == right.name.id;
        }
        else if(left instanceof Variable || right instanceof Variable) {
            return false; // if one is a variable, and the other isn't, then they're not `defEq`
        }
        // the variables both evaluated into non-variable things, so let's check those
        return left.isDefEq(right, scopes);
    }
    type(scopes: Scopes) { return this.declaredType.evaluateIn(scopes); }
    override evaluate(vc: ValueContext): Term { return vc.get(this.name.id) ?? this; }
    /** add this variable and its types to the scope list */
    addTo(scopes: Scopes): Scopes {
        return {
            ...scopes,
            tc: scopes.tc.extend(this.name.id, this.declaredType),
            vc: scopes.vc.extend(this.name.id, this)
        };
    }
    override whnf(scopes: Scopes): Term {
        const id = this.name.id, value = this.evaluateIn(scopes);
        if(value == this) return this;
        else if(value instanceof Constant) return value.whnf(scopes);
        else if(value instanceof Variable && value.name.id == id) return value;
        else return value.whnf(scopes);
    }
    override normalize(scopes: Scopes): Term {
        const head = this.whnf(scopes);
        if(head instanceof Variable && head.name.id == this.name.id) return head;
        return head.normalize(scopes);
    }
}

/** something I don't really feel like unfolding */
export class Constant extends Variable {
    constructor(name: Name, declaredType: Term) {
        super(name, declaredType);
        this.freeVariables = new Set(declaredType.freeVariables);
    }
    override type(scopes: Scopes): Term {
        return (scopes.tc.get(this.name.id) ?? this.declaredType).evaluateIn(scopes);
    }
    override evaluate(): Term {
        return this;
    }
    override whnf(scopes: Scopes): Term {
        const definition = scopes.vc.getDefinition(this.name.id);
        if(definition == undefined) return this;
        const unfolded = definition.evaluateIn(scopes);
        return unfolded == this ? this : unfolded.whnf(scopes);
    }
}

/** install a constant into a scope without prematurely evaluating it */
export function installConstant(scopes: Scopes, name: Name, declaredType: Term, definition: Term) {
    if(scopes.tc.has(name.id)) throw new Error(`Name ${name.name} is already defined`);
    const closedType = declaredType.evaluateIn(scopes);
    const closedDefinition = definition.evaluateIn(scopes);
    const constant = new Constant(name, closedType);
    return {
        constant,
        scopes: {
            ...scopes,
            tc: scopes.tc.extend(name.id, closedType),
            vc: scopes.vc.extendConstant(name.id, constant, closedDefinition)
        }
    };
}

export interface TermMetadata {
    dependencies: ReadonlySet<symbol>;
    freeVariables: ReadonlySet<symbol>;
}
export function captureMetadata(
    sourceDependencies: ReadonlySet<symbol>,
    sourceFreeVariables: ReadonlySet<symbol>,
    ctx: ValueContext,
    bound?: symbol
): TermMetadata {
    const dependencies = new Set(sourceDependencies), freeVariables = new Set<symbol>();
    const visiting = new Set<symbol>(), visited = new Set<symbol>();
    function visit(id: symbol): void {
        if(id == bound) return;
        if(visiting.has(id)) { freeVariables.add(id); return; } // a cycle!
        if(visited.has(id)) return;
        const value = ctx.get(id);
        if(value == undefined) { freeVariables.add(id); visited.add(id); return; }
        visiting.add(id);
        // include its dependencies...
        for(const d of value.dependencies) { dependencies.add(d); }
        // ...and recursively visit its free variables
        for(const nested of value.freeVariables) { visit(nested); }
        // finished!
        visiting.delete(id);
        visited.add(id);
    }
    for(const id of sourceFreeVariables) { visit(id); }
    return {dependencies, freeVariables};
}

/** closures hold an expression, its `ValueContext`, and the name of an argument waiting to be bound.
you can then call `apply` to bind the argument and resolve the term. closures can have whatever `compute`
you want, but usually it's something like `env => something.something(env)` */
export class Closure implements TermMetadata {
    private readonly metadata: TermMetadata;
    constructor(
        public binder: Name,
        public compute: (env: ValueContext) => Term,
        public ctx: ValueContext,
        source: TermMetadata
    ) {
        this.metadata = captureMetadata(source.dependencies, source.freeVariables, ctx, binder.id);
    }
    get dependencies() { return this.metadata.dependencies; }
    get freeVariables() { return this.metadata.freeVariables; }
    toString() { return this.compute(this.ctx).toString(); }
    getEnv(argument: Term, baseCtx = this.ctx) { return baseCtx.extend(this.binder.id, argument); }
    apply(argument: Term, baseCtx = this.ctx) { return this.compute(this.getEnv(argument, baseCtx)); }
    onVariable(neutral: Variable) {
        const baseCtx = this.ctx.extend(neutral.name.id, neutral);
        return this.apply(neutral, baseCtx);
    }
}

/** variant of `Closure` that captures the FULL scope */
export class TypeClosure implements TermMetadata {
    private readonly metadata: TermMetadata;
    constructor(
        public binder: Name,
        public inType: Term,
        public compute: (scopes: Scopes) => Term,
        public scopes: Scopes,
        source: TermMetadata
    ) {
        this.metadata = captureMetadata(source.dependencies, source.freeVariables, scopes.vc, binder.id);
    }
    get dependencies() { return this.metadata.dependencies; }
    get freeVariables() { return this.metadata.freeVariables; }
    toString() { return this.compute(this.getScopes(new Variable(this.binder, this.inType))).toString(); }
    getScopes(argument: Term, baseScopes = this.scopes): Scopes {
        return {
            ...baseScopes,
            tc: baseScopes.tc.extend(this.binder.id, this.inType),
            vc: baseScopes.vc.extend(this.binder.id, argument)
        };
    }
    apply(argument: Term, baseScopes = this.scopes) { return this.compute(this.getScopes(argument, baseScopes)); }
    onVariable(neutral: Variable, baseScopes = this.scopes) { return this.apply(neutral, baseScopes); }
}

export class PiType extends Term {
    protected universeSort(scopes: Scopes) {
        const baseScopes = this.outType.scopes;
        const currentScopes: Scopes = {
            ...baseScopes,
            ...scopes,
            tc: baseScopes.tc,
            vc: baseScopes.vc
        };
        const domain = this.inType.evaluate(currentScopes.vc);
        const domainSort = domain.type(currentScopes).whnf(currentScopes);
        if(!(domainSort instanceof Universe)) {
            throw new Error(`Expected function domain to be a type, but it was ${domain.toString()}`);
        }
        const fresh = new Variable(new Name(`_${this.binder.name}`), domain);
        const codomain = this.outType.apply(fresh, currentScopes);
        const codomainSort = codomain.type(this.outType.getScopes(fresh, currentScopes)).whnf(this.outType.getScopes(fresh, currentScopes));
        if(!(codomainSort instanceof Universe)) {
            throw new Error(`Expected function codomain to be a type, but it was ${codomain.toString()}`);
        }
        return new Universe(Math.max(domainSort.level, codomainSort.level));
    }
    ownDependencies: ReadonlySet<symbol>;
    ownFreeVars: ReadonlySet<symbol>;
    constructor(public binder: Name, public inType: Term, public outType: TypeClosure, public implicit = false) {
        super();
        this.ownDependencies = new Set([...this.inType.dependencies, ...this.outType.dependencies]);
        this.ownFreeVars = new Set([...this.inType.freeVariables, ...this.outType.freeVariables]);
    }
    get dependencies() { return this.ownDependencies; }
    get freeVariables() { return this.ownFreeVars; }
    toString() { return `${this.implicit ? "{" : "("}${this.binder.name} : ${this.inType.toString()}${this.implicit ? "}" : ")"} → ${this.outType.toString()}`; }
    private comparisonScopes(scopes: Scopes): Scopes {
        return overlayScopes(scopes, this.outType.scopes);
    }
    private instantiateCodomain(argument: Term, baseScopes: Scopes): Term {
        const innerScopes = this.outType.getScopes(argument, baseScopes);
        return this.outType.compute(innerScopes).evaluateIn(innerScopes);
    }
    private comparePiType(other: Term, scopes: Scopes, unify: boolean): boolean {
        const left = this.whnf(scopes), right = other.whnf(scopes);
        if(!(left instanceof PiType && right instanceof PiType)) return false;
        if(left.implicit != right.implicit) return false;

        const leftOuterScopes = left.comparisonScopes(scopes);
        const rightOuterScopes = right.comparisonScopes(scopes);
        const leftDomain = left.inType.evaluateIn(leftOuterScopes);
        const rightDomain = right.inType.evaluateIn(rightOuterScopes);
        const domainsMatch = unify
            ? leftDomain.unify(rightDomain, scopes)
            : leftDomain.isDefEq(rightDomain, scopes);
        if(!domainsMatch) return false;

        const fresh = new Variable(new Name(`_${left.binder.name}`), leftDomain);
        const freshScopes = fresh.addTo(scopes);
        const comparisonScopes: Scopes = {
            tc: freshScopes.tc
                .extend(left.binder.id, leftDomain)
                .extend(right.binder.id, leftDomain),
            vc: freshScopes.vc
                .extend(left.binder.id, fresh)
                .extend(right.binder.id, fresh),
            mc: scopes.mc
        };
        const leftBinder = new Variable(left.binder, leftDomain);
        const rightBinder = new Variable(right.binder, rightDomain);

        return scopes.mc.withVariableAliases(fresh, [leftBinder, rightBinder], () => {
            const leftCodomainScopes = left.comparisonScopes(comparisonScopes);
            const rightCodomainScopes = right.comparisonScopes(comparisonScopes);
            const leftCodomain = left.instantiateCodomain(fresh, leftCodomainScopes);
            const rightCodomain = right.instantiateCodomain(fresh, rightCodomainScopes);
            if(leftCodomain == rightCodomain) return true;
            return unify
                ? leftCodomain.unify(rightCodomain, comparisonScopes)
                : leftCodomain.isDefEq(rightCodomain, comparisonScopes);
        });
    }
    isDefEq(other: Term, scopes: Scopes) {
        return this.comparePiType(other, scopes, false);
    }
    type(scopes: Scopes) { return this.universeSort(scopes); }
    override evaluate(vc: ValueContext) { return this.evaluateIn({...this.outType.scopes, vc}); }
    override evaluateIn(scopes: Scopes) {
        const capturedScopes: Scopes = {...this.outType.scopes, ...scopes};
        return new ClosedPiType(
            this.binder,
            this.inType.evaluateIn(scopes),
            new TypeClosure(
                this.binder,
                this.inType,
                innerScopes => this.outType.compute(innerScopes),
                capturedScopes,
                this.outType
            ),
            capturedScopes,
            this.implicit
        );
    }
    override normalize(scopes: Scopes) {
        const baseScopes = this.outType.scopes;
        const normalizedInput = this.inType.normalize(baseScopes);
        const normalizedOutput = new TypeClosure(
            this.binder,
            normalizedInput,
            innerScopes => {
                const original = this.outType.compute(innerScopes);
                return original.normalize(innerScopes);
            },
            baseScopes,
            this.outType
        );
        return new PiType(this.binder, normalizedInput, normalizedOutput, this.implicit);
    }
    override unifyInner(right: Term, scopes: Scopes) {
        return this.comparePiType(right, scopes, true);
    }
}
/** ...and once they're `evaluate`d, they capture their context */
export class ClosedPiType extends PiType {
    private readonly capturedMetadata: TermMetadata;
    constructor(binder: Name, inType: Term, outType: TypeClosure, public myScopes: Scopes, implicit = false) {
        super(binder, inType, outType, implicit);
        this.capturedMetadata = captureMetadata(
            new Set([...inType.dependencies, ...outType.dependencies]),
            new Set([...inType.freeVariables, ...outType.freeVariables]),
            myScopes.vc,
            binder.id
        );
    }
    override get dependencies() { return this.capturedMetadata.dependencies; }
    override get freeVariables() { return this.capturedMetadata.freeVariables; }
    override type(scopes: Scopes) {
        return this.universeSort({...scopes, ...this.myScopes, mc: scopes.mc});
    }
    override evaluate() { return this; }
    override evaluateIn(scopes: Scopes) {
        // if a free variable has a different value, add its new value to the scope
        const hasSubstitution = [...this.freeVariables].some(id => {
            const replacement = scopes.vc.get(id);
            if(!(replacement instanceof Variable)) return false;
            const captured = this.myScopes.vc.get(id);
            const differsFromCapture = replacement != captured && !(
                captured instanceof Variable && replacement.name.id == captured.name.id
            );
            if(!differsFromCapture) return false;
            return [...scopes.mc.variableAliases.values()].some(({fresh, originals}) =>
                fresh.name.id == replacement.name.id &&
                originals.some(original => original.name.id == id)
            );
        });
        if(!hasSubstitution) return this;
        const rebasedScopes = overlayScopes(scopes, this.myScopes);
        const rebasedInput = this.inType.evaluateIn(rebasedScopes);
        const rebasedOutput = new TypeClosure(
            this.binder,
            rebasedInput,
            innerScopes => this.outType.compute(innerScopes).evaluateIn(innerScopes),
            rebasedScopes,
            this.outType
        );
        return new ClosedPiType(this.binder, rebasedInput, rebasedOutput, rebasedScopes, this.implicit);
    }
    override normalize(scopes: Scopes): PiType {
        const rebased = this.evaluateIn(scopes);
        if(rebased !== this) return rebased.normalize(scopes);
        const baseScopes = {...this.myScopes, mc: scopes.mc};
        const normalizedInput = this.inType.normalize(baseScopes);
        const normalizedOutput = new TypeClosure(
            this.binder,
            normalizedInput,
            innerScopes => this.outType.compute(innerScopes).evaluateIn(innerScopes).normalize(innerScopes),
            baseScopes,
            this.outType
        );
        return new ClosedPiType(this.binder, normalizedInput, normalizedOutput, baseScopes, this.implicit);
    }
}

/** dependent functions */
export class Pi extends Term {
    ownDependencies: ReadonlySet<symbol>;
    ownFreeVars: ReadonlySet<symbol>;
    constructor(public binder: Name, public inType: Term, public body: Term, public implicit = false) {
        super();
        this.ownDependencies = new Set([...this.inType.dependencies, ...this.body.dependencies]);
        this.ownFreeVars = new Set([...this.inType.freeVariables, ...Array.from(this.body.freeVariables.values()).filter(x => x != this.binder.id)]);
    }
    get dependencies() { return this.ownDependencies; }
    get freeVariables() { return this.ownFreeVars; }
    toString() { return `${this.implicit ? "{" : "("}${this.binder.name} : ${this.inType.toString()}${this.implicit ? "}" : ")"} ⇒ ${this.body.toString()}`; }
    isDefEq(other: Term, scopes: Scopes) {
        const left = this.whnf(scopes), right = other.whnf(scopes);
        if(!(left instanceof Pi && right instanceof Pi)) return false;
        else if(!left.inType.isDefEq(right.inType, scopes)) return false;
        const fresh = new Variable(new Name(`_${left.binder.name}`), left.inType);
        const scopes2 = fresh.addTo(scopes);
        const leftClosure = left.closure(scopes.vc), rightClosure = right.closure(scopes.vc);
        const leftBody = leftClosure.onVariable(fresh), rightBody = rightClosure.onVariable(fresh);
        return leftBody.isDefEq(rightBody, scopes2);
    }
    type(scopes: Scopes) {
        const domain = this.inType.evaluate(scopes.vc);
        const outType = new TypeClosure(
            this.binder,
            domain,
            innerScopes => this.body.type(innerScopes),
            scopes,
            this.body
        );
        return new ClosedPiType(this.binder, domain, outType, scopes, this.implicit);
    }
    /** constructs a closure, usually as a fallback for `ClosedPi.closure` */
    closure(fallbackCtx: ValueContext) {
        return new Closure(this.binder, env => this.body.evaluate(env), fallbackCtx, this.body);
    }
    /** prefer `evaluateIn` when possible. */
    override evaluate(vc: ValueContext) {
        return this.evaluateIn({tc: new TypeContext(), vc, mc: new MetaContext()});
    }
    override evaluateIn(scopes: Scopes) {
        return new ClosedPi(this.binder, this.inType.evaluate(scopes.vc), this.body, scopes, this.implicit);
    }
    override normalize(scopes: Scopes) {
        const baseCtx = scopes.vc;
        const localScopes = {...scopes, vc: baseCtx};
        const normalizedInput = this.inType.normalize(localScopes);
        const neutral = new Variable(this.binder, normalizedInput);
        const bodyCtx = baseCtx.extend(this.binder.id, neutral);
        const normalizedBody = this.body.normalize({...scopes, vc: bodyCtx});
        return new Pi(this.binder, normalizedInput, normalizedBody, this.implicit);
    }
    override unifyInner(right: Term, scopes: Scopes) {
        if(!(right instanceof Pi)) return false;
        else if(!this.inType.unify(right.inType, scopes)) return false;
        const fresh = new Variable(this.binder, this.inType);
        const scopes2 = fresh.addTo(scopes);
        // get the closure for each environment
        const leftClosure = this.closure(scopes.vc), rightClosure = right.closure(scopes.vc);
        // and instantiate them both on the dummy variable
        const leftBody = leftClosure.onVariable(fresh), rightBody = rightClosure.onVariable(fresh);
        return leftBody.unify(rightBody, scopes2);
    }
}
/** a version of `Pi` that has captured the context given to it from `evaluate` */
export class ClosedPi extends Pi {
    private readonly capturedMetadata: TermMetadata;
    constructor(binder: Name, inType: Term, body: Term, public myScopes: Scopes, implicit = false) {
        super(binder, inType, body, implicit);
        this.capturedMetadata = captureMetadata(
            new Set([...inType.dependencies, ...body.dependencies]),
            new Set([...inType.freeVariables, ...body.freeVariables]),
            myScopes.vc,
            binder.id
        );
    }
    override toString() { return `${this.implicit ? "{" : "("}${this.binder.name} : ${this.inType.toString()}${this.implicit ? "}" : ")"} ⇒ ${this.body.toString()}`; }
    override get dependencies() { return this.capturedMetadata.dependencies; }
    override get freeVariables() { return this.capturedMetadata.freeVariables; }
    override type(scopes: Scopes) {
        const capturedScopes: Scopes = {...this.myScopes, mc: scopes.mc};
        const domain = this.inType;
        const outType = new TypeClosure(
            this.binder,
            domain,
            innerScopes => this.body.type(innerScopes),
            capturedScopes,
            this.body
        );
        return new ClosedPiType(this.binder, domain, outType, capturedScopes, this.implicit);
    }
    override closure() {
        return new Closure(this.binder, env => this.body.evaluate(env), this.myScopes.vc, this.body);
    }
    /** use the caller's `MetaContext`, but add my binder to it */
    applicationScopes(argument: Term, callerScopes: Scopes): Scopes {
        const applicationScopes: Scopes = {
            tc: this.myScopes.tc,
            vc: this.myScopes.vc.overlayDefinitions(callerScopes.vc),
            mc: callerScopes.mc
        };
        return {
            ...applicationScopes,
            tc: applicationScopes.tc.extend(this.binder.id, this.inType),
            vc: applicationScopes.vc.extend(this.binder.id, argument)
        };
    }
    /** apply using a different set of scopes */
    applyIn(argument: Term, callerScopes: Scopes) {
        const bodyScopes = this.applicationScopes(argument, callerScopes);
        return this.body.evaluateIn(bodyScopes);
    }
    override evaluate() { return this; }
    override evaluateIn() { return this; } // for some reason this is necessary to avoid a stack overflow
    override normalize(scopes: Scopes) {
        const baseScopes: Scopes = {...this.myScopes, mc: scopes.mc };
        const normalizedInput = this.inType.normalize(baseScopes);
        const neutral = new Variable(this.binder, normalizedInput);
        const bodyScopes = neutral.addTo(baseScopes);
        const normalizedBody = this.body.normalize(bodyScopes);
        return new ClosedPi(this.binder, normalizedInput, normalizedBody, baseScopes, this.implicit);
    }
}

/** call a function on an argument and return the result */
export class Call extends Term {
    dependencies: ReadonlySet<symbol>;
    freeVariables: ReadonlySet<symbol>;
    constructor(public func: Term, public arg: Term) {
        super();
        this.dependencies = new Set([...this.func.dependencies, ...this.arg.dependencies]);
        this.freeVariables = new Set([...this.func.freeVariables, ...this.arg.freeVariables]);
    }
    toString() {
        const args: Term[] = [];
        let head: Term = this;
        while(head instanceof Call) { args.unshift(head.arg); head = head.func; }
        const renderedArgs = args.map(arg => {
            const text = arg.toString();
            return (arg instanceof Variable || arg instanceof Metavariable) ? text : `(${text})`;
        });
        return [head.toString(), ...renderedArgs].join(" ");
    }
    isDefEq(other: Term, scopes: Scopes) {
        const left = this.whnf(scopes), right = other.whnf(scopes);
        if(left instanceof Call && right instanceof Call) {
            return left.func.isDefEq(right.func, scopes) && left.arg.isDefEq(right.arg, scopes);
        }
        // if one side didn't get reduced but the other did, then they must not be equal
        else if(left instanceof Call || right instanceof Call) {
            return false;
        }
        // both applications reduced to other terms, so check them again
        return left.isDefEq(right, scopes);
    }
    type(scopes: Scopes) {
        const functionType = this.func.type(scopes).whnf(scopes);
        if(!(functionType instanceof PiType)) {
            throw new Error(`Expected to call a function, but it was ${this.func.toString()}`);
        }
        const applicationScopes = overlayScopes(scopes, functionType.outType.scopes);
        return functionType.outType.apply(this.arg.evaluateIn(scopes), applicationScopes);
    }
    override evaluate(vc: ValueContext) {
        const func = this.func.evaluate(vc);
        const arg = this.arg.evaluate(vc);
        if(func instanceof ClosedPi) return func.closure().apply(arg);
        // return `this` if nothing has changed
        else return func == this.func && arg == this.arg ? this : new Call(func, arg);
    }
    override evaluateIn(scopes: Scopes) {
        const func = this.func.evaluateIn(scopes);
        const arg = this.arg.evaluateIn(scopes);
        if(func instanceof ClosedPi) return func.applyIn(arg, scopes);
        // return `this` if nothing has changed
        else return func == this.func && arg == this.arg ? this : new Call(func, arg);
    }
    override whnf(scopes: Scopes): Term {
        const func = this.func.whnf(scopes);
        if(func instanceof ClosedPi) {
            const argument = this.arg.evaluateIn(scopes);
            const bodyScopes = func.applicationScopes(argument, scopes);
            const body = func.body.evaluateIn(bodyScopes);
            return body.whnf(bodyScopes);
        }
        // otherwise the application is neutral/irreducible
        else return func == this.func ? this : new Call(func, this.arg);
    }
    override normalize(scopes: Scopes) {
        const head = this.whnf(scopes);
        if(head instanceof Call) return new Call(head.func.normalize(scopes), head.arg.normalize(scopes));
        else return head.normalize(scopes);
    }
    /** attempt to resolve calling a metavariable  */
    tryUnifyMetaApplication(other: Term, scopes: Scopes): boolean {
        return scopes.mc.transaction(() => {
            const args: Term[] = [];
            let head: Term = this;
            while(head instanceof Call) {
                args.unshift(head.arg);
                head = head.func;
            }
            head = head.whnf(scopes);
            if(!(head instanceof Metavariable) || scopes.mc.get(head.name.id) != undefined || args.length == 0) {
                return false;
            }
            if(!args.every((argument): argument is Variable => argument instanceof Variable)) {
                return false;
            }
            const variableArgumentIds = args
                .filter(argument => !(argument instanceof Constant))
                .map(argument => argument.name.id);
            if(new Set(variableArgumentIds).size != variableArgumentIds.length) return false;
            const metaScopes: Scopes = {
                tc: head.localTC,
                vc: head.localVC,
                mc: scopes.mc
            };
            let functionType = head.expectedType.evaluateIn(metaScopes).whnf(metaScopes);
            const binders: {name: Name; domain: Term; implicit: boolean}[] = [];
            for(let i = 0; i < args.length; i++) {
                const argument = args[i]!;
                if(!(functionType instanceof PiType)) return false;
                const domain = functionType.inType.evaluateIn(metaScopes);
                if(!argument.type(scopes).tryUnify(domain, scopes)) return false;
                const binderName = argument instanceof Constant ? new Name(`_arg${i}`) : argument.name;
                binders.push({name: binderName, domain, implicit: functionType.implicit});
                functionType = functionType.outType.apply(argument, metaScopes).whnf(metaScopes);
            }
            let solution = other;
            for(let i = binders.length - 1; i >= 0; i--) {
                const binder = binders[i]!;
                solution = new Pi(binder.name, binder.domain, solution, binder.implicit);
            }
            return scopes.mc.assign(head, solution);
        });
    }
    override unifyInner(right: Term, scopes: Scopes) {
        return right instanceof Call && this.func.unify(right.func, scopes) && this.arg.unify(right.arg, scopes);
    }
}

export function applyMany(functionTerm: Term, args: Term[]) {
    return args.reduce((result, argument) => new Call(result, argument), functionTerm);
}

/** A local definition. Evaluation substitutes its value into the body. */
export class Let extends Term {
    dependencies: ReadonlySet<symbol>;
    freeVariables: ReadonlySet<symbol>;
    constructor(public binder: Name, public valueType: Term, public value: Term, public body: Term) {
        super();
        this.dependencies = new Set([
            ...value.dependencies,
            ...valueType.dependencies,
            ...body.dependencies
        ]);
        this.freeVariables = new Set([
            ...value.freeVariables,
            ...valueType.freeVariables,
            ...[...body.freeVariables].filter(id => id !== binder.id)
        ]);
    }
    toString() {
        return `let ${this.binder.name} : ${this.valueType.toString()} := ${this.value.toString()}; ${this.body.toString()}`;
    }
    /** if there is still a metavariable around, don't un-let-ify yet */
    hasPendingLocalMetavariable(term: Term, scopes: Scopes) {
        for(const id of term.dependencies) {
            const declaration = scopes.mc.getDeclaration(id);
            if (declaration != undefined && scopes.mc.get(id) == undefined && declaration.localTC.has(this.binder.id)) {
                return true;
            }
        }
        return false;
    }
    isDefEq(other: Term, scopes: Scopes): boolean {
        const left = this.whnf(scopes), right = other.whnf(scopes);
        // lets typically disappear during WHNF, unless there is
        // an unresolved metavariable somewhere.
        if(left instanceof Let || right instanceof Let) {
            if(!(left instanceof Let && right instanceof Let)) return false;
            else if(left == right) return true;
            else if(!left.valueType.isDefEq(right.valueType, scopes)) return false;
            else if (!left.value.isDefEq(right.value, scopes)) return false;
            const common = new Variable(new Name(`_${left.binder.name}`), left.valueType.evaluateIn(scopes));
            const bodyScopes: Scopes = {
                ...scopes,
                tc: scopes.tc
                    .extend(left.binder.id, left.valueType)
                    .extend(right.binder.id, right.valueType),
                vc: scopes.vc
                    .extend(left.binder.id, common)
                    .extend(right.binder.id, common)
            };
            return left.body.isDefEq(right.body, bodyScopes);
        }
        return left == right || left.isDefEq(right, scopes);
    }
    type(scopes: Scopes): Term {
        const value = this.value.evaluateIn(scopes);
        const valueType = this.valueType.evaluateIn(scopes);
        const bodyScopes: Scopes = {
            ...scopes,
            tc: scopes.tc.extend(this.binder.id, valueType),
            vc: scopes.vc.extend(this.binder.id, value)
        };
        const bodyType = this.body.type(bodyScopes).evaluateIn(bodyScopes);
        if(this.hasPendingLocalMetavariable(bodyType, scopes)) {
            return new Let(this.binder, valueType, value, bodyType);
        }
        return bodyType;
    }
    override evaluate(vc: ValueContext): Term {
        if(this.body.dependencies.size) return this;
        const value = this.value.evaluate(vc);
        return this.body.evaluate(vc.extend(this.binder.id, value));
    }
    override evaluateIn(scopes: Scopes): Term {
        const value = this.value.evaluateIn(scopes);
        const valueType = this.valueType.evaluateIn(scopes);
        const bodyScopes: Scopes = {
            ...scopes,
            tc: scopes.tc.extend(this.binder.id, valueType),
            vc: scopes.vc.extend(this.binder.id, value)
        };
        const body = this.body.evaluateIn(bodyScopes);
        if(this.hasPendingLocalMetavariable(body, scopes)) {
            if(value == this.value && valueType == this.valueType && body == this.body) return this;
            else return new Let(this.binder, valueType, value, body);
        }
        return body;
    }
    override normalize(scopes: Scopes): Term {
        const head = this.whnf(scopes);
        if(head != this) return head.normalize(scopes);
        const value = this.value.normalize(scopes);
        const type = this.valueType.normalize(scopes);
        const bodyScopes: Scopes = {
            ...scopes,
            tc: scopes.tc.extend(this.binder.id, type),
            vc: scopes.vc.extend(this.binder.id, value)
        };
        const body = this.body.normalize(bodyScopes);
        if(value == this.value && type == this.valueType && body == this.body) return this;
        else return new Let(this.binder, type, value, body);
    }
}