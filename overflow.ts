console.info(`Welcome to Overflow//Restructured\nCurrent version: 1.7.2`);

/** names. every name stores a string (for me to read) and a symbol (for programs to read).
the symbols are useful when I want to avoid accidentally causing name collisions. */
class Name {
    constructor(public name: string, public id: symbol = Symbol(name)) {}
    toString() { return this.name; }
}

/** expressions, one of the fundamental parts of the language. this is the part that is directly written. */
abstract class Expression {
    abstract toString(): string;
    /** an expression can be `check`ed, which determines its type and turns it into a `Term`, or throws an error
    if its type cannot be generated (due to a type error). */
    abstract check(scopes: Scopes): Term;
    /** similar to `check`, but we have a known expected type. */
    verify(scopes: Scopes, expectedType: Term): Term {
        const checked = this.check(scopes);
        const actualType = checked.type(scopes);
        if(!actualType.tryUnify(expectedType, scopes)) {
            throw new Error(`Expected an expression of type ${expectedType.toString()}, but it was ${actualType.toString()}`);
        } else return checked;
    }
}

/** terms, one of the fundamental part of the language. they're analogous to `Expression`s but they each come
with a type as well. the type has to be lazily evaluated, because EVERYTHING has a type, going on and on
infinitely without any base case... */
abstract class Term {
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
        // if they're already definitionally equal, no work is necessary
        if(left == right || left.isDefEq(right, scopes)) return true;
        // metavariables are weird so they get their own section.
        if(left instanceof Metavariable && right instanceof Metavariable && left.name.id == right.name.id) return true;
        if(left instanceof Metavariable && scopes.mc.assign(left, right)) return true;
        if(right instanceof Metavariable && scopes.mc.assign(right, left)) return true;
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
class Universe extends Term {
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
    normalize() { return this; }
}
/** the expression form of `Universe` */
class UniverseExpr extends Expression {
    constructor(public level = 0) { super(); }
    toString() { return "Type " + this.level; }
    check() { return new Universe(this.level); }
}

/** the type context stores variables and their assigned types. */
class TypeContext {
    constructor(public map: Map<symbol, Term> = new Map(), public parent?: TypeContext) {}
    get(id: symbol): Term | undefined { return this.map.get(id) ?? this.parent?.get(id); }
    has(id: symbol) { return this.get(id) != undefined; }
    extend(id: symbol, type: Term) { return new TypeContext(new Map([[id, type]]), this); }
    ids(): Set<symbol> {
        const result = this.parent?.ids() ?? new Set<symbol>();
        for(const id of this.map.keys()) result.add(id);
        return result;
    }
    containsContext(other: TypeContext) {
        return [...other.ids()].every(id => this.has(id));
    }
}
/** the value context stores variables and their assigned values (if those are known). yes, I realize that it
looks exactly like `TypeContext`... trust me, they're different in some way, maybe. */
class ValueContext {
    constructor(public map: Map<symbol, Term> = new Map(), public parent?: ValueContext) {}
    get(id: symbol): Term | undefined { return this.map.get(id) ?? this.parent?.get(id); }
    extend(id: symbol, value: Term) { return new ValueContext(new Map([[id, value]]), this); }
}
/** the meta context stores metavariables' assigned values (if they have them). */
class MetaContext {
    private map = new Map<symbol, Term>();
    private dependencies = new Map<symbol, Set<symbol>>();
    private declarations = new Map<symbol, Metavariable>();
    register(meta: Metavariable) {
        const id = meta.name.id;
        if(this.declarations.has(id)) throw new Error(`Metavariable ${meta.toString()} is already registered`);
        this.declarations.set(id, meta);
        this.dependencies.set(id, new Set());
    }
    get(id: symbol) { return this.map.get(id); }
    getDeclaration(id: symbol) { return this.declarations.get(id); }
    dependsOn(start: symbol, target: symbol, visited = new Set<symbol>()): boolean {
        if(start == target) return true;
        if(visited.has(start)) return false;
        visited.add(start);
        return (this.dependencies.get(start)?.values() ?? []).some(d => this.dependsOn(d, target, visited));
    }
    dependenciesOf(id: symbol): ReadonlySet<symbol> {
        return this.dependencies.get(id) ?? new Set();
    }
    /** determines whether an assignment is valid without actually doing it */
    canAssign(meta: Metavariable, solution: Term) {
        const id = meta.name.id;
        if(this.declarations.get(id) != meta) return false;
        if(this.map.has(id)) return false;
        if(solution.freeVariables.values().some(vid => !meta.localTC.has(vid))) return false;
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
    /** commits a new assignment if it is valid, returns `false` if not */
    assign(meta: Metavariable, solution: Term) {
        const id = meta.name.id;
        if(!this.canAssign(meta, solution)) { return false; }
        this.map.set(id, solution);
        this.dependencies.set(id, new Set(solution.dependencies));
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
}
/** sometimes the `MetaContext` needs to be reverted to its previous state after a partial assignment */
interface MetaSnapshot {
    solutions: Map<symbol, Term>;
    dependencies: Map<symbol, Set<symbol>>;
}

/** all scopes combined into one! the ultimate scope! */
interface Scopes { tc: TypeContext; vc: ValueContext; mc: MetaContext; }

/** metavariables, probably the part of this that I've rewritten the most times. they're complicated!
metavariables hold the `Environment` in which they were defined, because they can only reference
those. wouldn't want something to go out of scope before it gets resolved... */
class Metavariable extends Term {
    dependencies: ReadonlySet<symbol>;
    freeVariables: ReadonlySet<symbol>;
    constructor(public name: Name, public expectedType: Term, public localTC: TypeContext, public localVC: ValueContext) {
        super();
        this.dependencies = new Set([this.name.id, ...this.expectedType.dependencies]);
        this.freeVariables = new Set(this.expectedType.freeVariables);
    }
    toString() { return "?" + this.name.name; }
    isDefEq(other: Term) { return other instanceof Metavariable && this.name.id == other.name.id; }
    type() { return this.expectedType; }
    whnf(scopes: Scopes) {
        const id = this.name.id, solution = scopes.mc.get(id);
        if(solution == undefined) return this;
        const declaration = scopes.mc.getDeclaration(id);
        if(declaration == undefined) throw new Error(`Metavariable ${this.name.name} is not registered`);
        const localScopes: Scopes = {
            ...scopes,
            tc: declaration.localTC,
            vc: declaration.localVC
        };
        return solution.whnf(localScopes);
    }
    static fresh(expectedType: Term, scopes: Scopes) {
        const meta = new Metavariable(new Name(`m${nextMetaId++}`), expectedType, scopes.tc, scopes.vc);
        scopes.mc.register(meta);
        return meta;
    }
}
let nextMetaId = 0; // increment when a metavariable is created

/** regular variables. these are a little bit simpler than the meta kind. */
class Variable extends Term {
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
    evaluate(vc: ValueContext): Term { return vc.get(this.name.id) ?? this; }
    /** add this variable and its types to the scope list */
    addTo(scopes: Scopes): Scopes {
        return {
            ...scopes,
            tc: scopes.tc.extend(this.name.id, this.declaredType),
            vc: scopes.vc.extend(this.name.id, this)
        };
    }
    whnf(scopes: Scopes): Term {
        const id = this.name.id, value = this.evaluateIn(scopes);
        if(value == this || (value instanceof Variable && value.name.id == id)) return value;
        else return value.whnf(scopes);
    }
    normalize(scopes: Scopes): Term {
        const head = this.whnf(scopes);
        if(head instanceof Variable && head.name.id == this.name.id) return head;
        return head.normalize(scopes);
    }
}

interface TermMetadata {
    dependencies: ReadonlySet<symbol>;
    freeVariables: ReadonlySet<symbol>;
}
function captureMetadata(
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
class Closure implements TermMetadata {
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
class TypeClosure implements TermMetadata {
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
    toString() { return this.compute(this.scopes).toString(); }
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

/** this helper "un-implicits" a function, inserting metavariables for its implicit arguments until there are none left */
function insertLeadingImplicitArguments(term: Term, scopes: Scopes) {
    let result = term;
    while(true) {
        const functionType = result.type(scopes).whnf(scopes);
        if(!(functionType instanceof PiType) || !functionType.implicit) return result;
        const implicitType = functionType.inType.evaluateIn(scopes);
        const implicitArgument = Metavariable.fresh(implicitType, scopes);
        result = new Call(result, implicitArgument);
    }
}

/** an expression for referencing a variable. */
class IdExpr extends Expression {
    constructor(public variable: Name) { super(); }
    toString() { return this.variable.name; }
    check(scopes: Scopes) {
        const t = scopes.tc.get(this.variable.id);
        if(t == undefined) throw new Error(`Dereferencing ${this.variable.name} failed`);
        return insertLeadingImplicitArguments(new Variable(this.variable, t), scopes);
    }
}

/** dependent function types. they're functions where the output type depends on the input term... */
class PiType extends Term {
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
    toString() { return `(${this.binder.name} : ${this.inType.toString()}) -> ${this.outType.toString()}`; }
    isDefEq(other: Term, scopes: Scopes) {
        const left = this.whnf(scopes), right = other.whnf(scopes);
        if(!(left instanceof PiType && right instanceof PiType)) return false;
        if(!left.inType.isDefEq(right.inType, scopes)) return false;
        const fresh = new Variable(new Name(`_${left.binder.name}`), left.inType);
        const leftCodomain = left.outType.onVariable(fresh, {...left.outType.scopes, mc: scopes.mc});
        const rightCodomain = right.outType.onVariable(fresh, {...right.outType.scopes, mc: scopes.mc});
        const scopes2 = fresh.addTo(scopes);
        return leftCodomain.isDefEq(rightCodomain, scopes2);
    }
    type(scopes: Scopes) { return this.universeSort(scopes); }
    evaluate(vc: ValueContext) { return this.evaluateIn({...this.outType.scopes, vc}); }
    evaluateIn(scopes: Scopes) {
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
    normalize(scopes: Scopes) {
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
    unifyInner(right: Term, scopes: Scopes) {
        if(!(right instanceof PiType)) return false;
        else if(!this.inType.unify(right.inType, scopes)) return false;
        const fresh = new Variable(new Name("unifier"), this.inType);
        const scopes2 = fresh.addTo(scopes);
        const leftCodomain = this.outType.onVariable(fresh, {...this.outType.scopes, mc: scopes.mc});
        const rightCodomain = right.outType.onVariable(fresh, {...right.outType.scopes, mc: scopes.mc});
        return leftCodomain.unify(rightCodomain, scopes2);
    }
}
/** ...and once they're `evaluate`d, they capture their context... */
class ClosedPiType extends PiType {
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
    get dependencies() { return this.capturedMetadata.dependencies; }
    get freeVariables() { return this.capturedMetadata.freeVariables; }
    type(scopes: Scopes) {
        return this.universeSort({...scopes, ...this.myScopes, mc: scopes.mc});
    }
    evaluate() { return this; }
    evaluateIn() { return this; }
    normalize(scopes: Scopes) {
        const baseScopes = {...scopes, ...this.myScopes, mc: scopes.mc};
        const normalizedInput = this.inType.normalize(baseScopes);
        const normalizedOutput = new TypeClosure(
            this.binder,
            normalizedInput,
            innerScopes => this.outType.compute(innerScopes).normalize(innerScopes),
            baseScopes,
            this.outType
        );
        return new ClosedPiType(this.binder, normalizedInput, normalizedOutput, baseScopes, this.implicit);
    }
}

/** ...and this is the expression that constructs it. */
class PiTypeExpr extends Expression {
    constructor(public binder: Name, public inType: Expression, public outType: Expression) { super(); }
    toString() { return `(${this.binder.name} : ${this.inType.toString()}) -> ${this.outType.toString()}`; }
    check(scopes: Scopes) {
        const inType = this.inType.check(scopes).evaluateIn(scopes);
        const inputSort = inType.type(scopes).whnf(scopes);
        if(!(inputSort instanceof Universe)) {
            throw new Error(`Expected input to be a type, but it was ${inType.toString()}`);
        }
        const fresh = new Variable(this.binder, inType), scopes2 = fresh.addTo(scopes);
        const outType = this.outType.check(scopes2);
        const evaluatedOutType = outType.evaluateIn(scopes2);
        const outSort = evaluatedOutType.type(scopes2).whnf(scopes2);
        if(!(outSort instanceof Universe)) {
            throw new Error(`Expected output to be a type, but it was ${evaluatedOutType.toString()}`);
        }
        return new PiType(
            this.binder,
            inType,
            new TypeClosure(this.binder, inType, innerScopes => outType.evaluateIn(innerScopes), scopes, outType)
        );
    }
}

/** dependent functions */
class Pi extends Term {
    ownDependencies: ReadonlySet<symbol>;
    ownFreeVars: ReadonlySet<symbol>;
    constructor(public binder: Name, public inType: Term, public body: Term, public implicit = false) {
        super();
        this.ownDependencies = new Set([...this.inType.dependencies, ...this.body.dependencies]);
        this.ownFreeVars = new Set([...this.inType.freeVariables, ...this.body.freeVariables.values().filter(x => x != this.binder.id)]);
    }
    get dependencies() { return this.ownDependencies; }
    get freeVariables() { return this.ownFreeVars; }
    toString() { return `(${this.binder.name} : ${this.inType.toString()}) => { ${this.body.toString()} }`; }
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
    evaluate(vc: ValueContext) {
        return this.evaluateIn({tc: new TypeContext(), vc, mc: new MetaContext()});
    }
    evaluateIn(scopes: Scopes) {
        return new ClosedPi(this.binder, this.inType.evaluate(scopes.vc), this.body, scopes, this.implicit);
    }
    normalize(scopes: Scopes) {
        const baseCtx = scopes.vc;
        const localScopes = {...scopes, vc: baseCtx};
        const normalizedInput = this.inType.normalize(localScopes);
        const neutral = new Variable(this.binder, normalizedInput);
        const bodyCtx = baseCtx.extend(this.binder.id, neutral);
        const normalizedBody = this.body.normalize({...scopes, vc: bodyCtx});
        return new Pi(this.binder, normalizedInput, normalizedBody, this.implicit);
    }
    unifyInner(right: Term, scopes: Scopes) {
        if(!(right instanceof Pi)) return false;
        else if(!this.inType.unify(right.inType, scopes)) return false;
        const fresh = new Variable(new Name("unifier"), this.inType);
        const scopes2 = fresh.addTo(scopes);
        // get the closure for each environment
        const leftClosure = this.closure(scopes.vc), rightClosure = right.closure(scopes.vc);
        // and instantiate them both on the dummy variable
        const leftBody = leftClosure.onVariable(fresh), rightBody = rightClosure.onVariable(fresh);
        return leftBody.unify(rightBody, scopes2);
    }
}
/** a version of `Pi` that has captured the context given to it from `evaluate` */
class ClosedPi extends Pi {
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
    toString() { return `(${this.binder.name} : ${this.inType.toString()}) => { ${this.body.toString()} }`; }
    get dependencies() { return this.capturedMetadata.dependencies; }
    get freeVariables() { return this.capturedMetadata.freeVariables; }
    type(scopes: Scopes) {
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
    closure() {
        return new Closure(this.binder, env => this.body.evaluate(env), this.myScopes.vc, this.body);
    }
    evaluate() { return this; }
    evaluateIn() { return this; } // for some reason this is necessary to avoid a stack overflow
    normalize(scopes: Scopes) {
        const baseScopes: Scopes = {...this.myScopes, mc: scopes.mc };
        const normalizedInput = this.inType.normalize(baseScopes);
        const neutral = new Variable(this.binder, normalizedInput);
        const bodyScopes = neutral.addTo(baseScopes);
        const normalizedBody = this.body.normalize(bodyScopes);
        return new ClosedPi(this.binder, normalizedInput, normalizedBody, baseScopes, this.implicit);
    }
}

/** an `Expression` that constructs a dependent function */
class PiExpr extends Expression {
    public binder: Name;
    public inType: Expression | undefined;
    public body: Expression;
    // overloads to handle either passing an expected type or not
    constructor(binder: Name, body: Expression);
    constructor(binder: Name, inType: Expression, body: Expression);
    // handle both overloads at once
    constructor(binder: Name, inTypeOrBody: Expression, body?: Expression) {
        super();
        this.binder = binder;
        // assign properties based on which overload was used
        if(body == undefined) {
            this.inType = undefined;
            this.body = inTypeOrBody;
        } else {
            this.inType = inTypeOrBody;
            this.body = body;
        }
    }
    toString() {
        const input = this.inType ? `${this.binder.name} : ${this.inType.toString()}` : this.binder.name;
        return `(${input}) => { ${this.body.toString()} }`;
    }
    check(scopes: Scopes) {
        // when no annotation is supplied, create an unknown small type
        // (TODO: revisit this once I have universe-level metavariables working)
        const inType = this.inType ? this.inType.check(scopes) : Metavariable.fresh(new Universe(0), scopes);
        const ev = inType.evaluateIn(scopes);
        const inputSort = ev.type(scopes).whnf(scopes);
        if(!(inputSort instanceof Universe)) {
            throw new Error(`Expected input type to be a type, but it was ${ev.toString()}`);
        }
        const neutral = new Variable(this.binder, inType);
        const scopes2: Scopes = {
            ...scopes,
            tc: scopes.tc.extend(this.binder.id, inType),
            vc: scopes.vc.extend(this.binder.id, neutral)
        };
        const body = this.body.check(scopes2);
        return new Pi(this.binder, inType, body);
    }
    verify(scopes: Scopes, expectedType: Term) {
        const expected = expectedType.whnf(scopes);
        if(!(expected instanceof PiType)) {
            return super.verify(scopes, expectedType);
        }
        // if the expected type is a `PiType`, compare it with the actual type to see if I can find
        // any information about the parameter type
        let checked: Term | undefined;
        let failure: string | undefined;
        const success = scopes.mc.transaction(() => {
            const domain = expected.inType.evaluateIn(scopes);
            if(this.inType != undefined) {
                const annotatedDomain = this.inType.check(scopes).evaluateIn(scopes);
                const domainSort = annotatedDomain.type(scopes).whnf(scopes);
                if(!(domainSort instanceof Universe)) {
                    failure = `Expected input type to be a type, but it was ${annotatedDomain.toString()}`;
                    return false;
                }
                if(!annotatedDomain.unify(domain, scopes)) {
                    failure = `Function parameter has type ${annotatedDomain.toString()}, but the expected type requires ${domain.toString()}`;
                    return false;
                }
            }
            const neutral = new Variable(this.binder, domain);
            const expectedBodyType = expected.outType.apply(neutral);
            const bodyScopes: Scopes = {
                ...scopes,
                tc: scopes.tc.extend(this.binder.id, domain),
                vc: scopes.vc.extend(this.binder.id, neutral)
            };
            const body = this.body.verify(bodyScopes, expectedBodyType);
            checked = new Pi(this.binder, domain, body);
            return true;
        });
        if(!success || checked == undefined) {
            throw new Error(failure ?? `Checking ${this.toString()} against ${expectedType.toString()} failed`);
        }
        return checked;
    }
}
/** call a function on an argument and return the result */
class Call extends Term {
    dependencies: ReadonlySet<symbol>;
    freeVariables: ReadonlySet<symbol>;
    constructor(public func: Term, public arg: Term) {
        super();
        this.dependencies = new Set([...this.func.dependencies, ...this.arg.dependencies]);
        this.freeVariables = new Set([...this.func.freeVariables, ...this.arg.freeVariables]);
    }
    toString() { return `(${this.func}) (${this.arg})`; }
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
        if(!(functionType instanceof PiType)) throw new Error(`Expected to call a function, but it was ${this.func.toString()}`);
        const capturedScopes: Scopes = {...functionType.outType.scopes, mc: scopes.mc};
        return functionType.outType.apply(this.arg.evaluateIn(scopes), capturedScopes);
    }
    evaluate(vc: ValueContext) {
        const func = this.func.evaluate(vc);
        const arg = this.arg.evaluate(vc);
        if(func instanceof ClosedPi) return func.closure().apply(arg);
        else return new Call(func, arg);
    }
    whnf(scopes: Scopes): Term {
        const func = this.func.whnf(scopes);
        if(func instanceof ClosedPi) {
            const argument = this.arg.evaluateIn(scopes);
            const closure = func.closure();
            const env = closure.getEnv(argument);
            const body = closure.compute(env);
            return body.whnf({...scopes, vc: env});
        }
        // otherwise the application is neutral/irreducible
        else return new Call(func, this.arg);
    }
    normalize(scopes: Scopes) {
        const head = this.whnf(scopes);
        if(head instanceof Call) return new Call(head.func.normalize(scopes), head.arg.normalize(scopes));
        else return head.normalize(scopes);
    }
    unifyInner(right: Term, scopes: Scopes) {
        return right instanceof Call && this.func.unify(right.func, scopes) && this.arg.unify(right.arg, scopes);
    }
}

class CallExpr extends Expression {
    constructor(public func: Expression, public arg: Expression) { super(); }
    toString() { return `(${this.func.toString()}) (${this.arg.toString()})`; }
    check(scopes: Scopes) {
        let result: Term | undefined;
        const success = scopes.mc.transaction(() => {
            const func = insertLeadingImplicitArguments(this.func.check(scopes), scopes);
            const functionType = CallExpr.provisionalPiType(func.type(scopes), scopes);
            const arg = this.arg.verify(scopes, functionType.inType);
            result = new Call(func, arg);
            return true;
        });
        if(!success || result == undefined) throw new Error("Failed to check function application.");
        return result;
    }
    static provisionalPiType(type: Term, scopes: Scopes): PiType {
        const reduced = type.whnf(scopes);
        if(reduced instanceof PiType) return reduced;
        else if(!(reduced instanceof Metavariable)) throw new Error("Expected a function type for `provisionalPiType`.");
        const metaScopes: Scopes = {tc: reduced.localTC, vc: reduced.localVC, mc: scopes.mc};
        const expectedSort = reduced.expectedType.whnf(metaScopes);
        if(!(expectedSort instanceof Universe)) {
            throw new Error("Cannot infer a provisional function type (the metavariable's expected universe is not known)");
        }
        const resultSort = new Universe(expectedSort.level);
        const domain = Metavariable.fresh(resultSort, metaScopes);
        // introduce another binder for the codomain
        const binder = new Name("arg");
        const x = new Variable(binder, domain);
        const familyType = new ClosedPiType(
            binder,
            domain,
            new TypeClosure(binder, domain, _ => resultSort, metaScopes, {
                dependencies: new Set(), freeVariables: new Set()
            }),
            metaScopes
        );
        const family = Metavariable.fresh(familyType, metaScopes);
        const codomainBody = new Call(family, x);
        const codomain = new TypeClosure(binder, family, env => codomainBody.evaluate(env.vc), metaScopes, codomainBody);
        const provisional = new ClosedPiType(binder, domain, codomain, metaScopes);
        // constrain the unknown type to be this Pi type
        if(!reduced.tryUnify(provisional, scopes)) {
            throw new Error("Could not constrain the unknown type to a function type");
        }
        const resolved = reduced.whnf(scopes);
        if(!(resolved instanceof PiType)) {
            throw new Error("Could not resolve the unknown type into a PiType");
        }
        return resolved;
    }
}

// inductive types! these are seriously complicated!
/** constructs term(s) based on provided scopes */
type ScopedTermBuilder = (scopes: Scopes) => Term;
type ConstructorIndexBuilder = (scopes: Scopes) => Term[];
/** a field that's part of a constructor definition */
interface FieldDefinition {
    binder: Name;
    type: ScopedTermBuilder;
    implicit?: boolean;
}
/** finally, the constructor definition itself */
interface ConstructorDefinition {
    name: Name;
    fields: FieldDefinition[];
    resultIndices?: ConstructorIndexBuilder;
}
// a few helper functions for dealing with several terms at once
function unionTermMetadata(terms: Term[]): TermMetadata {
    return {
        dependencies: new Set(terms.flatMap(term => [...term.dependencies])),
        freeVariables: new Set(terms.flatMap(term => [...term.freeVariables]))
    };
}
function termsAreDefEq(left: Term[], right: Term[], scopes: Scopes) {
    // whnf them, btw...
    return left.length == right.length && left.every((term, i) => term.whnf(scopes).isDefEq(right[i]!.whnf(scopes), scopes));
}
function unifyTermArrays(left: Term[], right: Term[], scopes: Scopes) {
    return left.length == right.length && left.every((term, i) => term.unify(right[i]!, scopes));
}

/** constructs a stack of `Pi`s */
function buildPiTelescope(
    entries: FieldDefinition[],
    scopes: Scopes,
    finish: (args: Term[], finalScopes: Scopes) => Term,
    implicit = false
) {
    const build = (index: number, args: Term[], currentScopes: Scopes): Term => {
        if(index == entries.length) return finish(args, currentScopes);
        const entry = entries[index]!;
        const domain = entry.type(currentScopes).evaluateIn(currentScopes);
        if(!(domain.type(currentScopes).whnf(currentScopes) instanceof Universe)) {
            throw new Error(`The type of ${entry.binder.name} is not itself a type: ${domain.toString()}`);
        }
        const variable = new Variable(entry.binder, domain);
        const innerScopes = variable.addTo(currentScopes);
        const body = build(index + 1, [...args, variable], innerScopes);
        return new Pi(entry.binder, domain, body, entry.implicit ?? implicit);
    };
    return build(0, [], scopes);
}
/** constructs a stack of `PiType`s */
function buildPiTypeTelescope(
    entries: FieldDefinition[],
    scopes: Scopes,
    finish: (args: Term[], finalScopes: Scopes) => Term,
    implicit = false
) {
    const build = (index: number, args: Term[], currentScopes: Scopes): Term => {
        if(index == entries.length) return finish(args, currentScopes);
        const entry = entries[index]!;
        const domain = entry.type(currentScopes).evaluateIn(currentScopes);
        const domainSort = domain.type(currentScopes).whnf(currentScopes);
        if(!(domainSort instanceof Universe)) {
            throw new Error(`The type of ${entry.binder.name} is not itself a type: ${domain.toString()}`);
        }
        const variable = new Variable(entry.binder, domain);
        const innerScopes = variable.addTo(currentScopes);
        const body = build(index + 1, [...args, variable], innerScopes);
        return new PiType(entry.binder, domain, new TypeClosure(entry.binder, domain, nextScopes => {
            const argument = scopedValue(nextScopes, entry.binder);
            const capturedArgumentScopes: Scopes = {
                ...currentScopes,
                mc: nextScopes.mc,
                tc: currentScopes.tc.extend(entry.binder.id, domain),
                vc: currentScopes.vc.extend(entry.binder.id, argument)
            };
            return build(index + 1, [...args, argument], capturedArgumentScopes);
        }, currentScopes, body), entry.implicit ?? implicit);
    };
    return build(0, [], scopes);
}

/** an inductive type, like `Vec A n` or `Bool` */
class InductiveTypeValue extends Term {
    readonly dependencies: ReadonlySet<symbol>;
    readonly freeVariables: ReadonlySet<symbol>;
    constructor(
        public definition: InductiveDefinition,
        public parameters: Term[] = [],
        public indices: Term[] = []
    ) {
        super();
        definition.assertArity(parameters, indices);
        const metadata = unionTermMetadata([...parameters, ...indices]);
        this.dependencies = metadata.dependencies;
        this.freeVariables = metadata.freeVariables;
    }
    toString() {
        const args = [...this.parameters, ...this.indices];
        return args.length
            ? `${this.definition.name.name} ${args.map(argument => argument.toString()).join(" ")}`
            : this.definition.name.name;
    }
    type() { return new Universe(this.definition.universeLevel); }
    evaluate(vc: ValueContext) {
        const parameters = this.parameters.map(parameter => parameter.evaluate(vc));
        const indices = this.indices.map(index => index.evaluate(vc));
        return parameters.every((term, i) => term == this.parameters[i]) &&
            indices.every((term, i) => term == this.indices[i])
            ? this
            : new InductiveTypeValue(this.definition, parameters, indices);
    }
    evaluateIn(scopes: Scopes) {
        const parameters = this.parameters.map(parameter => parameter.evaluateIn(scopes));
        const indices = this.indices.map(index => index.evaluateIn(scopes));
        return parameters.every((term, i) => term == this.parameters[i]) &&
            indices.every((term, i) => term == this.indices[i])
            ? this
            : new InductiveTypeValue(this.definition, parameters, indices);
    }
    isDefEq(other: Term, scopes: Scopes) {
        const left = this.whnf(scopes), right = other.whnf(scopes);
        if(left != this || right != other) return left.isDefEq(right, scopes);
        return right instanceof InductiveTypeValue &&
            this.definition == right.definition &&
            termsAreDefEq(this.parameters, right.parameters, scopes) &&
            termsAreDefEq(this.indices, right.indices, scopes);
    }
    unifyInner(right: Term, scopes: Scopes) {
        return right instanceof InductiveTypeValue &&
            this.definition == right.definition &&
            unifyTermArrays(this.parameters, right.parameters, scopes) &&
            unifyTermArrays(this.indices, right.indices, scopes);
    }
    normalize(scopes: Scopes) {
        const parameters = this.parameters.map(parameter => parameter.normalize(scopes));
        const indices = this.indices.map(index => index.normalize(scopes));
        return parameters.every((term, i) => term == this.parameters[i]) &&
            indices.every((term, i) => term == this.indices[i])
            ? this
            : new InductiveTypeValue(this.definition, parameters, indices);
    }
}

/** a complete object! */
class Inductive extends Term {
    dependencies: ReadonlySet<symbol>;
    freeVariables: ReadonlySet<symbol>;
    constructor(
        public definition: InductiveDefinition,
        public constructorDefinition: ConstructorDefinition,
        public parameters: Term[],
        public fields: Term[],
        public resultIndices: Term[]
    ) {
        super();
        if(!definition.constructors.includes(constructorDefinition)) {
            throw new Error(`Constructor ${constructorDefinition.name.name} does not belong to ${definition.name.name}`);
        }
        definition.assertArity(parameters, resultIndices);
        if(fields.length != constructorDefinition.fields.length) {
            throw new Error(`Constructor ${constructorDefinition.name.name} expects ${constructorDefinition.fields.length} fields, got ${fields.length}`);
        }
        const metadata = unionTermMetadata([...parameters, ...fields, ...resultIndices]);
        this.dependencies = metadata.dependencies;
        this.freeVariables = metadata.freeVariables;
    }
    toString() {
        const args = [...this.parameters, ...this.fields];
        return args.length
            ? `${this.constructorDefinition.name.name}(${args.map(argument => argument.toString()).join(", ")})`
            : this.constructorDefinition.name.name;
    }
    type(scopes: Scopes) {
        return new InductiveTypeValue(
            this.definition,
            this.parameters.map(parameter => parameter.evaluateIn(scopes)),
            this.resultIndices.map(index => index.evaluateIn(scopes))
        );
    }
    evaluate(vc: ValueContext) {
        const parameters = this.parameters.map(parameter => parameter.evaluate(vc));
        const fields = this.fields.map(field => field.evaluate(vc));
        const resultIndices = this.resultIndices.map(index => index.evaluate(vc));
        return parameters.every((term, i) => term == this.parameters[i]) &&
            fields.every((term, i) => term == this.fields[i]) &&
            resultIndices.every((term, i) => term == this.resultIndices[i])
            ? this
            : new Inductive(this.definition, this.constructorDefinition, parameters, fields, resultIndices);
    }
    evaluateIn(scopes: Scopes) {
        const parameters = this.parameters.map(parameter => parameter.evaluateIn(scopes));
        const fields = this.fields.map(field => field.evaluateIn(scopes));
        const resultIndices = this.resultIndices.map(index => index.evaluateIn(scopes));
        return parameters.every((term, i) => term == this.parameters[i]) &&
            fields.every((term, i) => term == this.fields[i]) &&
            resultIndices.every((term, i) => term == this.resultIndices[i])
            ? this
            : new Inductive(this.definition, this.constructorDefinition, parameters, fields, resultIndices);
    }
    isDefEq(other: Term, scopes: Scopes) {
        const left = this.whnf(scopes), right = other.whnf(scopes);
        if(left != this || right != other) return left.isDefEq(right, scopes);
        return right instanceof Inductive &&
            this.definition == right.definition &&
            this.constructorDefinition == right.constructorDefinition &&
            termsAreDefEq(this.parameters, right.parameters, scopes) &&
            termsAreDefEq(this.fields, right.fields, scopes) &&
            termsAreDefEq(this.resultIndices, right.resultIndices, scopes);
    }
    unifyInner(right: Term, scopes: Scopes) {
        return right instanceof Inductive &&
            this.definition == right.definition &&
            this.constructorDefinition == right.constructorDefinition &&
            unifyTermArrays(this.parameters, right.parameters, scopes) &&
            unifyTermArrays(this.fields, right.fields, scopes) &&
            unifyTermArrays(this.resultIndices, right.resultIndices, scopes);
    }
    normalize(scopes: Scopes) {
        const parameters = this.parameters.map(parameter => parameter.normalize(scopes));
        const fields = this.fields.map(field => field.normalize(scopes));
        const resultIndices = this.resultIndices.map(index => index.normalize(scopes));
        return parameters.every((term, i) => term == this.parameters[i]) &&
            fields.every((term, i) => term == this.fields[i]) &&
            resultIndices.every((term, i) => term == this.resultIndices[i])
            ? this
            : new Inductive(this.definition, this.constructorDefinition, parameters, fields, resultIndices);
    }
}

/** holds information about a recursion, used internally for induction reasons */
interface RecursiveFieldInfo {
    readonly index: number;
    readonly field: FieldDefinition;
    readonly familyType: InductiveTypeValue;
}
/** apply an eliminator motive to the indices then the eliminated value */
function applyInductiveMotive(motive: Term, indices: Term[], value: Term) {
    let result = motive;
    for(const index of indices) result = new Call(result, index);
    return new Call(result, value);
}

/** inductive definitions are the first structure I've made that isn't an "expression". so, they don't get
"evaluated" exactly... instead, they get "installed" into a scope. */
interface InstalledInductiveDefinition {
    readonly definition: InductiveDefinition;
    readonly scopes: Scopes;
    readonly familyTerm: Term;
    readonly familyType: Term;
    readonly constructorTerms: ReadonlyMap<symbol, Term>;
    readonly constructorTypes: ReadonlyMap<symbol, Term>;
}
class InductiveDefinition {
    constructor(
        public name: Name,
        public universeLevel: number, // eventually this will be paramaterized maybe?
        public parameters: FieldDefinition[],
        public indices: FieldDefinition[],
        public constructors: readonly ConstructorDefinition[]
    ) {
        const constructorIds = new Set<symbol>();
        for(const constructor of constructors) {
            if(constructor.name.id == name.id) {
                throw new Error(`Constructor ${constructor.name.name} cannot have the same identity as its family`);
            }
            if(constructorIds.has(constructor.name.id)) {
                throw new Error(`Duplicate constructor name ${constructor.name.name} in ${name.name}`);
            }
            constructorIds.add(constructor.name.id);
        }
        this.assertDistinctBinders([...parameters, ...indices], `${name.name} family`);
        for(const constructor of constructors) {
            this.assertDistinctBinders([...parameters, ...constructor.fields], `${constructor.name.name} constructor`);
            if(constructor.resultIndices == undefined && indices.length > 0) {
                throw new Error(`Indexed constructor ${constructor.name.name} must provide resultIndices`);
            }
        }
    }
    /** throws errors if a duplicate binder is found */
    assertDistinctBinders(entries: FieldDefinition[], description: string) {
        const seen = new Set<symbol>();
        for(const entry of entries) {
            if(seen.has(entry.binder.id)) throw new Error(`Binder ${entry.binder.name} is reused in ${description}`);
            seen.add(entry.binder.id);
        }
    }
    /** throws errors if the length of provided lists is wrong */
    assertArity(parameters: Term[], indices: Term[]) {
        if(parameters.length != this.parameters.length) {
            throw new Error(`${this.name.name} expects ${this.parameters.length} parameters, got ${parameters.length}`);
        }
        if(indices.length != this.indices.length) {
            throw new Error(`${this.name.name} expects ${this.indices.length} indices, got ${indices.length}`);
        }
    }
    /** add parameters to a scope */
    scopesForParameters(parameterValues: Term[], scopes: Scopes): Scopes {
        if(parameterValues.length != this.parameters.length) {
            throw new Error(`${this.name.name} expects ${this.parameters.length} parameters, got ${parameterValues.length}`);
        }
        let currentScopes = scopes;
        for(let i = 0; i < this.parameters.length; i++) {
            const parameter = this.parameters[i]!;
            const expectedType = parameter.type(currentScopes).evaluateIn(currentScopes);
            const value = parameterValues[i]!.evaluateIn(currentScopes);
            const actualType = value.type(currentScopes).whnf(currentScopes);
            if(!actualType.isDefEq(expectedType, currentScopes)) {
                throw new Error(`Parameter ${parameter.binder.name} of ${this.name.name} has type ${actualType.toString()}, expected ${expectedType.toString()}`);
            }
            currentScopes = {
                ...currentScopes,
                tc: currentScopes.tc.extend(parameter.binder.id, expectedType),
                vc: currentScopes.vc.extend(parameter.binder.id, value)
            };
        }
        return currentScopes;
    }
    /** look for more copies of this type in its constructor declaration */
    private checkRecursiveOccurrence(
        type: Term,
        scopes: Scopes,
        parameterValues: Term[],
        constructor: ConstructorDefinition,
        field: FieldDefinition,
        positivity: boolean,
        isDirectPosition: boolean,
        path: string,
        active = new Set<Term>()
    ): void {
        const reduced = type.whnf(scopes);
        if(active.has(reduced)) return;
        active.add(reduced);
        try {
            if(reduced instanceof InductiveTypeValue) {
                if(reduced.definition == this) {
                    if(!positivity) {
                        throw new Error(`Positivity was violated in ${this.name.name}.${constructor.name.name} (${path}, field ${field.binder.name}; recursive occurrence in a negative position)`);
                    } else if(!isDirectPosition) {
                        throw new Error(`Nested recursive occurrence in ${this.name.name}.${constructor.name.name} is not supported yet (${path}, field ${field.binder.name}; only direct recursive fields are currently supported)`);
                    } else if(!termsAreDefEq(reduced.parameters, parameterValues, scopes)) {
                        throw new Error(`Non-uniform recursive parameters in ${this.name.name}.${constructor.name.name} (field ${field.binder.name}; not supported yet)`);
                    }
                    return;
                }
                // check all parameters and indices for recursive stuff
                const args = [...reduced.parameters, ...reduced.indices];
                for(let i = 0; i < args.length; i++) {
                    const argument = args[i]!;
                    const argumentSort = argument.type(scopes).whnf(scopes);
                    if(argumentSort instanceof Universe) {
                        this.checkRecursiveOccurrence(
                            argument, scopes, parameterValues, constructor, field, positivity, false,
                            `${path} -> ${reduced.definition.name.name} argument ${i + 1}`, active
                        );
                    }
                }
                return;
            } else if(reduced instanceof PiType) {
                // domains reverse positivity...
                this.checkRecursiveOccurrence(
                    reduced.inType, scopes, parameterValues, constructor, field, !positivity, false,
                    `${path} -> function domain`, active
                );
                const binder = new Name(`_positivity_${field.binder.name}`);
                const neutral = new Variable(binder, reduced.inType);
                const closureScopes: Scopes = {...reduced.outType.scopes, mc: scopes.mc};
                const codomain = reduced.outType.onVariable(neutral, closureScopes);
                const codomainScopes = neutral.addTo(closureScopes);
                // ...while codomains keep it the same
                this.checkRecursiveOccurrence(
                    codomain, codomainScopes, parameterValues, constructor, field,
                    positivity, false,
                    `${path} -> function codomain`, active
                );
                return;
            } else if(reduced instanceof Call) {
                // inspect neutral calls
                this.checkRecursiveOccurrence(
                    reduced.func, scopes, parameterValues, constructor, field,
                    positivity, false, `${path} -> function`, active
                );
                const argumentSort = reduced.arg.type(scopes).whnf(scopes);
                if(argumentSort instanceof Universe) {
                    this.checkRecursiveOccurrence(
                        reduced.arg, scopes, parameterValues, constructor, field,
                        positivity, false, `${path} -> type argument`, active
                    );
                }
                return;
            } else if(reduced instanceof Metavariable) {
                throw new Error(`Cannot verify positivity of ${this.name.name}.${constructor.name.name} (field ${field.binder.name}; contains an unresolved type metavariable ${reduced.toString()})`);
            }
        } finally { // this is the first time I have ever used finally
            active.delete(reduced);
        }
    }
    /** ensure that all constructors are "positive".
    positivity is weird. basically, it has to do with which kinds of types can appear in a constructor declaration
    while keeping it valid for induction by ensuring that only "smaller" arguments can be passed in. */
    validatePositivity(scopes: Scopes): void {
        let parameterScopes = scopes;
        const parameterValues: Term[] = [];
        for(const parameter of this.parameters) {
            const parameterType = parameter.type(parameterScopes).evaluateIn(parameterScopes);
            if(!(parameterType.type(parameterScopes).whnf(parameterScopes) instanceof Universe)) {
                throw new Error(`Parameter ${parameter.binder.name} of ${this.name.name} does not have Universe type`);
            }
            const neutral = new Variable(parameter.binder, parameterType);
            parameterValues.push(neutral);
            parameterScopes = neutral.addTo(parameterScopes);
        }
        for(const constructor of this.constructors) {
            let fieldScopes = parameterScopes;
            for(const field of constructor.fields) {
                const fieldType = field.type(fieldScopes).evaluateIn(fieldScopes).whnf(fieldScopes);
                if(!(fieldType.type(fieldScopes).whnf(fieldScopes) instanceof Universe)) {
                    throw new Error(`Field ${field.binder.name} of ${constructor.name.name} in ${this.name.name} does not have Universe type`);
                }
                this.checkRecursiveOccurrence(fieldType, fieldScopes, parameterValues, constructor, field, true, true, `field ${field.binder.name}`);
                const neutral = new Variable(field.binder, fieldType);
                fieldScopes = neutral.addTo(fieldScopes);
            }
        }
    }
    /** determine which fields in this definition are recursive */
    analyzeRecursiveFields(constructor: ConstructorDefinition, parameterValues: Term[], scopes: Scopes, fieldValues?: Term[]): RecursiveFieldInfo[] {
        if(!this.constructors.includes(constructor)) {
            throw new Error(`Constructor ${constructor.name.name} does not belong to ${this.name.name}`);
        }
        if(fieldValues != undefined && fieldValues.length != constructor.fields.length) {
            throw new Error(`Constructor ${constructor.name.name} expects ${constructor.fields.length} fields, got ${fieldValues.length}`);
        }
        // add them to the scope one at a time...
        let currentScopes = this.scopesForParameters(parameterValues, scopes);
        const recursiveFields: RecursiveFieldInfo[] = [];
        for(let i = 0; i < constructor.fields.length; i++) {
            const field = constructor.fields[i]!;
            const fieldType = field.type(currentScopes).evaluateIn(currentScopes).whnf(currentScopes);
            const fieldValue = fieldValues?.[i] ?? new Variable(field.binder, fieldType);
            if(fieldValues != undefined) {
                const actualFieldType = fieldValue.type(currentScopes).whnf(currentScopes);
                if(!actualFieldType.isDefEq(fieldType, currentScopes)) {
                    throw new Error(
                        `Field ${field.binder.name} of ${constructor.name.name} has type ${actualFieldType.toString()}, expected ${fieldType.toString()}`
                    );
                }
            }
            // recursive!
            if(fieldType instanceof InductiveTypeValue && fieldType.definition == this) {
                if(!termsAreDefEq(fieldType.parameters, parameterValues, currentScopes)) {
                    throw new Error(`Non-uniform recursion is not supported (yet?)`);
                }
                recursiveFields.push({index: i, field, familyType: fieldType});
            }
            currentScopes = {
                ...currentScopes,
                tc: currentScopes.tc.extend(field.binder.id, fieldType),
                vc: currentScopes.vc.extend(field.binder.id, fieldValue)
            };
        }
        return recursiveFields;
    }
    /** construct an object directly*/
    buildConstructorValue(constructor: ConstructorDefinition, parameterValues: Term[], fieldValues: Term[], fieldScopes: Scopes) {
        if(!this.constructors.includes(constructor)) {
            throw new Error(`Constructor ${constructor.name.name} does not belong to ${this.name.name}`);
        }
        if(fieldValues.length != constructor.fields.length) {
            throw new Error(`Constructor ${constructor.name.name} expects ${constructor.fields.length} fields, got ${fieldValues.length}`);
        }
        const proposedIndices = constructor.resultIndices?.(fieldScopes) ?? [];
        const resultIndices = this.checkedResultIndices(constructor, parameterValues, proposedIndices, fieldScopes);
        return new Inductive(this, constructor, parameterValues, fieldValues, resultIndices);
    }
    /** determine the expected type for a recursor */
    constructorCaseType(constructor: ConstructorDefinition, parameterValues: Term[], motive: Term, scopes: Scopes) {
        if(!this.constructors.includes(constructor)) {
            throw new Error(`Constructor ${constructor.name.name} does not belong to ${this.name.name}`);
        }
        const parameterScopes = this.scopesForParameters(parameterValues, scopes);
        return buildPiTypeTelescope(constructor.fields, parameterScopes, (fieldValues, fieldScopes) => {
            const recursiveFields = this.analyzeRecursiveFields(constructor, parameterValues, scopes, fieldValues);
            const constructorValue = this.buildConstructorValue(constructor, parameterValues, fieldValues, fieldScopes);
            const buildHypotheses = (index: number, currentScopes: Scopes): Term => {
                if(index == recursiveFields.length) {
                    return applyInductiveMotive(motive, constructorValue.resultIndices, constructorValue);
                }
                const recursiveField = recursiveFields[index]!, recursiveValue = fieldValues[recursiveField.index]!;
                const ihType = applyInductiveMotive(motive, recursiveField.familyType.indices, recursiveValue);
                if(!(ihType.type(currentScopes).whnf(currentScopes) instanceof Universe)) {
                    throw new Error(`Induction hypothesis for ${recursiveField.field.binder.name} is not a type`);
                }
                const ihName = new Name(`${recursiveField.field.binder.name}_ih`);
                const ihVar = new Variable(ihName, ihType);
                const innerScopes = ihVar.addTo(currentScopes);
                const body = buildHypotheses(index + 1, innerScopes);
                return new PiType(ihName, ihType, new TypeClosure(
                    ihName, ihType, nextScopes => {
                        const argument = scopedValue(nextScopes, ihName);
                        const capturedArgumentScopes: Scopes = {
                            ...currentScopes,
                            mc: nextScopes.mc,
                            tc: currentScopes.tc.extend(ihName.id, ihType),
                            vc: currentScopes.vc.extend(ihName.id, argument)
                        };
                        return buildHypotheses(index + 1, capturedArgumentScopes);
                    }, currentScopes, body));
            };
            return buildHypotheses(0, fieldScopes);
        });
    }
    familyTerm(scopes: Scopes) {
        // reset the implicitness flags here (you should be able to put List Nat as a parameter type explicitly)
        const entries = [...this.parameters, ...this.indices].map(entry => ({...entry, implicit: false}));
        return buildPiTelescope(entries, scopes, (args) => {
            const parameterValues = args.slice(0, this.parameters.length);
            const indexValues = args.slice(this.parameters.length);
            return new InductiveTypeValue(this, parameterValues, indexValues);
        });
    }
    private checkedResultIndices(
        constructor: ConstructorDefinition,
        parameterValues: Term[],
        proposedIndices: Term[],
        fieldScopes: Scopes
    ) {
        this.assertArity(parameterValues, proposedIndices);
        let indexScopes = fieldScopes;
        const checked: Term[] = [];
        // I don't know of a better way to do this than just by indices
        for(let i = 0; i < this.indices.length; i++) {
            const indexDefinition = this.indices[i]!;
            const expectedIndexType = indexDefinition.type(indexScopes).evaluateIn(indexScopes);
            if(!(expectedIndexType.type(indexScopes).whnf(indexScopes) instanceof Universe)) {
                throw new Error(`Index ${indexDefinition.binder.name} of ${this.name.name} does not have Universe type`);
            }
            const indexValue = proposedIndices[i]!.evaluateIn(indexScopes);
            const actualIndexType = indexValue.type(indexScopes).whnf(indexScopes);
            if(!actualIndexType.isDefEq(expectedIndexType, indexScopes)) {
                throw new Error(`Constructor ${constructor.name.name} produces an invalid ${indexDefinition.binder.name} index: expected ${expectedIndexType.toString()}, got ${actualIndexType.toString()}`);
            }
            checked.push(indexValue);
            indexScopes = {
                ...indexScopes,
                tc: indexScopes.tc.extend(indexDefinition.binder.id, expectedIndexType),
                vc: indexScopes.vc.extend(indexDefinition.binder.id, indexValue)
            };
        }
        return checked;
    }
    construct(constructor: ConstructorDefinition, scopes: Scopes) {
        if(!this.constructors.includes(constructor)) {
            throw new Error(`Constructor ${constructor.name.name} does not belong to ${this.name.name}`);
        }
        const entries = [...this.parameters, ...constructor.fields];
        return buildPiTelescope(entries, scopes, (args, finalScopes) => {
            const parameterValues = args.slice(0, this.parameters.length);
            const fieldValues = args.slice(this.parameters.length);
            const proposedIndices = constructor.resultIndices?.(finalScopes) ?? [];
            const resultIndices = this.checkedResultIndices(
                constructor,
                parameterValues,
                proposedIndices,
                finalScopes
            );
            return new Inductive(this, constructor, parameterValues, fieldValues, resultIndices);
        });
    }
    /** register all relevant data into the given scope */
    install(scopes: Scopes): InstalledInductiveDefinition {
        if(scopes.tc.has(this.name.id)) throw new Error(`Name ${this.name.name} is already defined`);
        for(const constructor of this.constructors) {
            if(scopes.tc.has(constructor.name.id)) throw new Error(`Name ${constructor.name.name} is already defined`);
        }
        this.validatePositivity(scopes); // ensure there are no evil recursive definitions
        const familyTerm = this.familyTerm(scopes);
        const familyType = familyTerm.type(scopes);
        let currentScopes: Scopes = {
            ...scopes,
            tc: scopes.tc.extend(this.name.id, familyType),
            vc: scopes.vc.extend(this.name.id, familyTerm)
        };
        const constructorTerms = new Map<symbol, Term>(), constructorTypes = new Map<symbol, Term>();
        for(const constructor of this.constructors) {
            const constructorTerm = this.construct(constructor, currentScopes);
            const constructorType = constructorTerm.type(currentScopes);
            constructorTerms.set(constructor.name.id, constructorTerm);
            constructorTypes.set(constructor.name.id, constructorType);
            currentScopes = {
                ...currentScopes,
                tc: currentScopes.tc.extend(constructor.name.id, constructorType),
                vc: currentScopes.vc.extend(constructor.name.id, constructorTerm)
            };
        }
        return {
            definition: this,
            scopes: currentScopes,
            familyTerm,
            familyType,
            constructorTerms,
            constructorTypes
        };
    }
}

/** inductive recursion!! very fancy (but also complicated) */
class InductiveRec extends Term {
    readonly dependencies: ReadonlySet<symbol>;
    readonly freeVariables: ReadonlySet<symbol>;
    readonly cases: ReadonlyMap<symbol, Term>;
    constructor(
        public definition: InductiveDefinition,
        public parameters: Term[],
        public motive: Term,
        cases: ReadonlyMap<symbol, Term>,
        public variable: Term
    ) {
        super();
        if(parameters.length != definition.parameters.length) {
            throw new Error(`${definition.name.name} expects ${definition.parameters.length} parameters, got ${parameters.length}`);
        }
        // it's often convenient to copy this one
        const copiedCases = new Map(cases);
        const knownConstructors = new Set(definition.constructors.map(constructor => constructor.name.id));
        for(const constructor of definition.constructors) {
            if(!copiedCases.has(constructor.name.id)) throw new Error(`Missing eliminator case for ${constructor.name.name}`);
        }
        for(const id of copiedCases.keys()) {
            if(!knownConstructors.has(id)) throw new Error(`Eliminator contains a case that does not belong to ${definition.name.name}`);
        }
        this.cases = copiedCases;
        const terms = [...parameters, motive, ...copiedCases.values(), variable];
        const metadata = unionTermMetadata(terms);
        this.dependencies = metadata.dependencies;
        this.freeVariables = metadata.freeVariables;
    }
    toString() {
        const cases = this.definition.constructors.map(constructor => `${constructor.name.name} => ${this.cases.get(constructor.name.id)!.toString()}`).join(", ");
        const parameters = this.parameters.length ? ` ${this.parameters.map(x => x.toString()).join(" ")}` : "";
        return `${this.definition.name.name}.rec${parameters} [${cases}] ${this.variable.toString()}`;
    }
    /** apply the motive to some dummy values to check it */
    private checkMotive(scopes: Scopes) {
        let currentScopes = this.definition.scopesForParameters(this.parameters, scopes);
        const indexVariables: Term[] = [];
        for(const indexDefinition of this.definition.indices) {
            const indexType = indexDefinition.type(currentScopes).evaluateIn(currentScopes);
            if(!(indexType.type(currentScopes).whnf(currentScopes) instanceof Universe)) {
                throw new Error(`Index ${indexDefinition.binder.name} of ${this.definition.name.name} is not well-typed`);
            }
            const variable = new Variable(indexDefinition.binder, indexType);
            indexVariables.push(variable);
            currentScopes = variable.addTo(currentScopes);
        }
        const familyType = new InductiveTypeValue(this.definition, this.parameters, indexVariables);
        const value = new Variable(new Name(`_${this.definition.name.name.toLowerCase()}`), familyType);
        const valueScopes = value.addTo(currentScopes);
        const result = applyInductiveMotive(this.motive, indexVariables, value);
        if(!(result.type(valueScopes).whnf(valueScopes) instanceof Universe)) {
            throw new Error(`Motive for ${this.definition.name.name} must return a type`);
        }
    }
    /** ensure that all constructor types are correct */
    private checkCases(scopes: Scopes) {
        for(const constructor of this.definition.constructors) {
            const branch = this.cases.get(constructor.name.id)!;
            const expectedType = this.definition.constructorCaseType(constructor, this.parameters, this.motive, scopes);
            const actualType = branch.type(scopes).whnf(scopes);
            if(!actualType.isDefEq(expectedType, scopes)) {
                throw new Error(`Eliminator case ${constructor.name.name} has type ${actualType.toString()}, expected ${expectedType.toString()}`);
            }
        }
    }
    /** this runs a few checks as well (couldn't find a better place to put it) */
    type(scopes: Scopes) {
        const inType = this.variable.type(scopes).whnf(scopes);
        if(!(inType instanceof InductiveTypeValue) || inType.definition != this.definition) {
            throw new Error(`Cannot eliminate ${this.variable.toString()} as ${this.definition.name.name}`);
        }
        if(!termsAreDefEq(inType.parameters, this.parameters, scopes)) {
            throw new Error(`Eliminator parameters do not match the type of ${this.variable.toString()}`);
        }
        this.checkMotive(scopes);
        this.checkCases(scopes);
        const resultType = applyInductiveMotive(this.motive, inType.indices, this.variable);
        if(!(resultType.type(scopes).whnf(scopes) instanceof Universe)) {
            throw new Error(`Eliminator result for ${this.definition.name.name} is not a type`);
        }
        return resultType;
    }
    evaluate(vc: ValueContext) {
        const parameters = this.parameters.map(parameter => parameter.evaluate(vc));
        const motive = this.motive.evaluate(vc);
        const cases = new Map([...this.cases].map(([id, value]) => [id, value.evaluate(vc)]));
        const variable = this.variable.evaluate(vc);
        if(parameters.every((x, i) => x == this.parameters[i]) && motive == this.motive && [...cases].every(([id, value]) => value == this.cases.get(id)) && variable == this.variable) return this;
        return new InductiveRec(this.definition, parameters, motive, cases, variable);
    }
    evaluateIn(scopes: Scopes) {
        const parameters = this.parameters.map(parameter => parameter.evaluateIn(scopes));
        const motive = this.motive.evaluateIn(scopes);
        const cases = new Map([...this.cases].map(([id, value]) => [id, value.evaluateIn(scopes)]));
        const variable = this.variable.evaluateIn(scopes);
        if(parameters.every((x, i) => x == this.parameters[i]) && motive == this.motive &&
            [...cases].every(([id, value]) => value == this.cases.get(id)) && variable == this.variable) return this;
        return new InductiveRec(this.definition, parameters, motive, cases, variable);
    }
    whnf(scopes: Scopes) {
        const variable = this.variable.whnf(scopes);
        if(!(variable instanceof Inductive) || variable.definition != this.definition) {
            return variable == this.variable
                ? this
                : new InductiveRec(this.definition, this.parameters, this.motive, this.cases, variable);
        }
        if(!termsAreDefEq(variable.parameters, this.parameters, scopes)) {
            return variable == this.variable
                ? this
                : new InductiveRec(this.definition, this.parameters, this.motive, this.cases, variable);
        }
        const constructor = variable.constructorDefinition;
        const branch = this.cases.get(constructor.name.id);
        if(branch == undefined) throw new Error(`No eliminator case supplied for ${constructor.name.name}`);
        const recursiveFields = this.definition.analyzeRecursiveFields(
            constructor,
            variable.parameters,
            scopes,
            variable.fields
        );
        let result: Term = branch;
        // apply a series of `Call`s in the appropriate oder
        for(const field of variable.fields) result = new Call(result, field);
        for(const recursiveField of recursiveFields) {
            const recursiveValue = variable.fields[recursiveField.index]!;
            const hypothesis = new InductiveRec(this.definition, variable.parameters, this.motive, this.cases, recursiveValue);
            result = new Call(result, hypothesis);
        }
        return result.whnf(scopes);
    }
    isDefEq(other: Term, scopes: Scopes): boolean {
        const left = this.whnf(scopes), right = other.whnf(scopes);
        if(left != this || right != other) return left.isDefEq(right, scopes);
        if(!(right instanceof InductiveRec) || this.definition != right.definition) return false;
        if(!termsAreDefEq(this.parameters, right.parameters, scopes) ||
            !this.motive.isDefEq(right.motive, scopes) ||
            !this.variable.isDefEq(right.variable, scopes)) return false;
        return this.definition.constructors.every(constructor =>
            this.cases.get(constructor.name.id)!.isDefEq(right.cases.get(constructor.name.id)!, scopes)
        );
    }
    unifyInner(right: Term, scopes: Scopes) {
        if(!(right instanceof InductiveRec) || this.definition != right.definition) return false;
        if(!unifyTermArrays(this.parameters, right.parameters, scopes) ||
            !this.motive.unify(right.motive, scopes) ||
            !this.variable.unify(right.variable, scopes)) return false;
        return this.definition.constructors.every(constructor =>
            this.cases.get(constructor.name.id)!.unify(right.cases.get(constructor.name.id)!, scopes)
        );
    }
    normalize(scopes: Scopes): Term {
        const parameters = this.parameters.map(parameter => parameter.normalize(scopes));
        const motive = this.motive.normalize(scopes);
        const cases = new Map([...this.cases].map(([id, value]) => [id, value.normalize(scopes)]));
        const variable = this.variable.normalize(scopes);
        if(parameters.every((x, i) => x == this.parameters[i]) && motive == this.motive &&
            [...cases].every(([id, value]) => value == this.cases.get(id)) && variable == this.variable) return this;
        return new InductiveRec(this.definition, parameters, motive, cases, variable);
    }
}
/** constructs an induction expression */
class InductiveRecExpr extends Expression {
    constructor(
        public definition: InductiveDefinition,
        public motive: Expression,
        public cases: ReadonlyMap<symbol, Expression>,
        public variable: Expression
    ) { super(); }
    toString() {
        const renderedCases = this.definition.constructors.map(constructor => {
            const branch = this.cases.get(constructor.name.id);
            return `${constructor.name.name} => ${branch?.toString() ?? "<missing>"}`;
        }).join(", ");
        return `${this.definition.name.name}.rec [${renderedCases}] ${this.variable.toString()}`;
    }
    check(scopes: Scopes) {
        let result: InductiveRec | undefined;
        const succeeded = scopes.mc.transaction(() => {
            const knownConstructors = new Set(this.definition.constructors.map(constructor => constructor.name.id));
            for(const constructor of this.definition.constructors) {
                if(!this.cases.has(constructor.name.id)) throw new Error(`Missing eliminator case for ${constructor.name.name}`);
            }
            for(const id of this.cases.keys()) {
                if(!knownConstructors.has(id)) {
                    throw new Error(`Eliminator contains a case that does not belong to ${this.definition.name.name}`);
                }
            }
            const variable = this.variable.check(scopes);
            const vtype = variable.type(scopes).whnf(scopes);
            if(!(vtype instanceof InductiveTypeValue) ||
                vtype.definition != this.definition) {
                throw new Error(`Cannot eliminate ${variable.toString()} as ${this.definition.name.name}`);
            }
            const parameters = [...vtype.parameters];
            const motive = this.motive.check(scopes);
            const checkedCases = new Map<symbol, Term>();
            for(const constructor of this.definition.constructors) {
                const branchExpression = this.cases.get(constructor.name.id)!;
                const expectedBranchType = this.definition.constructorCaseType(constructor, parameters, motive, scopes);
                // check the other way (to potentially assign more stuff)
                const checkedBranch = branchExpression.verify(scopes, expectedBranchType);
                checkedCases.set(constructor.name.id, checkedBranch);
            }
            const eliminator = new InductiveRec(this.definition, parameters, motive, checkedCases, variable);
            eliminator.type(scopes); // this runs some checks
            result = eliminator;
            return true;
        });
        if(!succeeded || result == undefined) throw new Error(`Failed to elaborate ${this.definition.name.name} eliminator`);
        return result;
    }
}

/////////////////////////////////////////////////////////////////////////////////////////////////////////////////////
// let's run some tests!!! (why are there so many)
const scopes = {tc: new TypeContext(), vc: new ValueContext(), mc: new MetaContext()};

// the simplest "test" function imaginable
function test(description: string, condition: (boolean | (() => boolean))) {
    try {
        const result = typeof condition == "function" ? condition() : condition;
        if(result) console.info(`test passed: ${description}`);
        else console.warn(`test failed: ${description}`);
    } catch(e) {
        console.warn(`test failed: ${description} (threw an error: ${e?.toString()})`);
    }
}

// ensuring that the type checker does not allow incorrect expressions
function expectThrows(description: string, action: () => unknown) {
    let didThrow = false, thrown: unknown;
    try { thrown = action(); } catch(error) { didThrow = true; thrown = error; }
    if(!didThrow) console.warn(`${description} (expected an error, got ${thrown?.toString()})`);
    if(!(thrown instanceof Error)) console.warn(`${description} (threw a non-Error value: ${thrown?.toString()})`);
    else console.info(`test passed: ${description}`);
}
expectThrows("cannot apply a universe", () => {
    new CallExpr(new UniverseExpr(0), new UniverseExpr(0)).check(scopes);
});
expectThrows("cannot apply a function to an incorrectly typed argument", () => {
    const A = new Name("A");
    const identity = new PiExpr(A, new UniverseExpr(0), new IdExpr(A));
    const expr = new CallExpr(identity, new UniverseExpr(0));
    expr.check(scopes);
});
expectThrows("function type domain must be a type", () => {
    const x = new Name("x"), F = new Name("F");
    const identity = new PiExpr(x, new UniverseExpr(0), new IdExpr(x));
    const invalidType = new PiTypeExpr(F, identity, new UniverseExpr(0));
    invalidType.check(scopes);
});
expectThrows("function type codomain must be a type", () => {
    const A = new Name("A"), x = new Name("x");
    const identity = new PiExpr(x, new UniverseExpr(0), new IdExpr(x));
    const invalidType = new PiTypeExpr(A, new UniverseExpr(0), identity);
    invalidType.check(scopes);
});

// definitional equality tests
function testDefEq(description: string, left: Term, right: Term, testScopes: Scopes, expected: boolean) {
    try {
        const forward = left.isDefEq(right, testScopes);
        const backward = right.isDefEq(left, testScopes);
        if(forward != expected || backward != expected) {
            console.warn(`test failed: ${description} (expected ${expected}, got ltr ${forward}, rtl ${backward})`);
        } else console.info(`test passed: ${description}`);
    } catch (e) {
        console.warn(`test failed: ${description} (threw an error: ${e?.toString()})`);
    }
}

// utility function for creating a new variable and then adding it to an environment
function bindNew(baseScopes: Scopes, name: Name, declaredType: Term) {
    const variable = new Variable(name, declaredType);
    return {variable, scopes: {
        ...baseScopes,
        tc: baseScopes.tc.extend(name.id, declaredType),
        vc: baseScopes.vc.extend(name.id, variable)
    }};
}

// ok, tests for real this time!
testDefEq("identical universes are definitionally equal", new Universe(0), new Universe(0), scopes, true);
testDefEq("different universes are not definitionally equal", new Universe(0), new Universe(1), scopes, false);

const sharedName = new Name("x"), sharedType = new Universe(0);
const sameSymbol = bindNew(scopes, sharedName, sharedType);
const sameSymbolCopy = new Variable(sharedName, sharedType);
testDefEq("variables with the same symbol are equal", sameSymbol.variable, sameSymbolCopy, sameSymbol.scopes, true);

const firstVariable = bindNew(scopes, new Name("x"), sharedType);
const secondVariable = bindNew(firstVariable.scopes, new Name("x"), sharedType);
testDefEq("variables with the same name but different symbols are unequal", firstVariable.variable, secondVariable.variable, secondVariable.scopes, false);

const leftPiType = (x => new PiTypeExpr(x, new UniverseExpr(0), new IdExpr(x)))(new Name("x")).check(scopes);
const rightPiType = (y => new PiTypeExpr(y, new UniverseExpr(0), new IdExpr(y)))(new Name("y")).check(scopes);
testDefEq("alpha-equivalent dependent function types are equal", leftPiType, rightPiType, scopes, true);

const piTypeA = new PiTypeExpr(new Name("x"), new UniverseExpr(0), new UniverseExpr(0)).check(scopes);
const piTypeB = new PiTypeExpr(new Name("y"), new UniverseExpr(1), new UniverseExpr(0)).check(scopes);
const piTypeC = new PiTypeExpr(new Name("z"), new UniverseExpr(0), new UniverseExpr(1)).check(scopes);
testDefEq("dependent function types with different domains are unequal", piTypeA, piTypeB, scopes, false);
testDefEq("dependent function types with different codomains are unequal", piTypeA, piTypeC, scopes, false);

const identityApplication = (x => new CallExpr(
    new PiExpr(x, new UniverseExpr(1), new IdExpr(x)),
    new UniverseExpr(0)
))(new Name("x")).check(scopes);
testDefEq("identity applied to an argument equals that argument", identityApplication, new Universe(0), scopes, true);

const functionType = new PiTypeExpr(new Name("x"), new UniverseExpr(0), new UniverseExpr(0)).check(scopes);
const neutralFunction = bindNew(scopes, new Name("f"), functionType);
const neutralA = bindNew(neutralFunction.scopes, new Name("A"), new Universe(0));
const neutralB = bindNew(neutralA.scopes, new Name("B"), new Universe(0));
const applicationA = new Call(neutralFunction.variable, neutralA.variable);
const applicationACopy = new Call(neutralFunction.variable, neutralA.variable);
const applicationB = new Call(neutralFunction.variable, neutralB.variable);
testDefEq("neutral applications with equal functions and arguments are equal", applicationA, applicationACopy, neutralB.scopes, true);
testDefEq("neutral applications with different arguments are unequal", applicationA, applicationB, neutralB.scopes, false);

const polymorphicIdentity = ((A, x) => new PiExpr(
    A,
    new UniverseExpr(1),
    new PiExpr(x, new IdExpr(A), new IdExpr(x))
))(new Name("A"), new Name("x")).check(scopes);
const outerValue = polymorphicIdentity.evaluateIn(scopes);
if(!(outerValue instanceof ClosedPi)) console.warn("test failed: polymorphic identity evaluates to ClosedPi");
else console.info("test passed: polymorphic identity evaluates to ClosedPi");

const identityAtType0 = outerValue.closure().apply(new Universe(0));
const identityAtType0Again = outerValue.closure().apply(new Universe(0));
const identityAtFunctionType = outerValue.closure().apply(functionType);
testDefEq("closures capturing the same environment are equal", identityAtType0, identityAtType0Again, scopes, true);
testDefEq("closures capturing different parameter types are unequal", identityAtType0, identityAtFunctionType, scopes, false);

const A1 = new Name("A"), x1 = new Name("x"), y1 = new Name("y"), A2 = new Name("B"), x2 = new Name("u"), y2 = new Name("v");

const nestedType1 = new PiTypeExpr(
    A1,
    new UniverseExpr(1),
    new PiTypeExpr(x1, new IdExpr(A1), new PiTypeExpr(y1, new IdExpr(A1), new IdExpr(A1)))
).check(scopes);
// same type, with all variable names changed
const nestedType2 = new PiTypeExpr(
    A2,
    new UniverseExpr(1),
    new PiTypeExpr(x2, new IdExpr(A2), new PiTypeExpr(y2, new IdExpr(A2), new IdExpr(A2)))
).check(scopes);
testDefEq("nested dependent function types are alpha-equivalent", nestedType1, nestedType2, scopes, true);

const A3 = new Name("A"), x3 = new Name("x"), y3 = new Name("y"), A4 = new Name("B"), x4 = new Name("u"), y4 = new Name("v");
const nestedFunction1 = new PiExpr(
    A3,
    new UniverseExpr(1),
    new PiExpr(x3, new IdExpr(A3), new PiExpr(y3, new IdExpr(A3), new IdExpr(x3)))
).check(scopes);
const nestedFunction2 = new PiExpr(
    A4,
    new UniverseExpr(1),
    new PiExpr(x4, new IdExpr(A4), new PiExpr(y4, new IdExpr(A4), new IdExpr(x4)))
).check(scopes);
// a function that returns y instead of x
const nestedFunction3 = new PiExpr(
    A4,
    new UniverseExpr(1),
    new PiExpr(x4, new IdExpr(A4), new PiExpr(y4, new IdExpr(A4), new IdExpr(y4)))
).check(scopes);
testDefEq("nested functions preserve alpha-equivalence", nestedFunction1, nestedFunction2, scopes, true);
testDefEq("nested functions distinguish different captured binders", nestedFunction2, nestedFunction3, scopes, false);

const capturedFunction = nestedFunction1.evaluateIn(scopes);

// specialization!
if(!(capturedFunction instanceof ClosedPi)) {
    console.warn("test failed: capture function evaluates to ClosedPi");
} else {
    console.info("test passed: capture function evaluates to ClosedPi");
    const functionAfterA = capturedFunction.closure().apply(new Universe());
    if(!(functionAfterA instanceof ClosedPi)) {
        console.warn("test failed: first nested closure evaluates to ClosedPi");
    } else {
        console.info("test passed: first nested closure evaluates to ClosedPi");
        const neutralX1 = bindNew(scopes, new Name("x1"), new Universe());
        const neutralX2 = bindNew(neutralX1.scopes, new Name("x2"), new Universe());
        const closureX1 = functionAfterA.closure().apply(neutralX1.variable);
        const closureX1Again = functionAfterA.closure().apply(neutralX1.variable);
        const closureX2 = functionAfterA.closure().apply(neutralX2.variable);
        testDefEq("closures capturing the same neutral value are equal", closureX1, closureX1Again, neutralX2.scopes, true);
        testDefEq("closures capturing different neutral values are unequal", closureX1, closureX2, neutralX2.scopes, false);
    }
}

const fName = new Name("f"), aName = new Name("a"), bName = new Name("b");
const fType = new PiTypeExpr(new Name("z"), new UniverseExpr(0), new UniverseExpr(0)).check(scopes);
const neutralF = bindNew(scopes, fName, fType);
const neutralA2 = bindNew(neutralF.scopes, aName, new Universe(0));
const neutralB2 = bindNew(neutralA2.scopes, bName, new Universe(0));
const identityExpr = (i => new PiExpr(i, new UniverseExpr(0), new IdExpr(i)))(new Name("i"));
const identityA2 = new CallExpr(identityExpr, new IdExpr(aName));
const doubleIdentityA = new CallExpr(identityExpr, identityA2);
const fDoubleIdentityA = new CallExpr(new IdExpr(fName), doubleIdentityA).check(neutralB2.scopes);
const fA = new CallExpr(new IdExpr(fName), new IdExpr(aName)).check(neutralB2.scopes);
const fB = new CallExpr(new IdExpr(fName), new IdExpr(bName)).check(neutralB2.scopes);
testDefEq("application arguments are beta-reduced before comparison", fDoubleIdentityA, fA, neutralB2.scopes, true);
testDefEq("beta-reduced arguments still distinguish different variables", fDoubleIdentityA, fB, neutralB2.scopes, false);

// utility function to ensure that re-applying `whnf` doesn't do anything special
function testWhnfIdempotence(description: string, term: Term, testScopes: Scopes) {
    try {
        const once = term.whnf(testScopes), twice = once.whnf(testScopes);
        test(description, once.constructor == twice.constructor && once.isDefEq(twice, testScopes) && twice.isDefEq(once, testScopes));
    } catch(e) {
        console.warn(`test failed: ${description} (threw an error: ${e?.toString()})`);
    }
}

testWhnfIdempotence("WHNF is idempotent on universes", new Universe(0), scopes);

const neutral = bindNew(scopes, new Name("neutral"), new Universe(0));
testWhnfIdempotence("WHNF is idempotent on neutral variables", neutral.variable, neutral.scopes);

const betaRedex = (x => new CallExpr(
    new PiExpr(x, new UniverseExpr(1), new IdExpr(x)),
    new UniverseExpr(0)
))(new Name("x")).check(scopes);
testWhnfIdempotence("WHNF is idempotent after beta-reduction", betaRedex, scopes);

const f = bindNew(scopes, new Name("f"), fType);
const a = bindNew(f.scopes, new Name("a"), new Universe(0));

const identityAppliedToA = (i => new CallExpr(
    new PiExpr(i, new UniverseExpr(0), new IdExpr(i)),
    new IdExpr(a.variable.name)
))(new Name("i"));
const neutralApplication2 = new CallExpr(
    new IdExpr(f.variable.name),
    identityAppliedToA
).check(a.scopes);
testWhnfIdempotence("WHNF is idempotent on neutral applications with reducible arguments", neutralApplication2, a.scopes);

const capturedC = bindNew(scopes, new Name("C"), new Universe(0));
const replacementD = bindNew(capturedC.scopes, new Name("D"), new Universe(0));
const originalVC = replacementD.scopes.vc;
const functionTerm = (x => new PiExpr(x, new UniverseExpr(0), new IdExpr(capturedC.variable.name)))(new Name("x")).check(replacementD.scopes);
const evaluatedFunction = functionTerm.evaluate(originalVC);
if(!(evaluatedFunction instanceof ClosedPi)) {
    console.warn("test failed: evaluated function is a ClosedPi");
} else {
    console.info("test passed: evaluated function is a ClosedPi");
    test("ClosedPi evaluation preserves object identity", evaluatedFunction.evaluate() == evaluatedFunction);
    test("ClosedPi preserves its original captured environment", evaluatedFunction.myScopes.vc == originalVC);
    // applying the function should still return C, not D.
    const functionResult = evaluatedFunction.closure().apply(replacementD.variable);
    test("ClosedPi applications use the original captured environment", functionResult instanceof Variable && functionResult.name.id == capturedC.variable.name.id);
}

const functionTypeTerm = (y => new PiTypeExpr(y, new UniverseExpr(0), new IdExpr(capturedC.variable.name)))(new Name("y")).check(replacementD.scopes);
const evaluatedFunctionType = functionTypeTerm.evaluate(originalVC);
if(!(evaluatedFunctionType instanceof ClosedPiType)) {
    console.warn("test failed: evaluated function is a ClosedPi (part 2)");
} else {
    console.info("test passed: evaluated function is a ClosedPi (part 2)");
    test("ClosedPiType evaluation preserves object identity", evaluatedFunctionType.evaluate() == evaluatedFunctionType);
    test("ClosedPiType preserves its original captured environment", evaluatedFunctionType.myScopes.vc == originalVC);
    const probe = new Variable(new Name("probe"), new Universe(0));
    const codomain = evaluatedFunctionType.outType.apply(probe);
    test("ClosedPiType codomain uses the original captured environment", codomain instanceof Variable && codomain.name.id == capturedC.variable.name.id);
}

/** helper function for checking if a term is 'beta-normal'. basically, false if `normalize` would do anything */
function isBetaNormal(term: Term, scopes: Scopes): boolean {
    if(term instanceof Universe) return true;
    else if(term instanceof Variable) {
        const head = term.whnf(scopes);
        if(head instanceof Variable && head.name.id == term.name.id) return true;
        else return isBetaNormal(head, scopes);
    } else if(term instanceof Call) {
        const func = term.func.whnf(scopes);
        if(func instanceof ClosedPi) return false;
        return isBetaNormal(term.func, scopes) && isBetaNormal(term.arg, scopes);
    } else if(term instanceof ClosedPiType) {
        const baseCtx = term.myScopes;
        const neutral = new Variable(term.binder, term.inType);
        const env = term.outType.getScopes(neutral, baseCtx), codomain = term.outType.compute(env);
        return isBetaNormal(term.inType, {...scopes, vc: baseCtx.vc}) && isBetaNormal(codomain, {...scopes, vc: env.vc});
    } else if(term instanceof PiType) {
        const baseCtx = term.outType.scopes;
        const neutral = new Variable(term.binder, term.inType);
        const env = term.outType.getScopes(neutral, baseCtx), codomain = term.outType.compute(env);
        return isBetaNormal(term.inType, {...scopes, vc: baseCtx.vc}) && isBetaNormal(codomain, {...scopes, vc: env.vc});
    } else if(term instanceof ClosedPi) {
        const baseCtx = term.myScopes.vc;
        const neutral = new Variable(term.binder, term.inType);
        const bodyCtx = baseCtx.extend(term.binder.id, neutral);
        return isBetaNormal(term.inType, {...scopes, vc: baseCtx}) && isBetaNormal(term.body, {...scopes, vc: bodyCtx});
    } else if(term instanceof Pi) {
        const neutral = new Variable(term.binder, term.inType);
        const bodyCtx = scopes.vc.extend(term.binder.id, neutral);
        return isBetaNormal(term.inType, scopes) && isBetaNormal(term.body, {...scopes, vc: bodyCtx});
    }
    return true;
}
function normalizeAndCheck(description: string, input: Term, expected: Term, testScopes: Scopes) {
    try {
        const result = input.normalize(testScopes);
        test(
            description,
            isBetaNormal(result, testScopes) && result.isDefEq(expected, testScopes) && expected.isDefEq(result, testScopes)
        );
        return result;
    } catch(e) {
        console.warn(`test failed: ${description} (threw an error: ${e?.toString()})`);
        return undefined;
    }
}

const aSymbol = new Name("a");
const aBinding = bindNew(scopes, aSymbol, new Universe(0));
const aVariable = aBinding.variable;
const aScopes = aBinding.scopes;
const identity = (x => new PiExpr(x, new UniverseExpr(0), new IdExpr(x)))(new Name("x"));
const anotherIdentity = new CallExpr(identity, new IdExpr(aSymbol)).check(aScopes);
normalizeAndCheck("identity application normalizes to its argument", anotherIdentity, aVariable, aScopes);

const innerIdentity = (y => new CallExpr(
    new PiExpr(y, new UniverseExpr(0), new IdExpr(y)),
    new IdExpr(aSymbol)
))(new Name("y"));
const evenMoreIdentity = (z => new CallExpr(
    new PiExpr(z, new UniverseExpr(0), new IdExpr(z)),
    innerIdentity
))(new Name("z")).check(aScopes);
normalizeAndCheck("nested identity applications fully normalize", evenMoreIdentity, aVariable, aScopes);

const func = new Name("f");
const ft = new PiTypeExpr(new Name("input"), new UniverseExpr(0), new UniverseExpr(0)).check(scopes);
const fBinding = bindNew(scopes, func, ft);
const aForF = bindNew(fBinding.scopes, aSymbol, new Universe(0));
const validInnerRedex = (i => new CallExpr(
    new PiExpr(i, new UniverseExpr(0), new IdExpr(i)),
    new IdExpr(aSymbol)
))(new Name("i"));
const neutralApplication = new CallExpr(new IdExpr(func), validInnerRedex).check(aForF.scopes);
normalizeAndCheck("arguments of neutral applications are fully normalized", neutralApplication, new Call(fBinding.variable, aForF.variable), aForF.scopes);

const functionWithRedex = ((x, y) => new PiExpr(
    x,
    new UniverseExpr(0),
    new CallExpr(
        new PiExpr(y, new UniverseExpr(0), new IdExpr(y)),
        new IdExpr(x)
    )
))(new Name("x"), new Name("y")).check(scopes);
const expectedIdentity = (x => new PiExpr(
    x,
    new UniverseExpr(0),
    new IdExpr(x)
))(new Name("x")).check(scopes);
normalizeAndCheck("function bodies are normalized under binders", functionWithRedex, expectedIdentity, scopes);

const nx = new Name("x"), ny = new Name("y"), nz = new Name("z");
const nestedFunction = new PiExpr(
    nx, new UniverseExpr(0),
    new PiExpr(
        ny, new UniverseExpr(0),
        new CallExpr(
            new PiExpr(nz, new UniverseExpr(0), new IdExpr(nz)),
            new IdExpr(nx)
        )
    )
).check(scopes);
const ex = new Name("outer"), ey = new Name("inner");
const expectedNestedFunction = new PiExpr(ex, new UniverseExpr(0), new PiExpr(ey, new UniverseExpr(0), new IdExpr(ex))).check(scopes);
const normalizedNested = normalizeAndCheck("nested function bodies are fully normalized", nestedFunction, expectedNestedFunction, scopes);

const tx = new Name("x"), ty = new Name("y");
const dependentType = new PiTypeExpr(
    tx, new UniverseExpr(0),
    new CallExpr(
        new PiExpr(ty, new UniverseExpr(0), new IdExpr(ty)),
        new IdExpr(tx)
    )
).check(scopes);
const normalizedDependentType = dependentType.normalize(scopes);
test("dependent codomain normalizes when instantiated", () => {
    if(!(normalizedDependentType instanceof PiType)) return false;
    const probe = new Variable(new Name("probe"), new Universe(0));
    const codomain = normalizedDependentType.outType.apply(probe);
    return codomain instanceof Variable
        && codomain.name.id == probe.name.id
        && isBetaNormal(normalizedDependentType, scopes);
});

const domainA = new Name("A"), domainX = new Name("x");
const reducibleDomain = new CallExpr(
    new PiExpr(domainA, new UniverseExpr(1), new IdExpr(domainA)),
    new UniverseExpr(0)
);
const functionWithReducibleDomain = new PiExpr(domainX, reducibleDomain, new IdExpr(domainX)).check(scopes);
const normalizedDomainFunction = functionWithReducibleDomain.normalize(scopes);
test("function input types are normalized", () =>
    normalizedDomainFunction instanceof Pi &&
    normalizedDomainFunction.inType instanceof Universe &&
    normalizedDomainFunction.inType.level == 0 &&
    isBetaNormal(normalizedDomainFunction, scopes)
);
test("normalizing an already normalized term changes nothing", () => {
    if(!normalizedNested) return false;
    const once = normalizedNested.normalize(scopes);
    const twice = once.normalize(scopes);
    return isBetaNormal(once, scopes) &&
        isBetaNormal(twice, scopes) &&
        once.isDefEq(twice, scopes) &&
        twice.isDefEq(once, scopes);
});

const bBinding = bindNew(aScopes, new Name("b"), new Universe(0));
test("normalizing nested functions preserves captured arguments", () => {
    if(!normalizedNested) return false;
    const closedOuter = normalizedNested.evaluate(bBinding.scopes.vc);
    if(!(closedOuter instanceof ClosedPi)) return false;
    const inner = closedOuter.closure().apply(aVariable);
    if(!(inner instanceof ClosedPi)) return false;
    const result = inner.closure().apply(bBinding.variable);
    return result instanceof Variable && result.name.id == aVariable.name.id;
});

// metavariable time!!!
const mc = scopes.mc;

const metaA = new Metavariable(new Name("a"), new Universe(0), scopes.tc, scopes.vc);
const metaB = new Metavariable(new Name("b"), new Universe(0), scopes.tc, scopes.vc);
const mx = new Name("x"), my = new Name("y"), mz = new Name("z");
const argument = new Name("argument");
const xVariable = new Variable(mx, new Universe(0)), yVariable = new Variable(my, new Universe(0));
// environment: x -> y, y -> ?a, z -> ?b
const capturedVC = scopes.vc.extend(mx.id, yVariable).extend(my.id, metaA).extend(mz.id, metaB);
const source = xVariable;
const closure = new Closure(argument, env => source.evaluate(env), capturedVC, source);
test("closure includes dependencies from captured values", closure.dependencies.has(metaA.name.id));
test("closure follows transitive captured dependencies", closure.dependencies.has(metaA.name.id));
test("closure ignores unrelated environment values", !closure.dependencies.has(metaB.name.id));
test("resolved captured variables are no longer free", closure.freeVariables.size == 0);

const neutralVC = scopes.vc.extend(mx.id, xVariable);
const neutralClosure = new Closure(argument, env => source.evaluate(env), neutralVC, source);
test("neutral captured variables remain free", neutralClosure.freeVariables.has(mx.id));

const closedFunction = new Pi(argument, new Universe(0), source).evaluate(capturedVC);
test("ClosedPi includes dependencies from captured values", closedFunction.dependencies.has(metaA.name.id));
test("ClosedPi excludes unrelated captured dependencies", !closedFunction.dependencies.has(metaB.name.id));

const goodTypeMeta = Metavariable.fresh(new Universe(1), scopes);
test("valid universe assignment succeeds", mc.assign(goodTypeMeta, new Universe(0)));
test("assigned metavariable can be retrieved", mc.get(goodTypeMeta.name.id) instanceof Universe);

const badTypeMeta = Metavariable.fresh(new Universe(0), scopes);
test("assignment with an incorrect type fails", !mc.assign(badTypeMeta, new Universe(0)));

const directCycle = Metavariable.fresh(new Universe(1), scopes);
test("direct self-dependency is rejected", !mc.assign(directCycle, directCycle));

const first = Metavariable.fresh(new Universe(1), scopes), second = Metavariable.fresh(new Universe(1), scopes);
test("first metavariable can depend on second", mc.assign(first, second));
test("indirect dependency cycle is rejected", !mc.assign(second, first));
test("already assigned metavariable cannot be overwritten", !mc.assign(first, new Universe(0)));

const metaBeforeX = Metavariable.fresh(new Universe(0), scopes);
const xVar = new Variable(new Name("x"), new Universe(0)), scopesWithX = xVar.addTo(scopes);
test("out-of-scope variable assignment is rejected", !mc.assign(metaBeforeX, xVar));
const metaAfterX = Metavariable.fresh(new Universe(0), scopesWithX);
test("in-scope variable assignment succeeds", mc.assign(metaAfterX, xVar));

const outerMeta = Metavariable.fresh(new Universe(1), scopes);
const innerMeta = Metavariable.fresh(new Universe(1), scopesWithX);
test("metavariable from a larger context is rejected", !mc.assign(outerMeta, innerMeta));

const m = Metavariable.fresh(new Universe(1), scopes);
const n = Metavariable.fresh(new Universe(1), scopes);
const p = Metavariable.fresh(new Universe(1), scopes);
const success = mc.transaction(() => {
    mc.assign(m, new Universe(0));
    mc.assign(n, m);
    const third = mc.assign(p, p); // this should fail
    return third;
});
test("transaction fails when a later assignment is invalid", !success);
test("first assignment was rolled back", mc.get(m.name.id) == undefined);
test("second assignment was rolled back", mc.get(n.name.id) == undefined);
test("failed assignment remains unsolved", mc.get(p.name.id) == undefined);
test("dependency edge from second assignment was rolled back", !mc.dependsOn(n.name.id, m.name.id));

const baseline = Metavariable.fresh(new Universe(1), scopes), temporary = Metavariable.fresh(new Universe(1), scopes);
test("baseline assignment succeeds", mc.assign(baseline, new Universe(0)));
const baselineValue = mc.get(baseline.name.id);
const result = mc.transaction(() => {
    mc.assign(temporary, baseline); // should work
    return mc.assign(temporary, temporary); // should fail (reassignment)
});
test("transaction with a pre-existing assignment fails", !result);
test("pre-existing solution survives rollback", mc.get(baseline.name.id) == baselineValue);
test("temporary assignment is rolled back", mc.get(temporary.name.id) == undefined);

const committedM = Metavariable.fresh(new Universe(1), scopes);
const committedN = Metavariable.fresh(new Universe(1), scopes);
const committed = mc.transaction(() => {
    if(!mc.assign(committedM, new Universe(0))) return false;
    return mc.assign(committedN, committedM);
});
test("successful transaction commits", committed);
test("first committed solution is retained", mc.get(committedM.name.id) instanceof Universe);
test("second committed solution is retained", mc.get(committedN.name.id) == committedM);
test("committed dependency edge is retained", mc.dependsOn(committedN.name.id, committedM.name.id));

const exceptional = Metavariable.fresh(new Universe(1), scopes);
let caughtError = false;
try {
    mc.transaction(() => {
        mc.assign(exceptional, new Universe(0));
        throw new Error("simulated failure");
    });
} catch(error) {
    caughtError = error instanceof Error && error.message == "simulated failure";
}
test("transaction propagates exceptions", caughtError);
test("transaction rolls back after an exception", mc.get(exceptional.name.id) == undefined);

const manualA = Metavariable.fresh(new Universe(1), scopes), manualB = Metavariable.fresh(new Universe(1), scopes);
const snapshot = mc.snapshot();
mc.assign(manualA, new Universe(0));
mc.assign(manualB, manualA);
mc.restore(snapshot);
test(
    "manual restore removes assignments made after snapshot",
    mc.get(manualA.name.id) == undefined && mc.get(manualB.name.id) == undefined
);
test("manual restore removes dependency edges", !mc.dependsOn(manualB.name.id, manualA.name.id));

// unification time!!
const scopesForUnification: Scopes = {...scopes, mc: new MetaContext()};

const testMeta = Metavariable.fresh(new Universe(1), scopesForUnification);
test("unification solves a metavariable", () => testMeta.tryUnify(new Universe(0), scopesForUnification));
test("solved metavariable resolves to its solution", () => {
    const result = testMeta.whnf(scopesForUnification);
    return result instanceof Universe && result.level == 0;
});

const reflexive = Metavariable.fresh(new Universe(1), scopesForUnification);
test("an unsolved metavariable unifies with itself", () => reflexive.tryUnify(reflexive, scopesForUnification));
test("reflexive unification leaves no assignment", () => scopesForUnification.mc.get(reflexive.name.id) == undefined);

const badType = Metavariable.fresh(new Universe(0), scopesForUnification);
test("unification rejects an incorrectly typed solution", () => !badType.tryUnify(new Universe(0), scopesForUnification));
test("failed type unification leaves no assignment", () => scopesForUnification.mc.get(badType.name.id) == undefined);

const cyclic = Metavariable.fresh(new Universe(1), scopesForUnification);
test("unification rejects a direct occurs-check cycle", () => !cyclic.tryUnify(
    new Call(new Universe(0), cyclic),
    scopesForUnification
));
test("direct occurs-check failure leaves no assignment", () => scopesForUnification.mc.get(cyclic.name.id) == undefined);

const fType2 = new PiTypeExpr(new Name("z"), new UniverseExpr(0), new UniverseExpr(0)).check(scopesForUnification);
const fBinding2 = bindNew(scopesForUnification, new Name("f"), fType2);
const aBinding2 = bindNew(fBinding2.scopes, new Name("a"), new Universe(0));
const m2 = Metavariable.fresh(new Universe(0), aBinding2.scopes);
const leftApplication = new Call(fBinding2.variable, m2);
const rightApplication = new Call(fBinding2.variable, aBinding2.variable);

test("unification solves metavariables inside applications", () => leftApplication.tryUnify(
    rightApplication,
    aBinding2.scopes
));
test("application metavariable resolves to its argument", () => m2.whnf(aBinding2.scopes).isDefEq(
    aBinding2.variable, aBinding2.scopes
));

const i = identity.check(scopes), identityType = i.type(scopes);
const f2 = Metavariable.fresh(identityType, scopes);
test("function metavariable can be assigned", scopes.mc.assign(f2, i));
const binding = bindNew(scopes, new Name("a"), new Universe(0));
const application = new Call(f2, binding.variable);
test(
    "application reduces through a solved function metavariable",
    application.whnf(binding.scopes).isDefEq(binding.variable, binding.scopes)
);

// tests to infer types and decide whether they are fully constrained or underconstrained.
interface InferenceResult { term: Term; type: Term;}
function inferExpression(expression: Expression, scopes: Scopes): InferenceResult {
    const snapshot = scopes.mc.snapshot();
    try {
        const term = expression.check(scopes), type = term.type(scopes).whnf(scopes);
        const unresolved = scopes.mc.findUnsolvedMetavariables([term, type]);
        if(unresolved.length) {
            const details = unresolved.map(meta => `${meta.toString()} : ${meta.expectedType.toString()}`).join(", ");
            throw new Error(`some metavariables weren't solved in ${expression.toString()}: ${details}`);
        }
        return {term, type};
    } catch (error) {
        scopes.mc.restore(snapshot);
        throw error;
    }
}

// type inference tests
const inferenceScopes: Scopes = {...scopes, mc: new MetaContext()};

// create a simple type and a value of that type
const natName = new Name("Nat");
const zeroName = new Name("zero");
const natBinding = bindNew(inferenceScopes, natName, new Universe(0));
const zeroBinding = bindNew(natBinding.scopes, zeroName, natBinding.variable);
const inferredIdentity = (x => new PiExpr(x, new IdExpr(x)))(new Name("x"));
const identityAppliedToZero = new CallExpr(inferredIdentity, new IdExpr(zeroName));
const inferredApplication = inferExpression(identityAppliedToZero, zeroBinding.scopes);
test(
    "application infers an unannotated function parameter",
    inferredApplication.type.isDefEq(natBinding.variable, zeroBinding.scopes)
);

expectThrows("standalone unannotated identity is underconstrained", () => {
    const y = new Name("y");
    inferExpression(new PiExpr(y, new IdExpr(y)), zeroBinding.scopes);
});

const expectedNatToNat = new PiTypeExpr(new Name("n"), new IdExpr(natName), new IdExpr(natName)).check(zeroBinding.scopes);
const checkedIdentity = (y => new PiExpr(y, new IdExpr(y)))(new Name("y")).verify(zeroBinding.scopes, expectedNatToNat);
test(
    "unannotated identity checks against Nat -> Nat",
    checkedIdentity.type(zeroBinding.scopes).isDefEq(expectedNatToNat, zeroBinding.scopes)
);

expectThrows("lambda body must match its expected codomain", () => {
    new PiExpr(new Name("bad"), new IdExpr(natName)).verify(zeroBinding.scopes, expectedNatToNat);
});

// testing `Call` refining metavariables
const provisionalScopes: Scopes = {...scopes, mc: new MetaContext()};
const blah = bindNew(provisionalScopes, new Name("blah"), new Universe(0));
const unknownFunctionType = Metavariable.fresh(new Universe(1), blah.scopes);
const unknownFunction = bindNew(blah.scopes, new Name("f"), unknownFunctionType);
const apple = new CallExpr(
    new IdExpr(unknownFunction.variable.name),
    new IdExpr(blah.variable.name)
).check(unknownFunction.scopes);
test(
    "applying a function with an unknown type constrains its type",
    unknownFunctionType.whnf(blah.scopes) instanceof PiType
);
const inferredFunctionType = unknownFunctionType.whnf(blah.scopes);
test(
    "provisional function domain is inferred from its argument",
    inferredFunctionType instanceof PiType &&
    inferredFunctionType.inType.whnf(blah.scopes).isDefEq(blah.variable.type(blah.scopes), blah.scopes)
);
test(
    "provisional codomain retains its dependence on the argument",
    apple.type(blah.scopes) instanceof Call
);

const rollbackScopes: Scopes = {...scopes, mc: new MetaContext()};
const unknownType = Metavariable.fresh(new Universe(1), rollbackScopes);
const toRollBack = bindNew(rollbackScopes, new Name("f"), unknownType);
const invalidArgument = new CallExpr(new IdExpr(toRollBack.variable.name), new UniverseExpr(2));
expectThrows(
    "invalid application rolls back provisional function type",
    () => invalidArgument.check(toRollBack.scopes)
);
test(
    "failed application leaves function type unsolved",
    unknownType.whnf(toRollBack.scopes) == unknownType
);

// inductive types, oh my...
// first I'll try writing a really simple inductive type, then work my way up from there
const falseCons: ConstructorDefinition = {name: new Name("false"), fields: []};
const trueCons: ConstructorDefinition = {name: new Name("true"), fields: []};
const boolDefinition = new InductiveDefinition(
    new Name("Bool"), 0,
    [], // `Bool` doesn't take any (type) parameters
    [], // nor does it have any index data
    [falseCons, trueCons]
);
// add it to the scope
const boolInfo = boolDefinition.install(scopes);
// try constructing some objects
const _false = new IdExpr(falseCons.name).check(boolInfo.scopes);
const alsoFalse = new IdExpr(falseCons.name).check(boolInfo.scopes);
const _true = new IdExpr(trueCons.name).check(boolInfo.scopes);
test("constructing a basic inductive type works", _false.type(boolInfo.scopes) instanceof InductiveTypeValue);
testDefEq("identical objects are definitionally equal", _false, alsoFalse, boolInfo.scopes, true);
testDefEq("different objects are not definitionally equal", _false, _true, boolInfo.scopes, false);

// next up: numbers
const zeroCons: ConstructorDefinition = {name: new Name("zero"), fields: []};
const succCons: ConstructorDefinition = {name: new Name("succ"), fields: [{
    binder: new Name("predecessor"),
    type: _ => new InductiveTypeValue(natDefinition, [], [])
}]};
const natDefinition = new InductiveDefinition(
    new Name("Nat"), 0,
    [], // `Nat` doesn't take any type parameters
    [], // nor does it have any index data
    [zeroCons, succCons]
);
const natInfo = natDefinition.install(boolInfo.scopes), natType = new InductiveTypeValue(natDefinition, [], []);
// construct the 0 value directly
const zero = new Inductive(
    natDefinition,
    zeroCons,
    [], // no type parameters
    [], // no fields
    [] // no resulting index data
);
// helper to construct a successor directly. doing `new ConstructorValue` is technically a bit unsafe but it works
function successor(predecessor: Term) {
    return new Inductive(natDefinition, succCons, [], [predecessor], []);
}
const zeroExpr = new IdExpr(zeroCons.name);
const oneExpr = new CallExpr(new IdExpr(succCons.name), zeroExpr);
const checkedOne = oneExpr.check(natInfo.scopes);
test(
    "generated successor constructor produces a ConstructorValue",
    checkedOne.whnf(natInfo.scopes) instanceof Inductive
);
test(
    "generated successor constructor rejects Bool",
    () => {
        try {
            new CallExpr(new IdExpr(succCons.name), new IdExpr(trueCons.name)).check(natInfo.scopes);
            return false;
        } catch {
            return true;
        }
    }
);
test("constructing 1 works", successor(zero).type(natInfo.scopes) instanceof InductiveTypeValue);
testDefEq("1 = 1 definitionally", successor(zero), successor(zero), natInfo.scopes, true);
testDefEq("1 =/= 0 definitionally", successor(zero), zero, natInfo.scopes, false);

/** testing helper: read a bound variable/value from the value context */
function scopedValue(scopes: Scopes, name: Name) {
    const value = scopes.vc.get(name.id);
    if(value == undefined) throw new Error(`Expected ${name.name} to be in scope`);
    return value;
}

const optionParameterName = new Name("A");
const noneCons: ConstructorDefinition = {name: new Name("none"), fields: []};
const someCons: ConstructorDefinition = {name: new Name("some"), fields: [{
    binder: new Name("value"),
    type: s => scopedValue(s, optionParameterName)
}]};
const optionDefinition = new InductiveDefinition(
    new Name("Option"),
    0,
    [{binder: optionParameterName, type: _ => new Universe(0)}], // woah, a parameter
    [],
    [noneCons, someCons]
);
const optionInfo = optionDefinition.install(natInfo.scopes);
const optionScopes = optionInfo.scopes;
// `Option.none(Nat)`
const noneNatTerm = new CallExpr(new IdExpr(noneCons.name), new IdExpr(natDefinition.name)).check(optionScopes);
// `Option.some(Nat)`
const someNatTerm = new CallExpr(
    new CallExpr(new IdExpr(someCons.name), new IdExpr(natDefinition.name)),
    new IdExpr(zeroCons.name)
).check(optionScopes);
test("non-indexed inductive type family can be constructed", () => {
    const family = new CallExpr(new IdExpr(optionDefinition.name), new IdExpr(natDefinition.name)).check(optionScopes).whnf(optionScopes);
    return family instanceof InductiveTypeValue &&
        family.definition == optionDefinition &&
        family.parameters[0]!.isDefEq(natInfo.familyTerm, optionScopes) &&
        family.indices.length == 0;
});
test("none<Nat> has the right type", () =>
    noneNatTerm.whnf(optionScopes) instanceof Inductive &&
    noneNatTerm.type(optionScopes).isDefEq(
        new InductiveTypeValue(optionDefinition, [natType], []),
        optionScopes
    )
);
test("some<Nat> 0 has the right type", () =>
    someNatTerm.whnf(optionScopes) instanceof Inductive &&
    someNatTerm.type(optionScopes).isDefEq(new InductiveTypeValue(optionDefinition, [natType], []), optionScopes)
);
testDefEq("constructor values distinguish different fields", someNatTerm, new CallExpr(
    new CallExpr(new IdExpr(someCons.name), new IdExpr(natDefinition.name)),
    new CallExpr(new IdExpr(succCons.name), new IdExpr(zeroCons.name))
).check(optionScopes), optionScopes, false);

// final boss: index parameters
const vecParameterName = new Name("A");
const vecIndexName = new Name("length");
const vecConsLengthName = new Name("n");
const nilCons: ConstructorDefinition = {
    name: new Name("nil"),
    fields: [],
    resultIndices: _ => [zero]
};
const headCons: ConstructorDefinition = {
    name: new Name("cons"),
    fields: [
        {binder: vecConsLengthName, type: _ => natType},
        {binder: new Name("head"), type: innerScopes => scopedValue(innerScopes, vecParameterName)},
        {binder: new Name("tail"), type: innerScopes => new InductiveTypeValue(
            vecDefinition,
            [scopedValue(innerScopes, vecParameterName)],
            [scopedValue(innerScopes, vecConsLengthName)]
        )}
    ],
    resultIndices: innerScopes => [successor(scopedValue(innerScopes, vecConsLengthName))]
};
const vecDefinition = new InductiveDefinition(
    new Name("Vec"),
    0,
    [{binder: vecParameterName, type: _ => new Universe(0)}],
    [{binder: vecIndexName, type: _ => natType}],
    [nilCons, headCons]
);
const installedVec = vecDefinition.install(natInfo.scopes);
const vecScopes = installedVec.scopes;
const vecName = vecDefinition.name;
const vecNilExpr = new CallExpr(new IdExpr(nilCons.name), new IdExpr(natDefinition.name));
const vecNilTerm = vecNilExpr.check(vecScopes);
const vecConsExpr = new CallExpr(
    new CallExpr(
        new CallExpr(
            new CallExpr(new IdExpr(headCons.name), new IdExpr(natDefinition.name)),
            new IdExpr(zeroCons.name)
        ),
        new IdExpr(zeroCons.name)
    ),
    vecNilExpr
);
const vecConsTerm = vecConsExpr.check(vecScopes);
const expectedVecLengthOne = new InductiveTypeValue(
    vecDefinition,
    [natType],
    [successor(zero)]
);
test("indexed inductive family installs its parameterized indexed type", () => {
    const family = new CallExpr(
        new CallExpr(new IdExpr(vecName), new IdExpr(natDefinition.name)),
        new IdExpr(zeroCons.name)
    ).check(vecScopes).whnf(vecScopes);
    return family instanceof InductiveTypeValue &&
        family.definition == vecDefinition &&
        family.parameters[0]!.isDefEq(natType, vecScopes) &&
        family.indices[0]!.isDefEq(zero, vecScopes);
});
test("Vec.nil produces a ConstructorValue", vecNilTerm.whnf(vecScopes) instanceof Inductive);
test("Vec.cons computes its indexed result type", vecConsTerm.type(vecScopes).isDefEq(expectedVecLengthOne, vecScopes));
test("Vec.cons retains its supplied fields", () => {
    const value = vecConsTerm.whnf(vecScopes);
    return value instanceof Inductive &&
        value.definition == vecDefinition &&
        value.constructorDefinition.name == headCons.name &&
        value.parameters.length == 1 &&
        value.fields.length == 3 &&
        value.fields[1]!.isDefEq(zero, vecScopes) &&
        value.fields[2]!.whnf(vecScopes) instanceof Inductive;
});
test("constructor values normalize recursively", () => {
    const normalized = vecConsTerm.normalize(vecScopes);
    return normalized instanceof Inductive && normalized.type(vecScopes).isDefEq(expectedVecLengthOne, vecScopes);
});
testDefEq("constructor values preserve constructor identity", vecNilTerm, vecNilExpr.check(vecScopes), vecScopes, true);
testDefEq("different constructors are distinct", vecNilTerm, vecConsTerm, vecScopes, false);
expectThrows("constructor checks dependent field types", () => new CallExpr(
    new CallExpr(
        new CallExpr(
            new CallExpr(new IdExpr(headCons.name), new IdExpr(natDefinition.name)),
            new IdExpr(zeroCons.name)
        ),
        new IdExpr(trueCons.name)
    ),
    vecNilExpr
).check(vecScopes));
expectThrows("constructor rejects invalid result index declarations", () => {
    const badIndexed = new InductiveDefinition(
        new Name("BadIndex"),
        0,
        [],
        [{binder: new Name("i"), type: _ => natType}],
        [{name: new Name("badIndexCtor"), fields: [], resultIndices: _ => [new Universe(0)]}]
    );
    badIndexed.install(vecScopes); // this shouldn't work
});

// oh no, binary trees
const treeLeafCons: ConstructorDefinition = {name: new Name("leaf"), fields: []};
const treeNodeCons: ConstructorDefinition = {
    name: new Name("node"),
    fields: [
        {binder: new Name("leftTree"), type: _ => new InductiveTypeValue(treeDefinition, [], [])},
        {binder: new Name("rightTree"), type: _ => new InductiveTypeValue(treeDefinition, [], [])}
    ]
};
const treeDefinition = new InductiveDefinition(new Name("Tree"), 0, [], [], [treeLeafCons, treeNodeCons]);
const treeInfo = treeDefinition.install(vecScopes);
const treeNode = new CallExpr(
    new CallExpr(new IdExpr(treeNodeCons.name), new IdExpr(treeLeafCons.name)),
    new CallExpr(
        new CallExpr(new IdExpr(treeNodeCons.name), new IdExpr(treeLeafCons.name)),
        new IdExpr(treeLeafCons.name)
    )
).check(treeInfo.scopes);
test("binary tree analyzer identifies both direct recursive fields", () =>
    treeDefinition.analyzeRecursiveFields(treeNodeCons, [], treeInfo.scopes).map(field => field.index).join(",") == "0,1"
);

// induction!
const natExprIHName = new Name("predecessorIH");
const natRecExpression = new InductiveRecExpr(
    natDefinition,
    new PiExpr(
        new Name("natExprValue"),
        new IdExpr(natDefinition.name),
        new IdExpr(natDefinition.name)
    ),
    new Map<symbol, Expression>([
        [zeroCons.name.id, new IdExpr(zeroCons.name)],
        [succCons.name.id, new PiExpr(
            new Name("predecessor"),
            new PiExpr(
                natExprIHName,
                new CallExpr(new IdExpr(succCons.name), new IdExpr(natExprIHName))
            )
        )]
    ]),
    new CallExpr(new IdExpr(succCons.name), new IdExpr(zeroCons.name))
);
const checkedNatRecExpression = natRecExpression.check(natInfo.scopes);
test("InductiveRecExpr checks Nat branches and infers their binder types", () =>
    checkedNatRecExpression instanceof InductiveRec &&
    checkedNatRecExpression.type(natInfo.scopes).isDefEq(natType, natInfo.scopes)
);
test("InductiveRecExpr reduces the checked Nat eliminator", () =>
    checkedNatRecExpression.whnf(natInfo.scopes).isDefEq(successor(zero), natInfo.scopes)
);

const checkedBoolRecExpression = new InductiveRecExpr(
    boolDefinition,
    new PiExpr(new Name("boolExprValue"), new IdExpr(boolDefinition.name), new IdExpr(natDefinition.name)),
    new Map<symbol, Expression>([
        [falseCons.name.id, new IdExpr(zeroCons.name)],
        [trueCons.name.id, new CallExpr(new IdExpr(succCons.name), new IdExpr(zeroCons.name))]
    ]),
    new IdExpr(trueCons.name)
).check(natInfo.scopes);
test("InductiveRecExpr handles non-recursive Bool constructors", () =>
    checkedBoolRecExpression.whnf(natInfo.scopes).isDefEq(successor(zero), natInfo.scopes)
);

const optionTypeExpression = new CallExpr(
    new IdExpr(optionDefinition.name), new IdExpr(natDefinition.name)
);
const checkedOptionRecExpression = new InductiveRecExpr(
    optionDefinition,
    new PiExpr(new Name("optionExprValue"), optionTypeExpression, new IdExpr(natDefinition.name)),
    new Map<symbol, Expression>([
        [noneCons.name.id, new IdExpr(zeroCons.name)],
        [someCons.name.id, new PiExpr(new Name("someValue"), new IdExpr(zeroCons.name))]
    ]),
    new CallExpr(
        new CallExpr(new IdExpr(someCons.name), new IdExpr(natDefinition.name)),
        new IdExpr(zeroCons.name)
    )
).check(optionScopes);
test("InductiveRecExpr infers parameters from a parameterized target", () =>
    checkedOptionRecExpression instanceof InductiveRec &&
    checkedOptionRecExpression.parameters.length == 1 &&
    checkedOptionRecExpression.parameters[0]!.isDefEq(natType, optionScopes)
);
test("InductiveRecExpr checks the Option branch telescope", () =>
    checkedOptionRecExpression.type(optionScopes).isDefEq(natType, optionScopes)
);

const leftIH = new Name("leftIH"), rightIH = new Name("rightIH");
const checkedTreeRecExpression = new InductiveRecExpr(
    treeDefinition,
    new PiExpr(new Name("treeExprValue"), new IdExpr(treeDefinition.name), new IdExpr(natDefinition.name)),
    new Map<symbol, Expression>([
        [treeLeafCons.name.id, new IdExpr(zeroCons.name)],
        [treeNodeCons.name.id, new PiExpr(new Name("left"), new PiExpr(
                new Name("right"), new PiExpr(
                    leftIH, new PiExpr(
                        rightIH,
                        new CallExpr(new IdExpr(succCons.name), new IdExpr(rightIH))
                    )
                )
            )
        )]
    ]),
    new CallExpr(
        new CallExpr(new IdExpr(treeNodeCons.name), new IdExpr(treeLeafCons.name)),
        new IdExpr(treeLeafCons.name)
    )
).check(treeInfo.scopes);
test("InductiveRecExpr derives branch types with multiple induction hypotheses", () =>
    checkedTreeRecExpression.type(treeInfo.scopes).isDefEq(natType, treeInfo.scopes)
);
test("InductiveRecExpr supplies both binary-tree induction hypotheses", () =>
    checkedTreeRecExpression.whnf(treeInfo.scopes).isDefEq(successor(zero), treeInfo.scopes)
);

const vecExprMotiveIndexName = new Name("vecExprLength");
const vecTypeAtExprLength = new CallExpr(
    new CallExpr(new IdExpr(vecDefinition.name), new IdExpr(natDefinition.name)),
    new IdExpr(vecExprMotiveIndexName)
);
const checkedVecRecExpression = new InductiveRecExpr(
    vecDefinition,
    new PiExpr(
        vecExprMotiveIndexName,
        new IdExpr(natDefinition.name),
        new PiExpr(new Name("vecExprValue"), vecTypeAtExprLength, new IdExpr(natDefinition.name))
    ),
    new Map<symbol, Expression>([
        [nilCons.name.id, new IdExpr(zeroCons.name)],
        [headCons.name.id, new PiExpr(
            new Name("length"), new PiExpr(
                new Name("head"), new PiExpr(
                    new Name("tail"), new PiExpr(new Name("tailIH"), new IdExpr(zeroCons.name))
                )
            )
        )]
    ]),
    vecConsExpr
).check(vecScopes);
test("InductiveRecExpr derives indexed Vec branch types from declarations", () =>
    checkedVecRecExpression.type(vecScopes).isDefEq(natType, vecScopes)
);
test("InductiveRecExpr reduces indexed Vec using its recursive tail", () =>
    checkedVecRecExpression.whnf(vecScopes).isDefEq(zero, vecScopes)
);

expectThrows("InductiveRecExpr rejects a missing branch", () => new InductiveRecExpr(
    natDefinition,
    new PiExpr(new Name("n"), new IdExpr(natDefinition.name), new IdExpr(natDefinition.name)),
    new Map<symbol, Expression>([[zeroCons.name.id, new IdExpr(zeroCons.name)]]),
    new IdExpr(zeroCons.name)
).check(natInfo.scopes));
expectThrows("InductiveRecExpr rejects a branch with the wrong type", () => new InductiveRecExpr(
    natDefinition,
    new PiExpr(new Name("n"), new IdExpr(natDefinition.name), new IdExpr(natDefinition.name)),
    new Map<symbol, Expression>([
        [zeroCons.name.id, new IdExpr(trueCons.name)],
        [succCons.name.id, new PiExpr(new Name("n"), new PiExpr(new Name("ih"), new IdExpr(zeroCons.name)))]
    ]),
    new IdExpr(zeroCons.name)
).check(natInfo.scopes));
expectThrows("InductiveRecExpr rejects an incorrect variable", () => new InductiveRecExpr(
    natDefinition,
    new PiExpr(new Name("n"), new IdExpr(natDefinition.name), new IdExpr(natDefinition.name)),
    new Map<symbol, Expression>([
        [zeroCons.name.id, new IdExpr(zeroCons.name)],
        [succCons.name.id, new PiExpr(new Name("n"), new PiExpr(new Name("ih"), new IdExpr(zeroCons.name)))]
    ]),
    new IdExpr(trueCons.name)
).check(natInfo.scopes));

// test implicit parameters
const implicitOptionParameter = new Name("ImplicitA");
const implicitNoneCons: ConstructorDefinition = {name: new Name("implicitNone"), fields: []};
const implicitSomeCons: ConstructorDefinition = {
    name: new Name("implicitSome"),
    fields: [{
        binder: new Name("implicitValue"),
        type: innerScopes => scopedValue(innerScopes, implicitOptionParameter)
    }]
};
const implicitOptionDefinition = new InductiveDefinition(
    new Name("ImplicitOption"), 0,
    [{binder: implicitOptionParameter, type: _ => new Universe(0), implicit: true}],
    [],
    [implicitNoneCons, implicitSomeCons]
);
const implicitOptionInfo = implicitOptionDefinition.install(optionScopes);
const implicitOptionScopes = implicitOptionInfo.scopes;
const implicitOptionNatType = new InductiveTypeValue(implicitOptionDefinition, [natType], []);
const inferredImplicitNone = new IdExpr(implicitNoneCons.name).verify(implicitOptionScopes, implicitOptionNatType);
const inferredImplicitSome = new CallExpr(
    new IdExpr(implicitSomeCons.name),
    new IdExpr(zeroCons.name)
).check(implicitOptionScopes);
test("identifier elaboration inserts a leading implicit parameter", () =>
    inferredImplicitNone instanceof Call &&
    inferredImplicitNone.whnf(implicitOptionScopes) instanceof Inductive
);
test("expected type solves an implicit parameter on a nullary constructor", () =>
    inferredImplicitNone.type(implicitOptionScopes).isDefEq(implicitOptionNatType, implicitOptionScopes)
);
test("solved implicit parameters appear in normalized constructor types", () =>
    inferredImplicitNone.type(implicitOptionScopes).normalize(implicitOptionScopes).isDefEq(implicitOptionNatType, implicitOptionScopes)
);
test("an explicit constructor field infers its implicit parameter", () =>
    inferredImplicitSome.whnf(implicitOptionScopes) instanceof Inductive &&
    inferredImplicitSome.type(implicitOptionScopes).isDefEq(implicitOptionNatType, implicitOptionScopes)
);
test("family applications keep their parameters explicit", () => {
    const family = new CallExpr(
        new IdExpr(implicitOptionDefinition.name),
        new IdExpr(natDefinition.name)
    ).check(implicitOptionScopes);
    return family.whnf(implicitOptionScopes).isDefEq(implicitOptionNatType, implicitOptionScopes);
});
expectThrows("implicit constructor parameter is inferred, not consumed as an explicit argument", () =>
    new CallExpr(new IdExpr(implicitNoneCons.name), new IdExpr(natDefinition.name)).check(implicitOptionScopes)
);

// an explicit application can expose another implicit binder.
//               vvvvvvvvvv this part is implicit
// (x : Nat) -> {A : Type 0} -> (value : A) -> Nat
const mixedExplicitName = new Name("mixedExplicit");
const mixedImplicitName = new Name("mixedImplicit");
const mixedValueName = new Name("mixedValue");
const mixedFunctionName = new Name("mixedFunction");
const mixedFunction = new Pi(mixedExplicitName, natType, new Pi(mixedImplicitName, new Universe(0), new Pi(
    mixedValueName, new Variable(mixedImplicitName, new Universe(0)), zero
), true));
const mixedFunctionType = mixedFunction.type(implicitOptionScopes);
const mixedFunctionScopes: Scopes = {
    ...implicitOptionScopes,
    tc: implicitOptionScopes.tc.extend(mixedFunctionName.id, mixedFunctionType),
    vc: implicitOptionScopes.vc.extend(mixedFunctionName.id, mixedFunction)
};
const mixedApplication = new CallExpr(
    new CallExpr(new IdExpr(mixedFunctionName), new IdExpr(zeroCons.name)),
    new IdExpr(zeroCons.name)
).check(mixedFunctionScopes);
test("Pi implicitness survives conversion to PiType", () =>
    mixedFunctionType instanceof PiType && !mixedFunctionType.implicit &&
    mixedFunctionType.outType.apply(zero, mixedFunctionType.outType.scopes) instanceof PiType &&
    (mixedFunctionType.outType.apply(zero, mixedFunctionType.outType.scopes) as PiType).implicit
);
test("application elaboration inserts implicits exposed after explicit arguments", () =>
    mixedApplication instanceof Call &&
    mixedApplication.func instanceof Call &&
    mixedApplication.func.func instanceof Call &&
    mixedApplication.type(mixedFunctionScopes).isDefEq(natType, mixedFunctionScopes)
);
test("implicit function metadata survives evaluation and normalization", () => {
    const e = mixedFunction.evaluateIn(implicitOptionScopes);
    const et = e.type(implicitOptionScopes);
    const n = e.normalize(implicitOptionScopes);
    const nt = n.type(implicitOptionScopes);
    return et instanceof PiType && !et.implicit &&
        et.outType.apply(zero, et.outType.scopes) instanceof PiType &&
        (et.outType.apply(zero, et.outType.scopes) as PiType).implicit &&
        nt instanceof PiType && !nt.implicit &&
        nt.outType.apply(zero, nt.outType.scopes) instanceof PiType &&
        (nt.outType.apply(zero, nt.outType.scopes) as PiType).implicit;
});

// "positivity checking"
// weird name, but
// positivity validation: only direct, uniform recursive fields are accepted for now.
function constantPiTypeForPositivity(
    binder: Name,
    domain: Term,
    codomain: Term,
    capturedScopes: Scopes
): PiType {
    return new PiType(
        binder,
        domain,
        new TypeClosure(binder, domain, _ => codomain, capturedScopes, codomain)
    );
}

test("positivity checker accepts direct recursive Nat, Vec, and Tree fields", () => {
    try {
        natDefinition.validatePositivity(natInfo.scopes);
        vecDefinition.validatePositivity(vecScopes);
        treeDefinition.validatePositivity(treeInfo.scopes);
        return true;
    } catch {
        return false;
    }
});

let negativeDefinition!: InductiveDefinition;
negativeDefinition = new InductiveDefinition(
    new Name("Negative"),
    0,
    [],
    [],
    [{
        name: new Name("negative"),
        fields: [{
            binder: new Name("handler"),
            type: fieldScopes => constantPiTypeForPositivity(
                new Name("negativeInput"),
                new InductiveTypeValue(negativeDefinition, [], []),
                natType,
                fieldScopes
            )
        }]
    }]
);
test("positivity checker rejects recursive occurrences in function domains", () => {
    try {
        negativeDefinition.install(treeInfo.scopes);
        return false;
    } catch(error) {
        return error instanceof Error && error.message.includes("negative position");
    }
});

let nestedPositiveDefinition!: InductiveDefinition;
nestedPositiveDefinition = new InductiveDefinition(
    new Name("NestedPositive"),
    0,
    [],
    [],
    [{
        name: new Name("nestedPositive"),
        fields: [{
            binder: new Name("nested"),
            type: _ => new InductiveTypeValue(
                optionDefinition,
                [new InductiveTypeValue(nestedPositiveDefinition, [], [])],
                []
            )
        }]
    }]
);
test("positivity checker rejects nested positive recursion until nested IHs exist", () => {
    try {
        nestedPositiveDefinition.install(treeInfo.scopes);
        return false;
    } catch(error) {
        return error instanceof Error && error.message.includes("Nested recursive occurrence");
    }
});

let nonUniformDefinition!: InductiveDefinition;
const nonUniformParameter = new Name("UniformA");
nonUniformDefinition = new InductiveDefinition(
    new Name("NonUniform"),
    0,
    [{binder: nonUniformParameter, type: _ => new Universe(0)}],
    [],
    [{
        name: new Name("nonUniform"),
        fields: [{
            binder: new Name("recursive"),
            type: _ => new InductiveTypeValue(nonUniformDefinition, [natType], [])
        }]
    }]
);
test("positivity checker rejects non-uniform recursive parameters", () => {
    try {
        nonUniformDefinition.install(treeInfo.scopes);
        return false;
    } catch(error) {
        return error instanceof Error && error.message.includes("Non-uniform recursive parameters");
    }
});

const functionFieldDefinition = new InductiveDefinition(
    new Name("FunctionField"),
    0,
    [],
    [],
    [{
        name: new Name("functionField"),
        fields: [{
            binder: new Name("handler"),
            type: fieldScopes => constantPiTypeForPositivity(
                new Name("input"), natType, natType, fieldScopes
            )
        }]
    }]
);
test("positivity checker permits non-recursive function fields", () => {
    try {
        functionFieldDefinition.install(treeInfo.scopes);
        return true;
    } catch {
        return false;
    }
});
