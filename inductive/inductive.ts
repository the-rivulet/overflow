import { Call, Constant, installConstant, Metavariable, Name, Pi, PiType, Scopes, Term, TermMetadata, TypeClosure, Universe, ValueContext, Variable } from "../kernel/term.js";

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
export interface ConstructorDefinition {
    name: Name;
    fields: FieldDefinition[];
    resultIndices?: ConstructorIndexBuilder;
}
// a few helper functions for dealing with several terms at once
export function unionTermMetadata(terms: Term[]): TermMetadata {
    return {
        dependencies: new Set(terms.flatMap(term => [...term.dependencies])),
        freeVariables: new Set(terms.flatMap(term => [...term.freeVariables]))
    };
}
export function termsAreDefEq(left: Term[], right: Term[], scopes: Scopes) {
    // whnf them, btw...
    return left.length == right.length && left.every((term, i) => term.whnf(scopes).isDefEq(right[i]!.whnf(scopes), scopes));
}
export function unifyTermArrays(left: Term[], right: Term[], scopes: Scopes) {
    return left.length == right.length && left.every((term, i) => term.unify(right[i]!, scopes));
}
export function scopedValue(scopes: Scopes, name: Name) {
    const value = scopes.vc.get(name.id);
    if(value == undefined) throw new Error(`Expected ${name.name} to be in scope`);
    return value;
}

export interface PiTelescopeEntry {
    binder: Name;
    type: ScopedTermBuilder;
    implicit?: boolean;
}
/** constructs a stack of `Pi`s */
export function buildPiTelescope(
    entries: PiTelescopeEntry[],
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
            const argument = nextScopes.vc.get(entry.binder.id) ?? new Variable(entry.binder, domain);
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
export class InductiveClass extends Term {
    dependencies: ReadonlySet<symbol>;
    freeVariables: ReadonlySet<symbol>;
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
            ? `${this.definition.name.name} ${args.map(argument => argument.toString().includes(" ") ? `(${argument.toString()})` : argument.toString()).join(" ")}`
            : this.definition.name.name;
    }
    type() { return new Universe(this.definition.universeLevel); }
    override evaluate(vc: ValueContext) {
        const parameters = this.parameters.map(parameter => parameter.evaluate(vc));
        const indices = this.indices.map(index => index.evaluate(vc));
        return parameters.every((term, i) => term == this.parameters[i]) &&
            indices.every((term, i) => term == this.indices[i])
            ? this
            : new InductiveClass(this.definition, parameters, indices);
    }
    override evaluateIn(scopes: Scopes) {
        const parameters = this.parameters.map(parameter => parameter.evaluateIn(scopes));
        const indices = this.indices.map(index => index.evaluateIn(scopes));
        return parameters.every((term, i) => term == this.parameters[i]) &&
            indices.every((term, i) => term == this.indices[i])
            ? this
            : new InductiveClass(this.definition, parameters, indices);
    }
    isDefEq(other: Term, scopes: Scopes) {
        const left = this.whnf(scopes), right = other.whnf(scopes);
        if(left != this || right != other) return left.isDefEq(right, scopes);
        return right instanceof InductiveClass &&
            this.definition == right.definition &&
            termsAreDefEq(this.parameters, right.parameters, scopes) &&
            termsAreDefEq(this.indices, right.indices, scopes);
    }
    override unifyInner(right: Term, scopes: Scopes) {
        return right instanceof InductiveClass &&
            this.definition == right.definition &&
            unifyTermArrays(this.parameters, right.parameters, scopes) &&
            unifyTermArrays(this.indices, right.indices, scopes);
    }
    override normalize(scopes: Scopes) {
        const parameters = this.parameters.map(parameter => parameter.normalize(scopes));
        const indices = this.indices.map(index => index.normalize(scopes));
        return parameters.every((term, i) => term == this.parameters[i]) &&
            indices.every((term, i) => term == this.indices[i])
            ? this
            : new InductiveClass(this.definition, parameters, indices);
    }
}

/** a complete object! */
export class Inductive extends Term {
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
        return new InductiveClass(
            this.definition,
            this.parameters.map(parameter => parameter.evaluateIn(scopes)),
            this.resultIndices.map(index => index.evaluateIn(scopes))
        );
    }
    override evaluate(vc: ValueContext) {
        const parameters = this.parameters.map(parameter => parameter.evaluate(vc));
        const fields = this.fields.map(field => field.evaluate(vc));
        const resultIndices = this.resultIndices.map(index => index.evaluate(vc));
        return parameters.every((term, i) => term == this.parameters[i]) &&
            fields.every((term, i) => term == this.fields[i]) &&
            resultIndices.every((term, i) => term == this.resultIndices[i])
            ? this
            : new Inductive(this.definition, this.constructorDefinition, parameters, fields, resultIndices);
    }
    override evaluateIn(scopes: Scopes) {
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
    override unifyInner(right: Term, scopes: Scopes) {
        return right instanceof Inductive &&
            this.definition == right.definition &&
            this.constructorDefinition == right.constructorDefinition &&
            unifyTermArrays(this.parameters, right.parameters, scopes) &&
            unifyTermArrays(this.fields, right.fields, scopes) &&
            unifyTermArrays(this.resultIndices, right.resultIndices, scopes);
    }
    override normalize(scopes: Scopes) {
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

/** when an object has its type appear in its own constructor, this describes how it appears */
export interface NestedParameterOccurrence {
    /** the index of the parameter where this occurence was found */
    parameterIndex: number;
    /** the kind of recursive definition that it is */
    inner: OccurrencePlan;
}
export type OccurrencePlan =
    // "recursive": it directly refers to itself (Obj -> Obj)
    | { kind: "recursive"; familyType: InductiveClass }
    // "parameter": it refers to one of its parameters (T -> Obj<T>)
    | { kind: "parameter"; parameterIndex: number }
    // "lifting-self": kind of like a "recursive" inside a "nested"
    | { kind: "lifting-self"; familyType: InductiveClass }
    // "nested": it indirectly refers to itself (OtherThing<Obj> -> Obj)
    | {
        kind: "nested";
        familyType: InductiveClass;
        /** every parameter position containing an occurrence */
        parameters: NestedParameterOccurrence[];
        lifting: ParameterLiftingDerivation;
    };
/** represents inductive analysis of a constructor */
export interface ParameterLiftingFieldPlan {
    /** whether this is directly recursive or not */
    recursive: boolean;
    /** tracked parameters, and the kind of recursion that each one is */
    parameterOccurrences: {
        parameterIndex: number;
        plan: OccurrencePlan;
    }[];
}
export interface ParameterLiftingDerivation {
    definition: InductiveDefinition;
    /** list of tracked parameter positions */
    trackedParameterIndices: number[];
    /** for each tracked parameter position, stores its `Name` */
    predicateParameters: ReadonlyMap<number, Name>;
    /** the "plan" for each field */
    constructors: ReadonlyMap<symbol, ParameterLiftingFieldPlan[]>;
    liftedDefinition: InductiveDefinition;
    liftedConstructors: ReadonlyMap<symbol, ConstructorDefinition>;
}
export interface RecursiveOccurrenceInfo {
    index: number;
    field: FieldDefinition;
    plan: OccurrencePlan;
}
/** the object (represented by `InductiveDefinition`) that I'm looking for while analyzing constructor recursion */
type OccurrenceTarget =
    | {
        kind: "family";
        definition: InductiveDefinition;
        parameterValues: Term[];
    }
    | {
        kind: "parameter";
        definition: InductiveDefinition;
        parameterIndex: number;
        parameterValues: Term[];
        parameterValue: Term;
    };

/** apply an eliminator motive to the indices then the eliminated value */
export function applyInductiveMotive(motive: Term, indices: Term[], value: Term, scopes: Scopes) {
    const applyHead = (func: Term, argument: Term): Term => {
        const reduced = func.whnf(scopes);
        if(reduced instanceof Pi) return reduced.evaluateIn(scopes).applyIn(argument, scopes);
        return new Call(reduced, argument);
    };
    let result = motive;
    for(const index of indices) result = applyHead(result, index);
    return applyHead(result, value);
}

/** inductive definitions are the first structure I've made that isn't an "expression". so, they don't get
"evaluated" exactly... instead, they get "installed" into a scope. */
interface InstalledInductiveDefinition {
    definition: InductiveDefinition;
    scopes: Scopes;
    familyTerm: Term;
    familyType: Term;
    constructorTerms: ReadonlyMap<symbol, Term>;
    constructorTypes: ReadonlyMap<symbol, Term>;
}
export class InductiveDefinition {
    constructor(
        public name: Name,
        public universeLevel: number, // eventually this will be paramaterized maybe?
        public parameters: FieldDefinition[],
        public indices: FieldDefinition[],
        public constructors: ConstructorDefinition[]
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
    /** search one type to find occurences of another, used for induction checking.
    if it finds one, it creates an `OccurencePlan` specifying where it found the occurence */
    private deriveOccurrence(
        type: Term,
        scopes: Scopes,
        target: OccurrenceTarget,
        constructor: ConstructorDefinition,
        field: FieldDefinition,
        positivity: boolean, // if it is not "positive", then recursion in some places is unsound
        path: string, // literally just to help with error messages
        active = new Set<Term>()
    ): OccurrencePlan | undefined {
        const reduced = type.whnf(scopes);
        if(active.has(reduced)) return undefined;
        active.add(reduced);
        try {
            if(target.kind == "parameter" && reduced.isDefEq(target.parameterValue, scopes)) {
                if(!positivity) {
                    throw new Error(`Parameter ${target.definition.parameters[target.parameterIndex]!.binder.name} occurs negatively in ${target.definition.name.name}.${constructor.name.name} (field ${field.binder.name}, ${path})`);
                }
                return {kind: "parameter", parameterIndex: target.parameterIndex};
            }
            if(target.kind == "family" && target.parameterValues.some(parameter => reduced.isDefEq(parameter, scopes))) {
                return undefined;
            }
            if(reduced instanceof InductiveClass) {
                if(reduced.definition == target.definition) {
                    if(!positivity) {
                        throw new Error(`Positivity was violated in ${target.definition.name.name}.${constructor.name.name} (${path}, field ${field.binder.name}; recursive occurrence in a negative position)`);
                    }
                    else if(!termsAreDefEq(reduced.parameters, target.parameterValues, scopes)) {
                        throw new Error(`Non-uniform recursive parameters in ${target.definition.name.name}.${constructor.name.name} (field ${field.binder.name}; not supported yet)`);
                    }
                    else if(target.kind == "family") {
                        return {kind: "recursive", familyType: reduced};
                    }
                    else if(reduced.indices.length || target.definition.indices.length) {
                        throw new Error(`Indexed parameter lifting for ${target.definition.name.name} is not supported yet (field ${field.binder.name})`);
                    }
                    else return {kind: "lifting-self", familyType: reduced};
                }
                const nestedParameters: {index: number; inner: OccurrencePlan}[] = [];
                for(let i = 0; i < reduced.parameters.length; i++) {
                    const argument = reduced.parameters[i]!;
                    if(!(argument.type(scopes).whnf(scopes) instanceof Universe)) continue;
                    const inner = this.deriveOccurrence(
                        argument, scopes, target, constructor, field, positivity,
                        `${path} -> ${reduced.definition.name.name} parameter ${i + 1}`, active
                    );
                    if(inner) nestedParameters.push({index: i, inner});
                }
                for(let i = 0; i < reduced.indices.length; i++) {
                    const argument = reduced.indices[i]!;
                    const argumentSort = argument.type(scopes).whnf(scopes);
                    if(!(argumentSort instanceof Universe)) continue;
                    const inner = this.deriveOccurrence(
                        argument, scopes, target, constructor, field, positivity,
                        `${path} -> ${reduced.definition.name.name} index ${i + 1}`, active
                    );
                    if(inner) {
                        throw new Error(`A recursive occurrence in an index of ${reduced.definition.name.name} is not supported yet (${path}, field ${field.binder.name})`);
                    }
                }
                if(nestedParameters.length > 0) {
                    nestedParameters.sort((left, right) => left.index - right.index);
                    const parameters = nestedParameters.map(({index, inner}) => ({parameterIndex: index, inner}));
                    const lifting = reduced.definition.deriveParameterLifting(parameters.map(parameter => parameter.parameterIndex), scopes);
                    return {
                        kind: "nested",
                        familyType: reduced,
                        parameters,
                        lifting
                    };
                }
                return undefined;
            }
            if(reduced instanceof PiType) {
                const domainOccurrence = this.deriveOccurrence(
                    reduced.inType, scopes, target, constructor, field, !positivity,
                    `${path} -> function domain`, active
                );
                if(domainOccurrence) {
                    throw new Error(`Recursive occurrence in a function domain is negative in ${target.definition.name.name}.${constructor.name.name} (field ${field.binder.name})`);
                }
                const binder = new Name(`_positivity_${field.binder.name}`);
                const neutral = new Variable(binder, reduced.inType);
                const closureScopes: Scopes = {...reduced.outType.scopes, mc: scopes.mc};
                const codomain = reduced.outType.onVariable(neutral, closureScopes);
                const codomainScopes = neutral.addTo(closureScopes);
                const codomainOccurrence = this.deriveOccurrence(
                    codomain, codomainScopes, target, constructor, field, positivity,
                    `${path} -> function codomain`, active
                );
                if(codomainOccurrence) {
                    throw new Error(`Recursive occurrences in function codomains are not supported yet in ${target.definition.name.name}.${constructor.name.name} (field ${field.binder.name})`);
                }
                return undefined;
            }
            if(reduced instanceof Call) {
                const functionOccurrence = this.deriveOccurrence(
                    reduced.func, scopes, target, constructor, field, positivity,
                    `${path} -> type-level function`, active
                );
                const argumentSort = reduced.arg.type(scopes).whnf(scopes);
                const argumentOccurrence = argumentSort instanceof Universe
                    ? this.deriveOccurrence(
                        reduced.arg, scopes, target, constructor, field, positivity,
                        `${path} -> type-level argument`, active
                    )
                    : undefined;
                if(functionOccurrence || argumentOccurrence) {
                    throw new Error(`Cannot derive induction hypotheses through an opaque type application in ${target.definition.name.name}.${constructor.name.name} (field ${field.binder.name})`);
                }
                return undefined;
            }
            if(reduced instanceof Metavariable) {
                throw new Error(`Cannot verify positivity of ${target.definition.name.name}.${constructor.name.name} (field ${field.binder.name}; contains an unresolved type metavariable ${reduced.toString()})`);
            }
            return undefined;
        } finally {
            active.delete(reduced);
        }
    }
    /** for memoization */
    private parameterLiftingCache = new Map<string, ParameterLiftingDerivation>();
    /** creates a "lifting family" (a new class that stores how to do induction on this class) */
    deriveParameterLifting(parameterIndices: number[], scopes: Scopes): ParameterLiftingDerivation {
        const trackedParameters = [...new Set(parameterIndices)].sort((left, right) => left - right);
        if(trackedParameters.length == 0) {
            throw new Error(`Cannot derive an empty parameter lifting for ${this.name.name}`);
        }
        for(const parameterIndex of trackedParameters) {
            if(parameterIndex < 0 || parameterIndex >= this.parameters.length) {
                throw new Error(`${this.name.name} has no parameter at index ${parameterIndex}`);
            }
        }
        const cacheKey = trackedParameters.join(",");
        let byParameterSet = this.parameterLiftingCache;
        const cached = byParameterSet?.get(cacheKey);
        if(cached) return cached;
        if(this.indices.length) throw new Error(`Cannot derive parameter lifting for indexed family ${this.name.name} yet`);
        let parameterScopes = scopes;
        const parameterValues: Term[] = [];
        for(const parameter of this.parameters) {
            const parameterType = parameter.type(parameterScopes).evaluateIn(parameterScopes);
            if(!(parameterType.type(parameterScopes).whnf(parameterScopes) instanceof Universe)) {
                throw new Error(`Parameter ${parameter.binder.name} of ${this.name.name} is not a type`);
            }
            const neutral = new Variable(parameter.binder, parameterType);
            parameterValues.push(neutral);
            parameterScopes = neutral.addTo(parameterScopes);
        }
        // iterate over this class's constructors and run `deriveOccurence` on each one
        const constructorPlans = new Map<symbol, ParameterLiftingFieldPlan[]>();
        for(const constructor of this.constructors) {
            let fieldScopes = parameterScopes;
            const plans: ParameterLiftingFieldPlan[] = [];
            for(const field of constructor.fields) {
                const fieldType = field.type(fieldScopes).evaluateIn(fieldScopes).whnf(fieldScopes);
                if(!(fieldType.type(fieldScopes).whnf(fieldScopes) instanceof Universe)) {
                    throw new Error(`Field ${field.binder.name} of ${constructor.name.name} in ${this.name.name} is not a type`);
                }
                const sourcePlan = this.deriveOccurrence(
                    fieldType, fieldScopes,
                    {kind: "family", definition: this, parameterValues},
                    constructor, field, true, `field ${field.binder.name}`
                );
                if(sourcePlan && sourcePlan.kind != "recursive") {
                    throw new Error(`Parameter lifting for ${this.name.name} requires direct recursion in its constructors, not ${sourcePlan.kind} (constructor ${constructor.name.name}, field ${field.binder.name})`);
                }
                // go through all tracked parameters and check them
                const parameterOccurrences: {parameterIndex: number; plan: OccurrencePlan}[] = [];
                for(const parameterIndex of trackedParameters) {
                    const parameterPlan = this.deriveOccurrence(
                        fieldType, fieldScopes,
                        {
                            kind: "parameter",
                            definition: this,
                            parameterIndex,
                            parameterValues,
                            parameterValue: parameterValues[parameterIndex]!
                        },
                        constructor, field, true, `field ${field.binder.name}`
                    );
                    if(parameterPlan == undefined) continue; // there wasn't anything to recurse on
                    if(sourcePlan) {
                        if(parameterPlan.kind != "lifting-self") {
                            throw new Error(`Recursive field ${field.binder.name} of ${constructor.name.name} did not preserve tracked parameter ${parameterIndex}`);
                        }
                        continue;
                    }
                    if(parameterPlan.kind != "parameter") {
                        throw new Error(`Parameter lifting for ${this.name.name} doesn't support nested constructor-field occurrences yet (constructor ${constructor.name.name}, field ${field.binder.name})`);
                    }
                    parameterOccurrences.push({parameterIndex, plan: parameterPlan});
                }

                plans.push({recursive: sourcePlan != undefined, parameterOccurrences});
                const neutral = new Variable(field.binder, fieldType);
                fieldScopes = neutral.addTo(fieldScopes);
            }
            constructorPlans.set(constructor.name.id, plans);
        }
        const predicateParameters = new Map<number, Name>();
        const predicateFields: FieldDefinition[] = [];
        for(const parameterIndex of trackedParameters) {
            const predicateParameter = new Name(`P${parameterIndex + 1}`);
            predicateParameters.set(parameterIndex, predicateParameter);
            predicateFields.push({
                binder: predicateParameter,
                type: predicateScopes => {
                    const trackedType = scopedValue(
                        predicateScopes, this.parameters[parameterIndex]!.binder
                    );
                    const argumentBinder = new Name(`${this.parameters[parameterIndex]!.binder.name}_value`);
                    return buildPiTypeTelescope(
                        [{binder: argumentBinder, type: () => trackedType}],
                        predicateScopes,
                        () => new Universe(this.universeLevel)
                    );
                }
            });
        }
        // combine!
        const liftedDefinitionName = new Name(
            `All${this.name.name}_${trackedParameters.map(index => index + 1).join("_")}`
        );
        const liftedIndexBinder = new Name(`${this.name.name}_values`);
        let liftedDefinition!: InductiveDefinition;
        const liftedConstructors = new Map<symbol, ConstructorDefinition>();
        const newConstructors: ConstructorDefinition[] = [];
        for(const constructor of this.constructors) {
            const fieldPlans = constructorPlans.get(constructor.name.id)!;
            const fields: FieldDefinition[] = constructor.fields.map(field => ({...field}));
            for(let i = 0; i < constructor.fields.length; i++) {
                const fieldPlan = fieldPlans[i]!, sourceField = constructor.fields[i]!;
                if(fieldPlan.recursive) {
                    const ihBinder = new Name(`${sourceField.binder.name}_ih`);
                    fields.push({
                        binder: ihBinder,
                        type: fieldScopes => {
                            const originalParameters = this.parameters.map(parameter =>
                                scopedValue(fieldScopes, parameter.binder)
                            );
                            const predicates = trackedParameters.map(parameterIndex =>
                                scopedValue(fieldScopes, predicateParameters.get(parameterIndex)!)
                            );
                            const fieldValue = scopedValue(fieldScopes, sourceField.binder);
                            return new InductiveClass(
                                liftedDefinition,
                                [...originalParameters, ...predicates],
                                [fieldValue]
                            );
                        }
                    });
                    continue;
                }
                for(const occurrence of fieldPlan.parameterOccurrences) {
                    const ihBinder = new Name(`${sourceField.binder.name}_ih_${occurrence.parameterIndex + 1}`);
                    fields.push({
                        binder: ihBinder,
                        type: fieldScopes => {
                            const predicate = scopedValue(
                                fieldScopes, predicateParameters.get(occurrence.parameterIndex)!
                            );
                            const fieldValue = scopedValue(fieldScopes, sourceField.binder);
                            return new Call(predicate, fieldValue);
                        }
                    });
                }
            }
            // assemble a "lifted constructor", which is basically a new class that represents
            // how to recurse on this class
            const liftedConstructor: ConstructorDefinition = {
                name: new Name(`all_${constructor.name.name}`),
                fields,
                resultIndices: fieldScopes => {
                    const originalParameters = this.parameters.map(parameter => scopedValue(fieldScopes, parameter.binder));
                    const originalFields = constructor.fields.map(field => scopedValue(fieldScopes, field.binder));
                    const sourceValue = this.buildConstructorValue(
                        constructor, originalParameters, originalFields, fieldScopes
                    );
                    return [sourceValue];
                }
            };
            liftedConstructors.set(constructor.name.id, liftedConstructor);
            newConstructors.push(liftedConstructor);
        }
        const liftedIndex: FieldDefinition = {
            binder: liftedIndexBinder,
            type: indexScopes => {
                const originalParameters = this.parameters.map(parameter => scopedValue(indexScopes, parameter.binder));
                return new InductiveClass(this, originalParameters, []);
            }
        };
        liftedDefinition = new InductiveDefinition(
            liftedDefinitionName,
            this.universeLevel,
            [...this.parameters.map(parameter => ({...parameter})), ...predicateFields],
            [liftedIndex],
            newConstructors
        );
        const result: ParameterLiftingDerivation = {
            definition: this,
            trackedParameterIndices: trackedParameters,
            predicateParameters,
            constructors: constructorPlans,
            liftedDefinition,
            liftedConstructors
        };
        if(!byParameterSet) {
            byParameterSet = new Map();
            this.parameterLiftingCache = byParameterSet;
        }
        byParameterSet.set(cacheKey, result);
        return result;
    }
    /** turn an `OccurencePlan` into an inductive hypothesis */
    occurrenceHypothesisType(plan: OccurrencePlan, motive: Term, value: Term, scopes: Scopes): Term {
        switch(plan.kind) {
            case "recursive":
                return applyInductiveMotive(motive, plan.familyType.indices, value, scopes);
            case "nested": {
                const predicates = new Map<number, Term>();
                for(const parameter of plan.parameters) {
                    const elementType = plan.familyType.parameters[parameter.parameterIndex];
                    if(elementType == undefined) {
                        throw new Error(`Missing parameter ${parameter.parameterIndex} in ${plan.familyType.definition.name.name}`);
                    }
                    const predicateBinder = new Name(`nested_ih_value_${parameter.parameterIndex + 1}`);
                    const predicateVariable = new Variable(predicateBinder, elementType);
                    const predicateScopes = predicateVariable.addTo(scopes);
                    const predicateBody = this.occurrenceHypothesisType(
                        parameter.inner, motive, predicateVariable, predicateScopes
                    );
                    predicates.set(
                        parameter.parameterIndex,
                        new Pi(predicateBinder, elementType, predicateBody).evaluateIn(scopes)
                    );
                }
                const predicateArguments = plan.lifting.trackedParameterIndices.map(parameterIndex => {
                    const predicate = predicates.get(parameterIndex);
                    if(predicate == undefined) {
                        throw new Error(`Missing predicate for tracked parameter ${parameterIndex} of ${plan.familyType.definition.name.name}`);
                    }
                    return predicate;
                });
                return new InductiveClass(
                    plan.lifting.liftedDefinition,
                    [...plan.familyType.parameters, ...predicateArguments],
                    [value]
                );
            }
            case "parameter":
            case "lifting-self":
                throw new Error(`A ${plan.kind} occurrence is only valid while generating a parameter-lifting family`);
        }
    }
    /** ensure that all constructors are positive and have derivable induction hypotheses */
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
                this.deriveOccurrence(
                    fieldType, fieldScopes, {kind: "family", definition: this, parameterValues},
                    constructor, field, true, `field ${field.binder.name}`
                );
                const neutral = new Variable(field.binder, fieldType);
                fieldScopes = neutral.addTo(fieldScopes);
            }
        }
    }
    /** analyze every recursive occurrence in a constructor (direct or nested) */
    analyzeRecursiveOccurrences(
        constructor: ConstructorDefinition,
        parameterValues: Term[],
        scopes: Scopes,
        fieldValues?: Term[]
    ): RecursiveOccurrenceInfo[] {
        if(!this.constructors.includes(constructor)) {
            throw new Error(`Constructor ${constructor.name.name} does not belong to ${this.name.name}`);
        }
        if(fieldValues != undefined && fieldValues.length != constructor.fields.length) {
            throw new Error(`Constructor ${constructor.name.name} expects ${constructor.fields.length} fields, got ${fieldValues.length}`);
        }
        let currentScopes = this.scopesForParameters(parameterValues, scopes);
        const occurences: RecursiveOccurrenceInfo[] = [];
        for(let i = 0; i < constructor.fields.length; i++) {
            const field = constructor.fields[i]!;
            const fieldType = field.type(currentScopes).evaluateIn(currentScopes).whnf(currentScopes);
            const fieldValue = fieldValues?.[i] ?? new Variable(field.binder, fieldType);
            if(fieldValues != undefined) {
                const actualFieldType = fieldValue.type(currentScopes).whnf(currentScopes);
                if(!actualFieldType.isDefEq(fieldType, currentScopes)) {
                    throw new Error(`Field ${field.binder.name} of ${constructor.name.name} has type ${actualFieldType.toString()}, expected ${fieldType.toString()}`);
                }
            }
            const plan = this.deriveOccurrence(
                fieldType, currentScopes, {kind: "family", definition: this, parameterValues},
                constructor, field, true, `field ${field.binder.name}`
            );
            if(plan) occurences.push({index: i, field, plan});
            currentScopes = {
                ...currentScopes,
                tc: currentScopes.tc.extend(field.binder.id, fieldType),
                vc: currentScopes.vc.extend(field.binder.id, fieldValue)
            };
        }
        return occurences;
    }
    /** construct an object directly */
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
    /** construct the expected type of a motive for this inductive family */
    motiveType(parameterValues: Term[], scopes: Scopes): Term {
        const parameterScopes = this.scopesForParameters(parameterValues, scopes);
        const valueBinder = new Name(`_${this.name.name}_motive_value`);
        const entries: FieldDefinition[] = [...this.indices, {binder: valueBinder, type: indexScopes => new InductiveClass(
            this, parameterValues, this.indices.map(index => scopedValue(indexScopes, index.binder))
        )}];
        return buildPiTypeTelescope(
            entries,
            parameterScopes,
            () => new Universe(this.universeLevel)
        );
    }
    /** determine the expected type for a recursor */
    constructorCaseType(constructor: ConstructorDefinition, parameterValues: Term[], motive: Term, scopes: Scopes) {
        if(!this.constructors.includes(constructor)) {
            throw new Error(`Constructor ${constructor.name.name} does not belong to ${this.name.name}`);
        }
        const parameterScopes = this.scopesForParameters(parameterValues, scopes);
        return buildPiTypeTelescope(constructor.fields, parameterScopes, (fieldValues, fieldScopes) => {
            const recursiveOccurrences = this.analyzeRecursiveOccurrences(
                constructor, parameterValues, scopes, fieldValues
            );
            const constructorValue = this.buildConstructorValue(constructor, parameterValues, fieldValues, fieldScopes);
            const buildHypotheses = (index: number, currentScopes: Scopes): Term => {
                if(index == recursiveOccurrences.length) {
                    return applyInductiveMotive(motive, constructorValue.resultIndices, constructorValue, currentScopes);
                }
                const occurrence = recursiveOccurrences[index]!;
                const recursiveValue = fieldValues[occurrence.index]!;
                const ihType = this.occurrenceHypothesisType(
                    occurrence.plan, motive, recursiveValue, currentScopes
                );
                if(!(ihType.type(currentScopes).whnf(currentScopes) instanceof Universe)) {
                    throw new Error(`Induction hypothesis for ${occurrence.field.binder.name} is not a type`);
                }
                const ihName = new Name(`${occurrence.field.binder.name}_ih`);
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
            return new InductiveClass(this, parameterValues, indexValues);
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
        let currentScopes = installConstant(scopes, this.name, familyType, familyTerm).scopes;
        const constructorTerms = new Map<symbol, Term>(), constructorTypes = new Map<symbol, Term>();
        for(const constructor of this.constructors) {
            const constructorTerm = this.construct(constructor, currentScopes);
            const constructorType = constructorTerm.type(currentScopes);
            constructorTerms.set(constructor.name.id, constructorTerm);
            constructorTypes.set(constructor.name.id, constructorType);
            currentScopes = installConstant(currentScopes, constructor.name, constructorType, constructorTerm).scopes;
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


/** go through constructors and attempt to determine their common class */
export function inferTypeFromConstructors(constructorIds: Iterable<symbol>, scrutineeType: Term, scopes: Scopes) {
    const ids = [...new Set(constructorIds)];
    if(ids.length == 0) return undefined;
    let inferred: InductiveClass | undefined;
    const succeeded = scopes.mc.transaction(() => {
        let definition: InductiveDefinition | undefined;
        let parameters: Term[] | undefined;
        const unresolvedScrutineeType = scrutineeType.whnf(scopes);
        const metaScopes = unresolvedScrutineeType instanceof Metavariable
            ? {tc: unresolvedScrutineeType.localTC, vc: unresolvedScrutineeType.localVC, mc: scopes.mc}
            : scopes;

        for(const id of ids) {
            const constructor = scopes.vc.get(id);
            if(!(constructor instanceof Constant)) return false;
            // apply everything to a new metavariable (to see what happens)
            let application: Term = constructor;
            let resultType = application.type(scopes).whnf(scopes);
            let binderCount = 0;
            while(resultType instanceof PiType) {
                if(++binderCount > 256) return false;
                const domain = resultType.inType.evaluateIn(scopes);
                const argument = Metavariable.fresh(domain, metaScopes);
                application = new Call(application, argument);
                resultType = application.type(scopes).whnf(scopes);
            }
            if(!(resultType instanceof InductiveClass) ||
                !resultType.definition.constructors.some(item => item.name.id == id)) return false;
            if(definition == undefined) {
                definition = resultType.definition;
                parameters = [...resultType.parameters];
                continue;
            }
            if(resultType.definition != definition || parameters == undefined ||
                resultType.parameters.length != parameters.length) return false;
            for(let i = 0; i < parameters.length; i++) {
                if(!parameters[i]!.unify(resultType.parameters[i]!, scopes)) return false;
            }
        }
        if(definition == undefined || parameters == undefined) return false;

        let indexScopes = definition.scopesForParameters(parameters, scopes);
        const indices: Term[] = [];
        for(const index of definition.indices) {
            const indexType = index.type(indexScopes).evaluateIn(indexScopes);
            const indexValue = Metavariable.fresh(indexType, metaScopes);
            indices.push(indexValue);
            indexScopes = {
                ...indexScopes,
                tc: indexScopes.tc.extend(index.binder.id, indexType),
                vc: indexScopes.vc.extend(index.binder.id, indexValue)
            };
        }

        const familyType = new InductiveClass(definition, parameters, indices);
        if(!scrutineeType.unify(familyType, scopes)) return false;
        inferred = familyType;
        return true;
    });

    return succeeded ? inferred : undefined;
}
