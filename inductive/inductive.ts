import { Call, Metavariable, Name, Pi, PiType, Scopes, Term, TermMetadata, TypeClosure, Universe, ValueContext, Variable } from "../kernel/term.js";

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
export class InductiveTypeValue extends Term {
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
    override evaluate(vc: ValueContext) {
        const parameters = this.parameters.map(parameter => parameter.evaluate(vc));
        const indices = this.indices.map(index => index.evaluate(vc));
        return parameters.every((term, i) => term == this.parameters[i]) &&
            indices.every((term, i) => term == this.indices[i])
            ? this
            : new InductiveTypeValue(this.definition, parameters, indices);
    }
    override evaluateIn(scopes: Scopes) {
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
    override unifyInner(right: Term, scopes: Scopes) {
        return right instanceof InductiveTypeValue &&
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
            : new InductiveTypeValue(this.definition, parameters, indices);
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
        return new InductiveTypeValue(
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

/** holds information about a recursion, used internally for induction reasons */
interface RecursiveFieldInfo {
    readonly index: number;
    readonly field: FieldDefinition;
    readonly familyType: InductiveTypeValue;
}
/** apply an eliminator motive to the indices then the eliminated value */
export function applyInductiveMotive(motive: Term, indices: Term[], value: Term) {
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
export class InductiveDefinition {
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