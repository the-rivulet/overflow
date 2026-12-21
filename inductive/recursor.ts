import { Expression } from "../kernel/expression.js";
import { Call, Name, Pi, Scopes, Term, Universe, ValueContext, Variable } from "../kernel/term.js";
import { applyInductiveMotive, buildPiTelescope, Inductive, InductiveDefinition, InductiveClass, inferTypeFromConstructors, OccurrencePlan, ParameterLiftingDerivation, RecursiveOccurrenceInfo, termsAreDefEq, unifyTermArrays, unionTermMetadata } from "./inductive.js";

function buildParameterLiftingCases(
    lifting: ParameterLiftingDerivation,
    sourceParameters: Term[],
    predicates: ReadonlyMap<number, Term>,
    predicateEvidence: ReadonlyMap<number, Term>,
    motive: Term,
    scopes: Scopes
): ReadonlyMap<symbol, Term> {
    const source = lifting.definition;
    const lifted = lifting.liftedDefinition;
    const parameterScopes = source.scopesForParameters(sourceParameters, scopes);
    const cases = new Map<symbol, Term>();
    const predicateArguments = lifting.trackedParameterIndices.map(parameterIndex => {
        const predicate = predicates.get(parameterIndex);
        if(predicate == undefined) throw new Error(`Missing predicate for tracked parameter ${parameterIndex} of ${source.name.name}`);
        return predicate;
    });
    for(const constructor of source.constructors) {
        const branch = buildPiTelescope(constructor.fields, parameterScopes, (fieldValues, fieldScopes) => {
            const recursiveOccurrences = source.analyzeRecursiveOccurrences(
                constructor, sourceParameters, scopes, fieldValues
            ).filter((occurrence): occurrence is RecursiveOccurrenceInfo & {
                plan: Extract<OccurrencePlan, {kind: "recursive"}> // come on, typescript, infer this for me
            } => occurrence.plan.kind == "recursive");
            const ihEntries = recursiveOccurrences.map(occurrence => ({
                binder: new Name(`${occurrence.field.binder.name}_ih`),
                type: () => applyInductiveMotive(
                    motive,
                    occurrence.plan.familyType.indices,
                    fieldValues[occurrence.index]!,
                    fieldScopes
                )
            }));
            return buildPiTelescope(ihEntries, fieldScopes, (ihValues, finalScopes) => {
                const recursiveIHs = new Map<number, Term>();
                recursiveOccurrences.forEach((occurrence, index) => {
                    recursiveIHs.set(occurrence.index, ihValues[index]!);
                });
                const fieldPlans = lifting.constructors.get(constructor.name.id);
                if(!fieldPlans || fieldPlans.length != constructor.fields.length) {
                    throw new Error(`Missing parameter-lifting derivation for ${source.name.name}.${constructor.name.name}`);
                }
                const liftedFields = [...fieldValues];
                for(let i = 0; i < fieldPlans.length; i++) {
                    const fieldPlan = fieldPlans[i]!;
                    if(fieldPlan.recursive) {
                        const inductionHypothesis = recursiveIHs.get(i);
                        if(!inductionHypothesis) {
                            throw new Error(`Missing recursive induction hypothesis for ${source.name.name}.${constructor.name.name}.${constructor.fields[i]!.binder.name}`);
                        }
                        liftedFields.push(inductionHypothesis);
                        continue;
                    }
                    for(const occurrence of fieldPlan.parameterOccurrences) {
                        if(occurrence.plan.kind != "parameter") {
                            throw new Error(`Unsupported occurrence in parameter-lifting constructor ${source.name.name}.${constructor.name.name}`);
                        }
                        const evidence = predicateEvidence.get(occurrence.parameterIndex);
                        if(evidence == undefined) {
                            throw new Error(`Missing predicate evidence for parameter ${occurrence.parameterIndex} of ${source.name.name}`);
                        }
                        liftedFields.push(new Call(evidence, fieldValues[i]!));
                    }
                }
                const liftedConstructor = lifting.liftedConstructors.get(constructor.name.id);
                if(!liftedConstructor) {
                    throw new Error(`Missing generated constructor for ${source.name.name}.${constructor.name.name}`);
                }
                return lifted.buildConstructorValue(
                    liftedConstructor,
                    [...sourceParameters, ...predicateArguments],
                    liftedFields,
                    finalScopes
                );
            });
        });
        cases.set(constructor.name.id, branch);
    }
    return cases;
}

/** generate an occurence hypothesis from an `OccurencePlan` */
function buildOccurrenceHypothesis(
    targetDefinition: InductiveDefinition,
    plan: OccurrencePlan,
    motive: Term,
    cases: ReadonlyMap<symbol, Term>,
    value: Term,
    scopes: Scopes
) {
    switch(plan.kind) {
        case "recursive":
            return new InductiveRec(targetDefinition, plan.familyType.parameters, motive, cases, value);
        case "nested": {
            const predicates = new Map<number, Term>();
            const predicateEvidence = new Map<number, Term>();
            for(const parameter of plan.parameters) {
                const elementType = plan.familyType.parameters[parameter.parameterIndex];
                if(elementType == undefined) {
                    throw new Error(`Missing parameter ${parameter.parameterIndex} in ${plan.familyType.definition.name.name}`);
                }
                const predicateBinder = new Name(`nested_ih_value_${parameter.parameterIndex + 1}`);
                const predicateVariable = new Variable(predicateBinder, elementType);
                const predicateScopes = predicateVariable.addTo(scopes);
                const predicateBody = targetDefinition.occurrenceHypothesisType(
                    parameter.inner, motive, predicateVariable, predicateScopes
                );
                predicates.set(
                    parameter.parameterIndex,
                    new Pi(predicateBinder, elementType, predicateBody).evaluateIn(scopes)
                );
                const evidenceBody = buildOccurrenceHypothesis(
                    targetDefinition, parameter.inner, motive, cases,
                    predicateVariable, predicateScopes
                );
                predicateEvidence.set(
                    parameter.parameterIndex,
                    new Pi(predicateBinder, elementType, evidenceBody).evaluateIn(scopes)
                );
            }
            const predicateArguments = plan.lifting.trackedParameterIndices.map(parameterIndex => {
                const predicate = predicates.get(parameterIndex);
                if(predicate == undefined) {
                    throw new Error(`Missing predicate for tracked parameter ${parameterIndex} of ${plan.familyType.definition.name.name}`);
                }
                return predicate;
            });
            const valuesBinder = new Name(`${plan.familyType.definition.name.name}_values`);
            const sourceFamilyType = new InductiveClass(
                plan.familyType.definition, plan.familyType.parameters, []
            );
            const valuesVariable = new Variable(valuesBinder, sourceFamilyType);
            const liftedResultType = new InductiveClass(
                plan.lifting.liftedDefinition,
                [...plan.familyType.parameters, ...predicateArguments],
                [valuesVariable]
            );
            const liftedMotive = new Pi(valuesBinder, sourceFamilyType, liftedResultType).evaluateIn(scopes);
            const liftedCases = buildParameterLiftingCases(
                plan.lifting,
                plan.familyType.parameters,
                predicates,
                predicateEvidence,
                liftedMotive,
                scopes
            );
            return new InductiveRec(
                plan.familyType.definition,
                plan.familyType.parameters,
                liftedMotive,
                liftedCases,
                value
            );
        }
        case "parameter":
        case "lifting-self":
            throw new Error(`A ${plan.kind} occurrence cannot be turned into an induction hypothesis`);
    }
}

/** inductive recursion!! very fancy (but also complicated) */
export class InductiveRec extends Term {
    dependencies: ReadonlySet<symbol>;
    freeVariables: ReadonlySet<symbol>;
    cases: ReadonlyMap<symbol, Term>;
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
        const parameters = this.parameters.length ? ` ${this.parameters.map(x => x.toString()).join(" ")}` : "";
        const cases = this.definition.constructors.map(constructor =>
            `    | ${constructor.name.name} ⇒ ${this.cases.get(constructor.name.id)!.toString()}`
        ).join("\n");
        return `${this.definition.name.name}.rec${parameters} {\n${cases}\n} ${this.variable.toString()}`;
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
        const familyType = new InductiveClass(this.definition, this.parameters, indexVariables);
        const value = new Variable(new Name(`_${this.definition.name.name}`), familyType);
        const valueScopes = value.addTo(currentScopes);
        const result = applyInductiveMotive(this.motive, indexVariables, value, valueScopes);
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
            if(!actualType.tryUnify(expectedType, scopes)) {
                throw new Error(`Eliminator case ${constructor.name.name} has type ${actualType.toString()}, expected ${expectedType.toString()}`);
            }
        }
    }
    /** this runs a few checks as well (couldn't find a better place to put it) */
    type(scopes: Scopes) {
        const inType = this.variable.type(scopes).whnf(scopes);
        if(!(inType instanceof InductiveClass) || inType.definition != this.definition) {
            throw new Error(`Cannot eliminate ${this.variable.toString()} as ${this.definition.name.name}`);
        }
        if(!termsAreDefEq(inType.parameters, this.parameters, scopes)) {
            throw new Error(`Eliminator parameters do not match the type of ${this.variable.toString()}`);
        }
        this.checkMotive(scopes);
        this.checkCases(scopes);
        const motive = this.motive.evaluateIn(scopes);
        const variable = this.variable.evaluateIn(scopes);
        const resultType = applyInductiveMotive(motive, inType.indices, variable, scopes);
        if(!(resultType.type(scopes).whnf(scopes) instanceof Universe)) {
            throw new Error(`Eliminator result for ${this.definition.name.name} is not a type`);
        }
        return resultType;
    }
    // full evaluation can sometimes lead to an infinite loop here... try to avoid it
    override evaluate(vc: ValueContext) {
        const parameters = this.parameters.map(parameter => parameter.evaluate(vc));
        const motive = this.motive.evaluate(vc);
        const cases = new Map([...this.cases].map(([id, branch]) => [id, branch.evaluate(vc)]));
        const variable = this.variable instanceof Variable
            ? this.variable.evaluate(vc)
            : this.variable;
        const casesUnchanged = [...cases].every(([id, branch]) => branch === this.cases.get(id));
        if(parameters.every((x, i) => x == this.parameters[i]) &&
            motive == this.motive && variable == this.variable && casesUnchanged) return this;
        return new InductiveRec(this.definition, parameters, motive, cases, variable);
    }
    override evaluateIn(scopes: Scopes) {
        const parameters = this.parameters.map(parameter => parameter.evaluateIn(scopes));
        const motive = this.motive.evaluateIn(scopes);
        const cases = new Map([...this.cases].map(([id, branch]) => [id, branch.evaluateIn(scopes)]));
        const variable = this.variable instanceof Variable
            ? this.variable.evaluateIn(scopes)
            : this.variable;
        const casesUnchanged = [...cases].every(([id, branch]) => branch === this.cases.get(id));
        if(parameters.every((x, i) => x == this.parameters[i]) && motive == this.motive && variable == this.variable && casesUnchanged) return this;
        return new InductiveRec(this.definition, parameters, motive, cases, variable);
    }
    override whnf(scopes: Scopes) {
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
        const recursiveOccurrences = this.definition.analyzeRecursiveOccurrences(
            constructor,
            variable.parameters,
            scopes,
            variable.fields
        );
        let result = branch.evaluateIn(scopes);
        // apply all constructor fields first, then the derived induction hypotheses
        // this should hopefully put everything in the correct order
        for(const field of variable.fields) result = new Call(result, field);
        for(const occurrence of recursiveOccurrences) {
            const recursiveValue = variable.fields[occurrence.index]!;
            const hypothesis = buildOccurrenceHypothesis(
                this.definition,
                occurrence.plan,
                this.motive,
                this.cases,
                recursiveValue,
                scopes
            );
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
    override unifyInner(right: Term, scopes: Scopes) {
        if(!(right instanceof InductiveRec) || this.definition != right.definition) return false;
        if(!unifyTermArrays(this.parameters, right.parameters, scopes) ||
            !this.motive.unify(right.motive, scopes) ||
            !this.variable.unify(right.variable, scopes)) return false;
        return this.definition.constructors.every(constructor =>
            this.cases.get(constructor.name.id)!.unify(right.cases.get(constructor.name.id)!, scopes)
        );
    }
    override normalize(scopes: Scopes): Term {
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
export class InductiveRecExpr extends Expression {
    public definition: InductiveDefinition | undefined;
    public motive: Expression;
    public cases: ReadonlyMap<symbol, Expression>;
    public variable: Expression;
    constructor(definition: InductiveDefinition, motive: Expression, cases: ReadonlyMap<symbol, Expression>, variable: Expression);
    constructor(motive: Expression, cases: ReadonlyMap<symbol, Expression>, variable: Expression);
    // combine the overloads...
    constructor(
        definitionOrMotive: InductiveDefinition | Expression,
        motiveOrCases: Expression | ReadonlyMap<symbol, Expression>,
        casesOrVariable: ReadonlyMap<symbol, Expression> | Expression,
        explicitVariable?: Expression
    ) {
        super();
        if(definitionOrMotive instanceof InductiveDefinition) {
            if(!(motiveOrCases instanceof Expression) || explicitVariable == undefined || casesOrVariable instanceof Expression) {
                throw new Error("Invalid InductiveRecExpr constructor arguments");
            }
            this.definition = definitionOrMotive;
            this.motive = motiveOrCases;
            this.cases = casesOrVariable;
            this.variable = explicitVariable;
        } else {
            if(motiveOrCases instanceof Expression || !(casesOrVariable instanceof Expression) || explicitVariable != undefined) {
                throw new Error("Invalid InductiveRecExpr constructor arguments");
            }
            this.definition = undefined;
            this.motive = definitionOrMotive;
            this.cases = motiveOrCases;
            this.variable = casesOrVariable;
        }
    }
    toString() {
        const renderedCases = this.definition == undefined
            ? [...this.cases.values()].map(branch => branch.toString()).join(", ")
            : this.definition.constructors.map(constructor => {
                const branch = this.cases.get(constructor.name.id);
                return `${constructor.name.name} ⇒ ${branch?.toString() ?? "<missing>"}`;
            }).join(", ");
        const family = this.definition?.name.name ?? "rec";
        return `${family} [${renderedCases}] ${this.variable.toString()}`;
    }
    check(scopes: Scopes) {
        let result: InductiveRec | undefined;
        const succeeded = scopes.mc.transaction(() => {
            const variable = this.variable.check(scopes);
            let vtype = variable.type(scopes).whnf(scopes);
            if(!(vtype instanceof InductiveClass)) {
                inferTypeFromConstructors(this.cases.keys(), variable.type(scopes), scopes);
                vtype = variable.type(scopes).whnf(scopes);
            }
            if(!(vtype instanceof InductiveClass)) {
                throw new Error(`Cannot eliminate ${variable.toString()} because its type (${vtype.toString()}) is not an inductive family`);
            }
            const definition = this.definition ?? vtype.definition;
            if(vtype.definition != definition) {
                throw new Error(`Cannot eliminate ${variable.toString()} as ${definition.name.name}`);
            }
            const knownConstructors = new Set(definition.constructors.map(constructor => constructor.name.id));
            for(const constructor of definition.constructors) {
                if(!this.cases.has(constructor.name.id)) throw new Error(`Missing eliminator case for ${constructor.name.name}`);
            }
            for(const id of this.cases.keys()) {
                if(!knownConstructors.has(id)) {
                    throw new Error(`Eliminator contains a case that does not belong to ${definition.name.name}`);
                }
            }
            const parameters = [...vtype.parameters];
            // this allows for some additional assigning
            const motive = this.motive.verify(scopes, definition.motiveType(parameters, scopes));
            const checkedCases = new Map<symbol, Term>();
            for(const constructor of definition.constructors) {
                const branchExpression = this.cases.get(constructor.name.id)!;
                const expectedBranchType = definition.constructorCaseType(constructor, parameters, motive, scopes);
                // check the other way (to potentially assign more stuff)
                const checkedBranch = branchExpression.verify(scopes, expectedBranchType);
                checkedCases.set(constructor.name.id, checkedBranch);
            }
            const eliminator = new InductiveRec(definition, parameters, motive, checkedCases, variable);
            eliminator.type(scopes); // this runs some checks
            result = eliminator;
            return true;
        });
        if(!succeeded || result == undefined) {
            const family = this.definition?.name.name ?? "inductive";
            throw new Error(`Failed to elaborate ${family} eliminator`);
        }
        return result;
    }
}