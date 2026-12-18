import { Expression } from "../kernel/expression.js";
import { Call, Name, Scopes, Term, Universe, ValueContext, Variable } from "../kernel/term.js";
import { applyInductiveMotive, Inductive, InductiveDefinition, InductiveTypeValue, termsAreDefEq, unifyTermArrays, unionTermMetadata } from "./inductive.js";

/** inductive recursion!! very fancy (but also complicated) */
export class InductiveRec extends Term {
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
    override evaluate(vc: ValueContext) {
        const parameters = this.parameters.map(parameter => parameter.evaluate(vc));
        const motive = this.motive.evaluate(vc);
        const cases = new Map([...this.cases].map(([id, value]) => [id, value.evaluate(vc)]));
        const variable = this.variable.evaluate(vc);
        if(parameters.every((x, i) => x == this.parameters[i]) && motive == this.motive && [...cases].every(([id, value]) => value == this.cases.get(id)) && variable == this.variable) return this;
        return new InductiveRec(this.definition, parameters, motive, cases, variable);
    }
    override evaluateIn(scopes: Scopes) {
        const parameters = this.parameters.map(parameter => parameter.evaluateIn(scopes));
        const motive = this.motive.evaluateIn(scopes);
        const cases = new Map([...this.cases].map(([id, value]) => [id, value.evaluateIn(scopes)]));
        const variable = this.variable.evaluateIn(scopes);
        if(parameters.every((x, i) => x == this.parameters[i]) && motive == this.motive &&
            [...cases].every(([id, value]) => value == this.cases.get(id)) && variable == this.variable) return this;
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