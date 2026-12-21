import { Call, ClosedPiType, Constant, Let, Metavariable, Name, Pi, PiType, Scopes, Term, TypeClosure, Universe, Variable } from "./term.js";

/** expressions, one of the fundamental parts of the language. this is the part that is directly written. */
export abstract class Expression {
    abstract toString(): string;
    /** an expression can be `check`ed, which determines its type and turns it into a `Term`, or throws an error
    if its type cannot be generated (due to a type error). */
    abstract check(scopes: Scopes): Term;
    /** similar to `check`, but we have a known expected type. */
    verify(scopes: Scopes, expectedType: Term): Term {
        const checked = this.check(scopes);
        const actualType = checked.type(scopes);
        if(!actualType.tryUnify(expectedType, scopes)) {
            throw new Error(`Expected an expression of type ${expectedType.toString()}, but ${this.toString()}'s type was ${actualType.toString()}`);
        } else return checked;
    }
    /** `check`, then ensure that this is a type (its type is Universe) */
    checkType(scopes: Scopes): Term {
        const term = this.check(scopes);
        const sort = term.type(scopes).whnf(scopes);
        if(!(sort instanceof Universe)) {
            throw new Error(`Expected a type, but ${this.toString()} had sort ${sort.toString()}`);
        }
        return term;
    }
    /** convenience for .check(s).evaluateIn(s) */
    evaluateIn(scopes: Scopes) {
        return this.check(scopes).evaluateIn(scopes);
    }
}

/** the expression form of `Universe` */
export class UniverseExpr extends Expression {
    constructor(public level = 0) { super(); }
    toString() { return "Type " + this.level; }
    check() { return new Universe(this.level); }
}

/** oops I dropped my expression in a hole */
export class HoleExpr extends Expression {
    toString() { return "?"; }
    makeGoal(scopes: Scopes, expectedType: Term) {
        return Metavariable.fresh(expectedType.evaluateIn(scopes), scopes);
    }
    check(scopes: Scopes) {
        // with no expected type, infer one and let subsequent constraints refine it.
        const inferredType = Metavariable.fresh(new Universe(0), scopes);
        return this.makeGoal(scopes, inferredType);
    }
    override checkType(scopes: Scopes) {
        // a hole in a type position denotes an unknown type
        return this.makeGoal(scopes, new Universe(0));
    }
    override verify(scopes: Scopes, expectedType: Term) {
        return this.makeGoal(scopes, expectedType);
    }
}

/** an expression for referencing a variable. */
export class IdExpr extends Expression {
    constructor(public variable: Name) { super(); }
    toString() { return this.variable.name; }
    private reference(scopes: Scopes): Term {
        const declaredType = scopes.tc.get(this.variable.id);
        if(declaredType == undefined) {
            throw new Error(`Dereferencing ${this.variable.name} failed`);
        }
        // Global constants are stable references. Keep the existing local-variable
        // behavior, where evaluation performs any substitution from ValueContext.
        const reference = scopes.vc.get(this.variable.id);
        return reference instanceof Constant
            ? reference
            : new Variable(this.variable, declaredType);
    }
    check(scopes: Scopes) {
        return this.reference(scopes);
    }
    override verify(scopes: Scopes, expectedType: Term) {
        const variable = this.reference(scopes);
        if(variable.type(scopes).tryUnify(expectedType, scopes)) return variable;
        // otherwise, try inserting implicits
        const inserted = insertLeadingImplicitArguments(variable, scopes);
        if(inserted.type(scopes).tryUnify(expectedType, scopes)) return inserted;
        const actualType = inserted.type(scopes);
        throw new Error(`Expected an expression of type ${expectedType.toString()}, but ${this.toString()}'s type was ${actualType.toString()}`);
    }
}
/** this helper "un-implicits" a function, inserting metavariables for its implicit arguments until there are none left */
export function insertLeadingImplicitArguments(term: Term, scopes: Scopes) {
    let result = term;
    while(true) {
        const functionType = result.type(scopes).whnf(scopes);
        if(!(functionType instanceof PiType) || !functionType.implicit) return result;
        const implicitType = functionType.inType.evaluateIn(scopes);
        const implicitArgument = Metavariable.fresh(implicitType, scopes);
        result = new Call(result, implicitArgument);
    }
}

/** the expression for constructing a `PiType` */
export class PiTypeExpr extends Expression {
    constructor(public binder: Name, public inType: Expression, public outType: Expression, public implicit = false) { super(); }
    toString() { return `${this.implicit ? "{" : "("}${this.binder.name} : ${this.inType.toString()}${this.implicit ? "}" : ")"} → ${this.outType.toString()}`; }
    check(scopes: Scopes) {
        const inType = this.inType.checkType(scopes).evaluateIn(scopes);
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
            new TypeClosure(this.binder, inType, innerScopes => outType.evaluateIn(innerScopes), scopes, outType),
            this.implicit
        );
    }
    static all(params: ([Name, Expression, boolean?])[], result: Expression) {
        return params.reduceRight((current, arg) => new PiTypeExpr(arg[0], arg[1], current, arg[2]), result);
    }
}

/** an `Expression` that constructs a dependent function */
export class PiExpr extends Expression {
    public inType: Expression | undefined;
    public body: Expression;
    public implicit: boolean;
    // overloads to handle either passing an expected type or not
    constructor(binder: Name, body: Expression, implicit?: boolean);
    constructor(binder: Name, inType: Expression, body: Expression, implicit?: boolean);
    // handle both overloads at once
    constructor(public binder: Name, inTypeOrBody: Expression, bodyOrImplicit?: Expression | boolean, implicit = false) {
        super();
        // assign properties based on which overload was used
        if(bodyOrImplicit == undefined) {
            this.inType = undefined;
            this.body = inTypeOrBody;
            this.implicit = implicit;
        } else if(typeof bodyOrImplicit == "boolean") {
            this.inType = undefined;
            this.body = inTypeOrBody;
            this.implicit = bodyOrImplicit;
        } else {
            this.inType = inTypeOrBody;
            this.body = bodyOrImplicit;
            this.implicit = implicit;
        }
    }
    toString() {
        const input = this.inType ? `${this.binder.name} : ${this.inType.toString()}` : this.binder.name;
        return `${this.implicit ? "{" : "("}${input}${this.implicit ? ")" : "}"} ⇒ ${this.body.toString()}`;
    }
    check(scopes: Scopes) {
        // when no annotation is supplied, create an unknown small type
        // (TODO: revisit this once I have universe-level metavariables working)
        const inType = this.inType ? this.inType.checkType(scopes) : Metavariable.fresh(new Universe(0), scopes);
        const neutral = new Variable(this.binder, inType);
        const scopes2: Scopes = {
            ...scopes,
            tc: scopes.tc.extend(this.binder.id, inType),
            vc: scopes.vc.extend(this.binder.id, neutral)
        };
        const body = this.body.check(scopes2);
        return new Pi(this.binder, inType, body, this.implicit);
    }
    override verify(scopes: Scopes, expectedType: Term) {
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
            let checkedDomain = domain;
            if(this.inType != undefined) {
                checkedDomain = this.inType.checkType(scopes);
                const annotatedDomain = checkedDomain.evaluateIn(scopes);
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
            checked = new Pi(this.binder, checkedDomain, body, this.implicit);
            return true;
        });
        if(!success || checked == undefined) {
            throw new Error(failure ?? `Checking ${this.toString()} against ${expectedType.toString()} failed`);
        }
        return checked;
    }
    static all(params: ([Name] | [Name, boolean] | [Name, Expression, boolean?])[], result: Expression) {
        return params.reduceRight((current, arg) =>
            (arg.length == 1 ? new PiExpr(arg[0], current) : 
            typeof arg[1] == "boolean" ? new PiExpr(arg[0], current, arg[1]) :
            new PiExpr(arg[0], arg[1], current, arg[2] ?? false)), result
        );
    }
}

export class CallExpr extends Expression {
    constructor(public func: Expression, public arg: Expression) { super(); }
    toString() {
        const args: Expression[] = [];
        let head: Expression = this;
        while(head instanceof CallExpr) { args.unshift(head.arg); head = head.func; }
        const renderedArgs = args.map(arg => {
            const text = arg.toString();
            return (arg instanceof IdExpr) ? text : `(${text})`;
        });
        return [head.toString(), ...renderedArgs].join(" ");
    }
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
        else if(!(reduced instanceof Metavariable)) throw new Error(`Expected to call a function, but called ${reduced.toString()}`);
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
    static all(func: Expression, ...args: Expression[]) {
        return args.reduce((current, arg) => new CallExpr(current, arg), func);
    }
}

/** An expression for constructing a local definition. */
export class LetExpr extends Expression {
    public type: Expression | undefined;
    public value: Expression;
    public body: Expression;
    // overloads to handle either passing an expected type or not
    constructor(binder: Name, value: Expression, body: Expression);
    constructor(binder: Name, inType: Expression | undefined, value: Expression, body: Expression);
    // handle both overloads at once
    constructor(public binder: Name, inTypeOrValue: Expression, valueOrBody: Expression, body?: Expression) {
        super();
        if(body == undefined) {
            this.type = undefined;
            this.value = inTypeOrValue;
            this.body = valueOrBody;
        } else {
            this.type = inTypeOrValue;
            this.value = valueOrBody;
            this.body = body;
        }
    }
    toString() {
        const annotation = this.type == undefined ? "" : ` : ${this.type.toString()}`;
        return `let ${this.binder.name}${annotation} := ${this.value.toString()}; ${this.body.toString()}`;
    }
    checkInner(scopes: Scopes, expectedType?: Term) {
        let type: Term, value: Term;
        if(this.type !== undefined) {
            type = this.type.checkType(scopes).evaluateIn(scopes);
            value = this.value.verify(scopes, type);
        } else {
            value = this.value.check(scopes);
            type = value.type(scopes).evaluateIn(scopes);
        }
        const neutral = new Variable(this.binder, type);
        const bodyScopes = neutral.addTo(scopes);
        const body = expectedType == undefined
            ? this.body.check(bodyScopes)
            : this.body.verify(bodyScopes, expectedType);
        return new Let(this.binder, type, value, body);
    }
    check(scopes: Scopes, expectedType?: Term) {
        let result: Let | undefined;
        const success = scopes.mc.transaction(() => {
            result = this.checkInner(scopes, expectedType);
            return true;
        });
        if (!success || result == undefined) {
            throw new Error(`Failed to check let expression: ${this.toString()}`);
        }
        return result;
    }
}