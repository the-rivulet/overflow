console.info(`Welcome to Overflow//Restructured\nCurrent version: 1.1.0`);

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
    verify(scopes: Scopes, expectedType: Term) {
        // for a default implementation, just infer the type and compare it to the expected type
        const checked = this.check(scopes);
        const ctype = checked.type(scopes.vc);
        if(!ctype.isDefEq(expectedType, scopes)) {
            throw new Error(`Expected ${this.toString()} to have type ${expectedType.toString()}, but it was ${ctype.toString()}`);
        }
        return checked;
    }
}
/** terms, one of the fundamental part of the language. they're analogous to `Expression`s but they each come
with a type as well. the type has to be lazily evaluated, because EVERYTHING has a type, going on and on
infinitely without any base case... */
abstract class Term {
    abstract toString(): string;
    /** returns `true` if this is definitionally equal to `other` */
    abstract isDefEq(other: Term, scopes: Scopes): boolean;
    /** determines the type of this value */
    abstract type(vc: ValueContext): Term;
    /** evaluates this term as much as possible. by default it does nothing... */
    evaluate(vc: ValueContext): Term { return this; }
}

/** the universe type is special. it represents the "type of types". it turns out that it can't be its own
type, because that would cause Girard's paradox. however, since the universe level system is somewhat of its
own thing, I'll come back to it later. TODO: this. */
class Universe extends Term {
    /** TODO: make a better system to handle universe levels (universe level metavariables, etc etc) */
    constructor(public level = 0) { super(); }
    toString() { return "Type " + this.level; }
    isDefEq(other: Term) { return other instanceof Universe && this.level == other.level; }
    type() { return new Universe(this.level + 1); }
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
    get(id: symbol): Term | undefined {
        return this.map.get(id) ?? this.parent?.get(id);
    }
    extend(id: symbol, type: Term) {
        return new TypeContext(new Map([[id, type]]), this);
    }
}
/** the value context stores variables and their assigned values (if those are known). yes, I realize that it
looks exactly like `TypeContext`... trust me, they're different in some way, maybe. */
class ValueContext {
    constructor(public map: Map<symbol, Term> = new Map(), public parent?: ValueContext) {}
    get(id: symbol): Term | undefined {
        return this.map.get(id) ?? this.parent?.get(id);
    }
    extend(id: symbol, value: Term) {
        return new ValueContext(new Map([[id, value]]), this);
    }
}
/** the meta context stores metavariables' assigned values (if they have them). */
class MetaContext {
    /** TODO: deal with metavariables */
    constructor(public map: Map<symbol, Term> = new Map()) {}
}
/** all scopes combined into one! the ultimate scope! */
interface Scopes { tc: TypeContext; vc: ValueContext; mc: MetaContext; }

/** metavariables, probably the part of this that I've rewritten the most times. they're complicated!
metavariables hold the `Environment` in which they were defined, because they can only reference
those. wouldn't want something to go out of scope before it gets resolved... */
class Metavariable extends Term {
    /** TODO: does this need to store more than just the `TypeContext`? */
    constructor(public name: Name, public expectedType: Term, public localEnv: TypeContext) { super(); }
    toString() { return "?" + this.name.name; }
    isDefEq(other: Term) { return other instanceof Metavariable && this.name.id == other.name.id; }
    type() { return this.expectedType; }
}

/** regular variables. these are a little bit simpler than the meta kind. */
class Variable extends Term {
    constructor(public name: Name, public declaredType: Term) { super(); }
    toString() { return this.name.name; }
    isDefEq(other: Term) { return other instanceof Variable && this.name.id == other.name.id; }
    type(vc: ValueContext) { return this.declaredType.evaluate(vc); }
    evaluate(vc: ValueContext): Term { return vc.get(this.name.id)?.evaluate(vc) ?? this; }
}

/** closures hold an expression, its `ValueContext`, and the name of an argument waiting to be bound.
you can then call `apply` to bind the argument and resolve the term. closures can have whatever `compute`
you want, but usually it's something like `env => something.something(env)` */
class Closure {
    constructor(public binder: Name, public compute: (env: ValueContext) => Term, public ctx: ValueContext) {}
    toString() { return this.compute(this.ctx).toString(); }
    getEnv(argument: Term, baseCtx = this.ctx) {
        return baseCtx.extend(this.binder.id, argument);
    }
    apply(argument: Term, baseCtx = this.ctx) {
        return this.compute(this.getEnv(argument, baseCtx));
    }
}

/** an expression for referencing a variable. */
class IdExpr extends Expression {
    constructor(public variable: Name) { super(); }
    toString() { return this.variable.name; }
    check(scopes: Scopes) {
        const t = scopes.tc.get(this.variable.id);
        if(t == undefined) throw new Error(`Dereferencing ${this.variable.name} failed`);
        return new Variable(this.variable, t);
    }
}

/** dependent function types. they're functions where the output type depends on the input term... */
class PiType extends Term {
    /** a helper function to determine which universe level this should have (it should be the maximum of
    the input universe levels) */
    protected universeSort(vc: ValueContext): Universe {
        const domain = this.inType.evaluate(vc), domainSort = domain.type(vc);
        if(!(domainSort instanceof Universe)) throw new Error(`Expected function domain to be a type, but it was ${domain.toString()}`);
        // compute the domain using a dummy variable
        const fresh = new Variable(new Name(`_${this.binder.name}`), domain);
        // "codomain"... fancy word that literally just means the function body
        const codomain = this.outType.apply(fresh, vc), env = this.outType.getEnv(fresh, vc);
        const evaluatedCodomain = codomain.evaluate(env), codomainSort = evaluatedCodomain.type(env);
        if(!(codomainSort instanceof Universe)) throw new Error(`Expected function codomain to be a type, but it was ${evaluatedCodomain.toString()}`);
        return new Universe( Math.max(domainSort.level, codomainSort.level));
    }
    constructor(public binder: Name, public inType: Term, public outType: Closure) { super(); }
    toString() { return `(${this.binder.name} : ${this.inType.toString()}) -> ${this.outType.toString()}`; }
    isDefEq(other: Term, scopes: Scopes) {
        if(!(other instanceof PiType)) return false;
        if(!this.inType.isDefEq(other.inType, scopes)) return false;
        // that was the easy part, now we have to check their codomains
        // with a :sparkles: fresh new variable!
        const fresh = new Variable(new Name("_"), this.inType);
        return this.outType.apply(fresh).isDefEq(other.outType.apply(fresh), scopes);
    }
    /** use that function I defined earlier */
    type(vc: ValueContext) { return this.universeSort(vc); }
    evaluate(vc: ValueContext) {
        return new ClosedPiType(this.binder, this.inType.evaluate(vc), new Closure(
            this.binder, env => this.outType.compute(env), vc
        ), vc);
    }
}
/** ...and once they're `evaluate`d, they capture their context... */
class ClosedPiType extends PiType {
    constructor(binder: Name, inType: Term, outType: Closure, public myCtx: ValueContext) {
        super(binder, inType, outType);
    }
    type() { return this.universeSort(this.myCtx); }
}
/** ...and this is the expression that constructs it. */
class PiTypeExpr extends Expression {
    constructor(public binder: Name, public inType: Expression, public outType: Expression) { super(); }
    toString() { return `(${this.binder.name} : ${this.inType.toString()}) -> ${this.outType.toString()}`; }
    check(scopes: Scopes) {
        // TODO: see if this can be refactored to reuse `universeSort`
        const inType = this.inType.check(scopes);
        if(!(inType.type(scopes.vc) instanceof Universe)) {
            throw new Error(`Expected input to be a type, but it was ${inType.toString()}`);
        }
        // make the binder available while checking the output type
        const tc2 = scopes.tc.extend(this.binder.id, inType);
        const scopes2 = {...scopes, tc: tc2};
        // check that the output is also a type...
        const outType = this.outType.check(scopes2);
        // yes I'm inconsistent with how I name these dummy variables. who's going to see it anyway?
        const fresh = new Variable(new Name(`_${this.binder.name}`), inType.evaluate(scopes.vc));
        const env = scopes.vc.extend(this.binder.id, fresh);
        const evaluatedOutType = outType.evaluate(env), outSort = evaluatedOutType.type(env);
        if(!(outSort instanceof Universe)) {
            throw new Error(`Expected output to be a type, but it was ${evaluatedOutType.toString()}`);
        }
        return new PiType(this.binder, inType.evaluate(scopes.vc), new Closure(
            this.binder, env => outType.evaluate(env), scopes.vc
        ));
    }
}

/** dependent functions */
class Pi extends Term {
    constructor(public binder: Name, public inType: Term, public body: Term) { super(); }
    toString() { return `(${this.binder.name} : ${this.inType.toString()}) => { ${this.body.toString()} }`; }
    isDefEq(other: Term, scopes: Scopes) { return false; /* TODO */ }
    type(vc: ValueContext) {
        return new ClosedPiType(this.binder, this.inType.evaluate(vc), new Closure(
            this.binder, env => this.body.type(env), vc
        ), vc);
    }
    evaluate(vc: ValueContext) { return new ClosedPi(this.binder, this.inType.evaluate(vc), this.body, vc); }
}
/** a version of `Pi` that has captured the context given to it from `evaluate` */
class ClosedPi extends Term {
    constructor(public binder: Name, public inType: Term, public body: Term, public myCtx: ValueContext) { super(); }
    toString() { return `(${this.binder.name} : ${this.inType.toString()}) => { ${this.body.toString()} }`; }
    isDefEq(other: Term, scopes: Scopes) { return false; /* TODO */ }
    type() {
        return new ClosedPiType(this.binder, this.inType, new Closure(
            this.binder, env => this.body.type(env), this.myCtx
        ), this.myCtx);
    }
    /** constructs a `Closure` by binding this function's argument */
    closure() { return new Closure(this.binder, env => this.body.evaluate(env), this.myCtx); }
}

/** an `Expression` that constructs a dependent function */
class PiExpr extends Expression {
    /** for now, the input type must be explicitly specified. TODO: add inference via metavariables */
    constructor(public binder: Name, public inType: Expression, public body: Expression) { super(); }
    toString() { return `(${this.binder.name} : ${this.inType.toString()}) => { ${this.body.toString()} }`; }
    check(scopes: Scopes) {
        const inType = this.inType.check(scopes);
        if(!(inType.type(scopes.vc) instanceof Universe)) {
            throw new Error(`Expected input type to be a type, but it was ${inType.toString()}`);
        }
        const tc2 = scopes.tc.extend(this.binder.id, inType);
        const scopes2 = {...scopes, tc: tc2};
        const body = this.body.check(scopes2);
        return new Pi(this.binder, inType, body);
    }
}

/** call a function on an argument and return the result */
class Call extends Term {
    constructor(public func: Term, public arg: Term) { super(); }
    toString() { return `(${this.func}) (${this.arg})`; }
    isDefEq(other: Term) { return false; /* TODO */ }
    type(vc: ValueContext) {
        const functionType = this.func.type(vc);
        if(!(functionType instanceof PiType)) throw new Error(`Expected to call a function, but it was ${this.func.toString()}`);
        return functionType.outType.apply(this.arg.evaluate(vc));
    }
    evaluate(vc: ValueContext): Term {
        const func = this.func.evaluate(vc);
        const arg = this.arg.evaluate(vc);
        if(func instanceof ClosedPi) return func.closure().apply(arg);
        else return new Call(func, arg);
    }
}
class CallExpr extends Expression {
    constructor(public func: Expression, public arg: Expression) { super(); }
    toString() { return `(${this.func.toString()}) (${this.arg.toString()})`; }
    check(scopes: Scopes) {
        const func = this.func.check(scopes), arg = this.arg.check(scopes);
        const ftype = func.type(scopes.vc), atype = arg.type(scopes.vc);
        if(!(ftype instanceof ClosedPiType)) throw new Error(`Expected to call a function, but it was ${func.toString()}`);
        if(!atype.isDefEq(ftype.inType, scopes)) throw new Error(`Supplied type (${atype.toString()}) does not match required type (${ftype.inType.toString()})`);
        return new Call(func, arg);
    }
}

// basics
const scopes = {tc: new TypeContext(), vc: new ValueContext(), mc: new MetaContext()};
const x = new Name("x");
const identity = new PiExpr(x, new UniverseExpr(1), new IdExpr(x));
console.log(identity.toString());
console.log(identity.check(scopes).type(scopes.vc).toString());
const callIdentity = new CallExpr(identity, new UniverseExpr());
console.log(callIdentity.toString());
console.log(callIdentity.check(scopes).type(scopes.vc).toString());

// testing a nested function
const A = new Name("A"), a = new Name("a");
const polymorphic = new PiExpr(A, new UniverseExpr(1), new PiExpr(a, new IdExpr(A), new IdExpr(a)));
console.log(polymorphic.toString());
console.log(polymorphic.check(scopes).type(scopes.vc).toString());
const callPolymorphic = new CallExpr(polymorphic, new UniverseExpr());
console.log(callPolymorphic.toString());
console.log(callPolymorphic.check(scopes).type(scopes.vc).toString());
console.log(callPolymorphic.check(scopes).evaluate(scopes.vc).toString());

// testing a nested function, part 2
const Nat = new Name("Nat"), zero = new Name("zero");
const scopesWithNat = {...scopes, tc: scopes.tc.extend(Nat.id, new Universe(0))};
const scopesWithZero = {...scopesWithNat, tc: scopesWithNat.tc.extend(zero.id, new IdExpr(Nat).check(scopesWithNat))};
const result = callPolymorphic.check(scopes).evaluate(scopes.vc);
console.log(result instanceof ClosedPi);
console.log(result.type(scopes.vc).toString());
const unrelatedEnv = scopes.vc.extend(A.id, new Universe(1));
console.log(result.type(unrelatedEnv).toString());
const callTwice = new CallExpr(callPolymorphic, new IdExpr(Nat));
console.log(callTwice.toString());
console.log(callTwice.check(scopesWithNat).type(scopesWithNat.vc).toString());
console.log(callTwice.check(scopesWithNat).evaluate(scopesWithNat.vc).toString());
const natToNat = new PiTypeExpr(x, new IdExpr(Nat), new IdExpr(Nat));

// functions that take functions... in complex ways
const f = new Name("f");
const complicatedFunction = new PiExpr(f, natToNat, new PiExpr(
    x, new IdExpr(Nat), new CallExpr(new IdExpr(f), new IdExpr(x))
));
console.log(complicatedFunction.toString());
console.log(complicatedFunction.check(scopesWithNat).type(scopesWithNat.vc).toString());
const y = new Name("y");
const identityNat = new PiExpr(y, new IdExpr(Nat), new IdExpr(y));
const test = new CallExpr(complicatedFunction, identityNat);
console.log(test.toString());
console.log(test.check(scopesWithNat).type(scopesWithNat.vc).toString());
const applyIdentity = new CallExpr(new CallExpr(complicatedFunction, identityNat), new IdExpr(zero));
const checked = applyIdentity.check(scopesWithZero);
console.log(checked.type(scopesWithZero.vc).toString());
console.log(checked.evaluate(scopesWithZero.vc).toString());

// testing refinement on explicit types
const dependentFunctionType = new PiTypeExpr(x, new IdExpr(A), new IdExpr(A));
const acceptFunction = new PiExpr(A, new UniverseExpr(0), new PiExpr(f, dependentFunctionType, new IdExpr(f)));
const acceptNat = new CallExpr(acceptFunction, new IdExpr(Nat));
const checkedAcceptNat = acceptNat.check(scopesWithNat);
console.log(checkedAcceptNat.type(scopesWithNat.vc).toString()); // error
const passIdentity = new CallExpr(acceptNat, identityNat);
const checkedPassIdentity = passIdentity.check(scopesWithNat);
console.log(checkedPassIdentity.type(scopesWithNat.vc).toString()); // error
console.log(checkedPassIdentity.evaluate(scopesWithNat.vc).toString());

// it's getting complicated...
const testType = new PiTypeExpr(new Name("x"), new UniverseExpr(0), new UniverseExpr(0));
const checked2 = testType.check(scopes);
console.log(checked2.type(scopes.vc).toString());
const testDependent = new PiTypeExpr(A, new UniverseExpr(1), new PiTypeExpr(x, new IdExpr(A), new IdExpr(A)));
console.log(testDependent.check(scopes).type(scopes.vc).toString());
