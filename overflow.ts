console.info(`Welcome to Overflow//Restructured\nCurrent version: 1.2.0`);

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
    /** evaluates this term. this may be non-pure. by default it does nothing... */
    evaluate(vc: ValueContext): Term { return this; }
    /** turns this term into "weak head normal form", basically `evaluate` but it does a little more work */
    whnf(vc: ValueContext, resolving = new Set<symbol>()) { return this.evaluate(vc); }
    /** "normalizes" this term. this does even more work than `whnf`. you might be wondering what
    all of these different normalization levels are for... they're going to be useful when metavariables
    and things like that get involved */
    normalize(vc: ValueContext) { return this.whnf(vc); }
}

/** the universe type is special. it represents the "type of types". it turns out that it can't be its own
type, because that would cause Girard's paradox. however, since the universe level system is somewhat of its
own thing, I'll come back to it later. TODO: this. */
class Universe extends Term {
    /** TODO: make a better system to handle universe levels (universe level metavariables, etc etc) */
    constructor(public level = 0) { super(); }
    toString() { return "Type " + this.level; }
    isDefEq(other: Term, scopes: Scopes) {
        const left = this.whnf(scopes.vc), right = other.whnf(scopes.vc);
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
    isDefEq(other: Term, scopes: Scopes) {
        const left = this.whnf(scopes.vc), right = other.whnf(scopes.vc);
        if(left instanceof Variable && right instanceof Variable) {
            return left.name.id == right.name.id;
        }
        else if(left instanceof Variable || right instanceof Variable) {
            return false; // if one is a variable, and the other isn't, then they're not `defEq`
        }
        // the variables both evaluated into non-variable things, so let's check those
        return left.isDefEq(right, scopes);
    }
    type(vc: ValueContext) { return this.declaredType.evaluate(vc); }
    evaluate(vc: ValueContext): Term { return vc.get(this.name.id) ?? this; }
    /** add this variable and its types to the scope list */
    addTo(scopes: Scopes): Scopes {
        return {
            ...scopes,
            tc: scopes.tc.extend(this.name.id, this.declaredType),
            vc: scopes.vc.extend(this.name.id, this)
        };
    }
    whnf(vc: ValueContext, resolving = new Set<symbol>()): Term {
        const value = this.evaluate(vc);
        if(value instanceof Variable && value.name.id == this.name.id) return value; // evaluation made no progress
        // detect indirect cycles by keeping track of a `resolving` set
        else if(resolving.has(this.name.id)) {
            throw new Error(`Cyclic variable assignment involving ${this.name.name}`);
        }
        const nextResolving = new Set(resolving);
        nextResolving.add(this.name.id);
        return value.whnf(vc, nextResolving);
    }
    normalize(vc: ValueContext): Term {
        const head = this.whnf(vc);
        // once again, if no progress could be made, then this variable is neutral and cannot be resolved further
        if(head instanceof Variable && head.name.id == this.name.id) return head;
        else return head.normalize(vc);
    }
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
    /** add a variable to the context, then apply this closure on it */
    onVariable(neutral: Variable) {
        const baseCtx = this.ctx.extend(neutral.name.id, neutral);
        return this.apply(neutral, baseCtx);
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
        const env = this.outType.getEnv(fresh, vc), codomain = this.outType.compute(env);
        const evaluatedCodomain = codomain.evaluate(env), codomainSort = evaluatedCodomain.type(env);
        if(!(codomainSort instanceof Universe)) throw new Error(`Expected function codomain to be a type, but it was ${evaluatedCodomain.toString()}`);
        return new Universe( Math.max(domainSort.level, codomainSort.level));
    }
    constructor(public binder: Name, public inType: Term, public outType: Closure) { super(); }
    toString() { return `(${this.binder.name} : ${this.inType.toString()}) -> ${this.outType.toString()}`; }
    isDefEq(other: Term, scopes: Scopes) {
        const left = this.whnf(scopes.vc), right = other.whnf(scopes.vc);
        if(!(left instanceof PiType && right instanceof PiType)) return false;
        else if(!left.inType.isDefEq(right.inType, scopes)) return false;
        // create one fresh new variable and check it in both domains
        const fresh = new Variable(new Name(`_${left.binder.name}`), left.inType);
        const scopes2 = fresh.addTo(scopes);
        // instantiate both codomain closures with the same variable
        const leftCodomain = left.outType.onVariable(fresh), rightCodomain = right.outType.onVariable(fresh);
        return leftCodomain.isDefEq(rightCodomain, scopes2);
    }
    /** use that function I defined earlier */
    type(vc: ValueContext) { return this.universeSort(vc); }
    evaluate(vc: ValueContext) {
        return new ClosedPiType(this.binder, this.inType.evaluate(vc), new Closure(
            this.binder, env => this.outType.compute(env), vc
        ), vc);
    }
    normalize(): Term {
        const baseCtx = this.outType.ctx;
        const normalizedInput = this.inType.normalize(baseCtx);
        const normalizedOutput = new Closure(
            this.binder,
            env => this.outType.compute(env).normalize(env),
            baseCtx
        );
        return new PiType(this.binder, normalizedInput, normalizedOutput);
    }
}
/** ...and once they're `evaluate`d, they capture their context... */
class ClosedPiType extends PiType {
    constructor(binder: Name, inType: Term, outType: Closure, public myCtx: ValueContext) {
        super(binder, inType, outType);
    }
    type() { return this.universeSort(this.myCtx); }
    evaluate() { return this; /* avoid using `PiType`'s version */}
    normalize() {
        // more or less equivalent to the base class, this one just makes a `ClosedPiType` at the end instead
        const baseCtx = this.myCtx;
        const normalizedInput = this.inType.normalize(baseCtx);
        const normalizedOutput = new Closure(
            this.binder,
            env => this.outType.compute(env).normalize(env),
            baseCtx
        );
        return new ClosedPiType(this.binder, normalizedInput, normalizedOutput, baseCtx);
    }
}
/** ...and this is the expression that constructs it. */
class PiTypeExpr extends Expression {
    constructor(public binder: Name, public inType: Expression, public outType: Expression) { super(); }
    toString() { return `(${this.binder.name} : ${this.inType.toString()}) -> ${this.outType.toString()}`; }
    check(scopes: Scopes) {
        // minor TODO: see if this can be refactored to reuse `universeSort`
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
    isDefEq(other: Term, scopes: Scopes) {
        const left = this.whnf(scopes.vc), right = other.whnf(scopes.vc);
        if(!(left instanceof Pi && right instanceof Pi)) return false;
        else if(!left.inType.isDefEq(right.inType, scopes)) return false;
        const fresh = new Variable(new Name(`_${left.binder.name}`), left.inType);
        const scopes2 = fresh.addTo(scopes);
        const leftClosure = left.closure(scopes.vc), rightClosure = right.closure(scopes.vc);
        const leftBody = leftClosure.onVariable(fresh), rightBody = rightClosure.onVariable(fresh);
        return leftBody.isDefEq(rightBody, scopes2);
    }
    type(vc: ValueContext) {
        return new ClosedPiType(this.binder, this.inType.evaluate(vc), new Closure(
            this.binder, env => this.body.type(env), vc
        ), vc);
    }
    /** constructs a closure, usually as a fallback for `ClosedPi.closure` */
    closure(fallbackCtx: ValueContext) {
        return new Closure(this.binder, env => this.body.evaluate(env), fallbackCtx);
    }
    evaluate(vc: ValueContext) { return new ClosedPi(this.binder, this.inType.evaluate(vc), this.body, vc); }
    normalize(vc: ValueContext) {
        const baseCtx = vc;
        const normalizedInput = this.inType.normalize(baseCtx);
        const neutral = new Variable(this.binder, normalizedInput);
        const normalizedBody = this.body.normalize(baseCtx.extend(this.binder.id, neutral));
        // unlike `evaluate`, this will not close the `Pi`
        return new Pi(this.binder, normalizedInput, normalizedBody);
    }
}
/** a version of `Pi` that has captured the context given to it from `evaluate` */
class ClosedPi extends Pi {
    constructor(public binder: Name, public inType: Term, public body: Term, public myCtx: ValueContext) { super(binder, inType, body); }
    toString() { return `(${this.binder.name} : ${this.inType.toString()}) => { ${this.body.toString()} }`; }
    type() {
        return new ClosedPiType(this.binder, this.inType, new Closure(
            this.binder, env => this.body.type(env), this.myCtx
        ), this.myCtx);
    }
    /** constructs a `Closure` by binding this function's argument */
    closure() { return new Closure(this.binder, env => this.body.evaluate(env), this.myCtx); }
    evaluate() { return this; /* avoid using `Pi`'s version */ }
    normalize() {
        // similar to `Pi`'s version, but using this object's own context
        const baseCtx = this.myCtx;
        const normalizedInput = this.inType.normalize(baseCtx);
        const neutral = new Variable(this.binder, normalizedInput);
        const normalizedBody = this.body.normalize(baseCtx.extend(this.binder.id, neutral));
        return new ClosedPi(this.binder, normalizedInput, normalizedBody, baseCtx);
    }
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
    isDefEq(other: Term, scopes: Scopes) {
        const left = this.whnf(scopes.vc), right = other.whnf(scopes.vc);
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
    type(vc: ValueContext) {
        const functionType = this.func.type(vc);
        if(!(functionType instanceof PiType)) throw new Error(`Expected to call a function, but it was ${this.func.toString()}`);
        return functionType.outType.apply(this.arg.evaluate(vc));
    }
    evaluate(vc: ValueContext) {
        const func = this.func.evaluate(vc);
        const arg = this.arg.evaluate(vc);
        if(func instanceof ClosedPi) return func.closure().apply(arg);
        else return new Call(func, arg);
    }
    whnf(vc: ValueContext): Term {
        const func = this.func.whnf(vc);
        if(func instanceof ClosedPi) {
            // yay, reduce it!
            const arg = this.arg.evaluate(vc), closure = func.closure(), env = closure.getEnv(arg);
            return closure.compute(env).whnf(env);
        }
        return new Call(func, this.arg);
    }
    normalize(vc: ValueContext) {
        // same as `whnf`, except that if I can't beta-reduce, I will normalize the function and argument instead
        const func = this.func.whnf(vc);
        if(func instanceof ClosedPi) return this.whnf(vc);
        return new Call(func.normalize(vc), this.arg.normalize(vc));
    }
}
class CallExpr extends Expression {
    constructor(public func: Expression, public arg: Expression) { super(); }
    toString() { return `(${this.func.toString()}) (${this.arg.toString()})`; }
    check(scopes: Scopes) {
        const func = this.func.check(scopes), arg = this.arg.check(scopes);
        const ftype = func.type(scopes.vc), atype = arg.type(scopes.vc);
        if(!(ftype instanceof PiType)) throw new Error(`Expected to call a function, but it was ${func.toString()}`);
        if(!atype.isDefEq(ftype.inType, scopes)) throw new Error(`Supplied type (${atype.toString()}) does not match required type (${ftype.inType.toString()})`);
        return new Call(func, arg);
    }
}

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
const outerValue = polymorphicIdentity.evaluate(scopes.vc);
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

const capturedFunction = nestedFunction1.evaluate(scopes.vc);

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
        const once = term.whnf(testScopes.vc), twice = once.whnf(testScopes.vc);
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
    test("ClosedPi preserves its original captured environment", evaluatedFunction.myCtx == originalVC);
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
    test("ClosedPiType preserves its original captured environment", evaluatedFunctionType.myCtx == originalVC);
    const probe = new Variable(new Name("probe"), new Universe(0));
    const codomain = evaluatedFunctionType.outType.apply(probe);
    test("ClosedPiType codomain uses the original captured environment", codomain instanceof Variable && codomain.name.id == capturedC.variable.name.id);
}


/** helper function for checking if a term is 'beta-normal'. basically, false if `normalize` would do anything */
function isBetaNormal(term: Term, vc: ValueContext): boolean {
    if(term instanceof Universe) return true;
    else if(term instanceof Variable) {
        const head = term.whnf(vc);
        if(head instanceof Variable && head.name.id == term.name.id) return true;
        else return isBetaNormal(head, vc);
    } else if(term instanceof Call) {
        const func = term.func.whnf(vc);
        if(func instanceof ClosedPi) return false;
        return isBetaNormal(term.func, vc) && isBetaNormal(term.arg, vc);
    } else if(term instanceof ClosedPiType) {
        const baseCtx = term.myCtx;
        const neutral = new Variable(term.binder, term.inType);
        const env = term.outType.getEnv(neutral, baseCtx), codomain = term.outType.compute(env);
        return isBetaNormal(term.inType, baseCtx) && isBetaNormal(codomain, env);
    } else if(term instanceof PiType) {
        const baseCtx = term.outType.ctx;
        const neutral = new Variable(term.binder, term.inType);
        const env = term.outType.getEnv(neutral, baseCtx), codomain = term.outType.compute(env);
        return isBetaNormal(term.inType, baseCtx) && isBetaNormal(codomain, env);
    } else if(term instanceof ClosedPi) {
        const baseCtx = term.myCtx;
        const neutral = new Variable(term.binder, term.inType);
        const bodyCtx = baseCtx.extend(term.binder.id, neutral);
        return isBetaNormal(term.inType, baseCtx) && isBetaNormal(term.body, bodyCtx);
    } else if(term instanceof Pi) {
        const neutral = new Variable(term.binder, term.inType);
        const bodyCtx = vc.extend(term.binder.id, neutral);
        return isBetaNormal(term.inType, vc) && isBetaNormal(term.body, bodyCtx);
    }
    return true;
}
function normalizeAndCheck(description: string, input: Term, expected: Term, testScopes: Scopes, vc: ValueContext = testScopes.vc) {
    try {
        const result = input.normalize(vc);
        test(
            description,
            isBetaNormal(result, vc) && result.isDefEq(expected, testScopes) && expected.isDefEq(result, testScopes)
        );
        return result;
    } catch (e) {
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

// ---------------------------------------------------------
// 3. Beta-reduction inside a neutral application's argument
// ---------------------------------------------------------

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

const expectedIdentityX = new Name("x");

const expectedIdentity = new PiExpr(
    expectedIdentityX,
    new UniverseExpr(0),
    new IdExpr(expectedIdentityX)
).check(scopes);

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
const normalizedDependentType = dependentType.normalize();
test(
    "dependent codomain normalizes when instantiated",
    () => {
        if(!(normalizedDependentType instanceof PiType)) return false;
        const probe = new Variable(new Name("probe"), new Universe(0));
        const codomain = normalizedDependentType.outType.apply(probe);
        return codomain instanceof Variable && codomain.name.id == probe.name.id && isBetaNormal(normalizedDependentType, scopes.vc);
    }
);

const domainA = new Name("A"), domainX = new Name("x");
const reducibleDomain = new CallExpr(
    new PiExpr(domainA, new UniverseExpr(1), new IdExpr(domainA)),
    new UniverseExpr(0)
);
const functionWithReducibleDomain = new PiExpr(domainX, reducibleDomain, new IdExpr(domainX)).check(scopes);
const normalizedDomainFunction = functionWithReducibleDomain.normalize(scopes.vc);
test(
    "function input types are normalized",
    () => normalizedDomainFunction instanceof Pi &&
        normalizedDomainFunction.inType instanceof Universe &&
        normalizedDomainFunction.inType.level == 0 &&
        isBetaNormal(normalizedDomainFunction, scopes.vc)
);
test(
    "normalizing an already normalized term changes nothing",
    () => {
        if(!normalizedNested) return false;
        const once = normalizedNested.normalize(scopes.vc);
        const twice = once.normalize(scopes.vc);
        return isBetaNormal(once, scopes.vc) &&
            isBetaNormal(twice, scopes.vc) &&
            once.isDefEq(twice, scopes) &&
            twice.isDefEq(once, scopes);
    }
);

const bBinding = bindNew(aScopes, new Name("b"), new Universe(0));
test(
    "normalizing nested functions preserves captured arguments",
    () => {
        if(!normalizedNested) return false;
        const closedOuter = normalizedNested.evaluate(bBinding.scopes.vc);
        if(!(closedOuter instanceof ClosedPi)) return false;
        const inner = closedOuter.closure().apply(aVariable);
        if(!(inner instanceof ClosedPi)) return false;
        const result = inner.closure().apply(bBinding.variable);
        return result instanceof Variable && result.name.id == aVariable.name.id;
    }
);
