console.info(`Welcome to Overflow//Recompiled\nCurrent version: 2.0.0 (Rebuilt.Alpha)`);

/** names. every name stores a string (for me to read) and a symbol (for programs to read) */
class Name {
    constructor(public name: string, public id: symbol) {}
    toString() { return this.name; }
}

/** expressions, the fundamental unit of programs.
an `Expression` is a raw piece of syntax without much meaning on its own.
even a meaningless statement like "f(2 + apple)" is still an `Expression`,
just not a very useful one, and one that is likely to not type-check properly.
conventionally, the only parameters that an `Expression`'s constructor should take
are `string`s and other `Expression`s. */
abstract class Expression {
    abstract toString(): string;
    // expressions can be evaluated to produce a `Value`...
    abstract eval(env: Environment): Value;
    // ... or they can be type-checked to produce... a different `Value`.
    abstract check(ctx: Context): Value;
}

/** values, the OTHER fundamental unit of programs.
a `Value` is an e-VALU-ated thing. some kind of object. something with a type.
actually types are also values, and their types are also values, and on and on to infinity
which is why the `type()` function here is lazy */
abstract class Value {
    constructor(public type: () => Value) {}
    abstract toString(): string;
}

/** terms, the... slightly less fundamental unit of programs. they're still important.
a `Term` is simply an `Expression` whose type has been determined.
it is constructed from an `Expression` and an appropriate `Context` in which to check its type.
a `Term` can ONLY be created if there is sufficient context to determine its type */
class Term {
    type: Value;
    constructor(public expr: Expression, public ctx = new Context()) {
        this.type = expr.check(ctx);
    }
    toString() { return `${this.expr.toString()} : ${this.type.toString()}`; }
}

/** while all the classes above keep track of the actual content of a program,
scopes keep track of the context and state.
there are multiple kinds of scopes, each with their own uses. */
abstract class Scope<T> {
    // all scopes keep track of a mapping from `Name`s to... well, whatever it is they keep track of
    constructor(public bindings: Map<Name, T> = new Map(), public parent?: Scope<T>) {}
    // they share some fundamental operations, too.
    tryGet(desire: symbol): T | undefined {
        const direct = this.bindings.keys().find(n => n.id == desire);
        if(direct) return this.bindings.get(direct);
        else if(this.parent) return this.parent.tryGet(desire);
        else return undefined;
    }
    get(desire: symbol) {
        const tg = this.tryGet(desire);
        if(tg) return tg;
        else throw new Error(`Could not find ${desire.description} in scope`);
    }
}
/** the `Environment` is a `Scope` of `Value`s.
it is used during evaluation to keep track of the values that variables are bound to. */
class Environment extends Scope<Value> {
}
/** the `Context` is a `Scope` of `Value`s and sometimes `Expression`s.
it is used during type-checking to keep track of the types of each variable in the environment.
the `Expression` part is omitted if there is not a relevant `Expression` to store alongside the `Value` */
interface Declaration { type: Value; expr?: Expression; }
class Context extends Scope<Declaration> {
}

// ok, to sum up... let's say we have some code: "let f = (x: number) => x + 2"
// "x", "2", "x + 2", "number", and the whole thing are all expressions
// "number" is a value
// "x", the other "x", and "f" are all names
// the parameter "x" will go into a context when it is being type-checked
// and "f" will go into an environment when evaluated
// pretty nifty, huh?

// ok, let's create our first type!! types always extend `Value`
/** this is the type of types.
this should hopefully make it clear why the `type` field has to be lazy... */
class UniverseType extends Value {
    constructor(public universeLevel = 0) {
        super(() => new UniverseType(universeLevel + 1));
    }
    toString() { return "Type" + (this.universeLevel >= 1 ? " " + this.universeLevel : ""); }
}
// let's also create our first `Expression`
// this one is kinda unique since its parameter is a direct `Value`
// this is how `Value`s can be inserted into `Expression`s
class Literal extends Expression {
    constructor(public value: Value) { super(); }
    toString() { return "L:" + this.value.toString(); }
    eval(env: Environment) { return this.value; }
    check(ctx: Context) { return this.value.type(); }
}

// we can try evaluating this expression to see what we get
// it's nothing too interesting...
console.log(new Term(new Literal(new UniverseType())).toString());

// the next order of business is working with `Scope`s!
/** creates a new `Scope` to hold the given binding, then runs another expression inside it.
right now, it cannot be used to create recursive definitions. */
class With extends Expression {
    name: Name;
    constructor(name: symbol, public value: Expression, public then: Expression) { super();
        this.name = new Name(name.description!, name);
    }
    toString() { return `with ${this.name.name} = ${this.value.toString()} { ${this.then.toString()} }`; }
    eval(env: Environment) {
        // really simple, just evaluates its contained expression in a slightly modified environment
        return this.then.eval(new Environment(new Map(
            [[this.name, this.value.eval(env)]]
        ), env));
    }
    check(ctx: Context) {
        return this.then.check(new Context(new Map(
            // we DO have an appropriate `Expression` this time, yay
            [[this.name, {type: this.value.check(ctx), expr: this.value}]]
        ), ctx));
    }
}

/** `Identifier` is the dual of `With`. it retrieves a variable from the environment. */
class Identifier extends Expression {
    constructor(public sym: symbol) { super(); }
    toString() { return this.sym.description || "*"; }
    eval(env: Environment) {
        return env.get(this.sym);
    }
    check(ctx: Context) {
        return ctx.get(this.sym).type;
    }
}

// let's try defining a variable and then getting it back
console.log(new Term((x => new With(x, new Literal(new UniverseType(7)), new Identifier(x)))(Symbol("x"))).toString());
