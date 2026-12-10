console.info(`Welcome to Overflow//Recompiled\nCurrent version: 2.0.1 (Rebuilt.Alpha)`);

/** names. every name stores a string (for me to read) and a symbol (for programs to read) */
class Name {
    constructor(public name: string, public id: symbol = Symbol(name)) {}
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
    /** an `Expression` can be `check`ed, turning it into a `Term` */
    abstract check(s: Scopes): Term;
}

/** values, the OTHER fundamental unit of programs.
a `Value` is an e-VALU-ated thing. some kind of object. something with a type.
actually types are also values, and their types are also values, and on and on to infinity
which is why the `type()` function here is lazy */
abstract class Value {
    constructor(public type: () => Value) {}
    abstract toString(): string;
    /** a notion of being "the same value". to be defined by subclasses. */
    unifyTo(other: Value, meta: MetaContext) {
        return this == other;
    }
}

/** terms, the... slightly less fundamental unit of programs. they're still important.
a `Term` is simply an `Expression` whose type has been determined.
it is constructed from an `Expression` and an appropriate `Context` in which to check its type.
a `Term` can ONLY be created if there is sufficient context to determine its type */
abstract class Term {
    constructor(public type: Value) {}
    abstract toString(): string;
    /** once an `Expression` is elaborated into a `Term`, it can then be evaluated further
    this results in a `Value` */
    abstract eval(env: Environment): Value;
    /** display this thing's value and its type */
    display() { return this.toString() + " : " + this.type.toString(); }
}

/** while all the classes above keep track of the actual content of a program,
scopes keep track of the context and state.
there are multiple kinds of scopes, each with their own uses. */
abstract class Scope<T> {
    // all scopes keep track of a mapping from `Name`s to... well, whatever it is they keep track of
    constructor(public bindings: Map<symbol, T> = new Map(), public parent?: Scope<T>) {}
    // they share some fundamental operations, too.
    tryGet(desire: symbol): T | undefined {
        const direct = this.bindings.get(desire);
        if(direct) return direct;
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
    extend(sym: symbol, value: Value) {
        return new Environment(new Map([[sym, value]]), this);
    }
}
/** the `Context` is a `Scope` of `Value`s and sometimes `Definition`s.
it is used during type-checking to keep track of the types of each variable in the environment.
the `Definition` part is omitted if the variable does not have a proper "definition"... */
class Context extends Scope<Declaration> {
    extend(sym: symbol, declaration: Declaration) {
        return new Context(new Map([[sym, declaration]]), this);
    }
}
interface Declaration {
    type: Value;
    definition?: Definition;
}
/** a `Definition` can store the original expression used to define a variable.
it is omitted if this variable was not defined (e.g. if it is a parameter) */
interface Definition { expr: Expression; context: Context; }

/** the `MetaContext` is a map of `Metavariable`s. what the heck is a metavariable??
well, basically, when we don't yet know what type something should have, we can add it as
a metavariable. the `MetaContext` keeps track of the values we've inferred for the metavariables.
it's a separate thing because we might want to try multiple possible `MetaContexts` in the same
environment during elaboration.
*/
class MetaContext {
    private assignments = new Map<Metavariable, Value>();
    resolve(value: Value) {
        // repeatedly resolve the metavariable as much as possible
        const visited = new Set<Metavariable>();
        while(value instanceof Metavariable) {
            if(visited.has(value)) throw new Error(`Cyclic assignment involving ${value}`);
            visited.add(value);
            const assigned = this.assignments.get(value);
            if(assigned == undefined) return value;
            value = assigned;
        }
        return value;
    }
    assign(meta: Metavariable, value: Value) {
        // TODO: ensure that this is safe to do
        this.assignments.set(meta, value);
    }
    /** assert that two values are equal, and assign metavariables to make it so */
    unify(left: Value, right: Value) {
        left = this.resolve(left);
        right = this.resolve(right);
        if(left == right) return;
        // assign metavariables as needed
        if(left instanceof Metavariable) { this.assign(left, right); return; }
        if(right instanceof Metavariable) { this.assign(right, left); return; }
        // otherwise, simply confirm that the values are equal
        if(!left.unifyTo(right, this)) throw new Error(`Cannot unify ${left.toString()} with ${right.toString()}`);
    }
}
class Metavariable extends Value {
    constructor(public name: Name, public expectedType: Value, public creationContext: Context) { super(() => expectedType); }
    toString() { return this.name.name; }
}
/** a `Context` and `MetaContext` are used together during type-checking */
interface Scopes { ctx: Context; meta: MetaContext; }

// ok, to sum up... let's say we have some code: "let f = (x: number) => x + 2"
// "x", "2", "x + 2", "number", and the whole thing are all expressions
// "number" is a value... probably
// "x", the other "x", and "f" are all names
// the parameter "x" will become a metavariable and go into a context when it is being type-checked
// and "f" will go into an environment and then will turn into a value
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
/** this one is kinda unique since its parameter is a direct `Value`.
this is how `Value`s can be inserted into `Expression`s */
class Literal extends Expression {
    constructor(public value: Value) { super(); }
    toString() { return this.value.toString(); }
    check(_: Scopes) { return new TLiteral(this.value); }
}
/** the result of checking any `Expression` is a `Term`... */
class TLiteral extends Term {
    constructor(public value: Value) { super(value.type()); }
    toString() { return this.value.toString(); }
    eval(_: Environment) { return this.value; }
}

// we can try evaluating this expression to see what we get
// it's nothing too interesting...
console.log(
    new Literal(new UniverseType())
        .check({ctx: new Context(), meta: new MetaContext()})
        .display()
);

// the next order of business is working with `Scope`s!
/** creates a new `Scope` to hold the given binding, then runs another expression inside it.
right now, it cannot be used to create recursive definitions. */
class With extends Expression {
    constructor(public name: Name, public value: Expression, public then: Expression) { super(); }
    toString() { return `with ${this.name.name} = ${this.value.toString()}: { ${this.then.toString()} }`; }
    check(s: Scopes) {
        // first define the variable...
        const value = this.value.check(s);
        const ctx = s.ctx.extend(this.name.id, {
            type: value.type,
            definition: {expr: this.value, context: s.ctx},
        });
        // ...then evaluate the body
        const then = this.then.check({...s, ctx});
        return new TWith(this.name, value, then);
    }
}
class TWith extends Term {
    constructor(public name: Name, public value: Term, public then: Term) { super(then.type); }
    toString() { return `with ${this.name.name} = ${this.value.toString()}: { ${this.then.toString()} }`; }
    eval(env: Environment) {
        const variable = this.value.eval(env);
        return this.then.eval(env.extend(this.name.id, variable));
    }
}

/** `Identifier` is the dual of `With`. it retrieves a variable from the environment. */
class Identifier extends Expression {
    constructor(public name: Name) { super(); }
    toString() { return this.name.name || "_"; }
    check(s: Scopes) { return new TIdentifier(this.name, s.ctx.get(this.name.id).type); }
}
class TIdentifier extends Term {
    constructor(public name: Name, public type: Value) { super(type); }
    toString() { return this.name.name || "_"; }
    eval(env: Environment) { return env.get(this.name.id); }
}

// let's try defining a variable and then getting it back
console.log(
    (x => new With(x, new Literal(new UniverseType(7)), new Identifier(x)))(new Name("x"))
        .check({ctx: new Context(), meta: new MetaContext()})
        .display()
);
