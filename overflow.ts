console.info(`Welcome to Overflow//Restructured\nCurrent version: 1.0.0`);

/** names. every name stores a string (for me to read) and a symbol (for programs to read).
the symbols are useful when I want to avoid accidentally using a value more than once. */
class Name {
    constructor(public name: string, public id: symbol = Symbol(name)) {}
    toString() { return this.name; }
}

/** expressions, one of the fundamental parts of the language. this is the part that is directly written. */
abstract class Expression {
    abstract toString(): string;
    abstract children: Expression[];
    /** an expression can be `check`ed, which determines its type and turns it into a `Term`, or throws an error
    if its type cannot be generated (due to a type error). */
    abstract check(): Term;
}
/** terms, one of the fundamental part of the language. they're analogous to `Expression`s but they each come
with a type as well. the type has to be lazily evaluated, because EVERYTHING has a type, going on and on
infinitely without any base case... */
abstract class Term {
    abstract toString(): string;
    /** does not include `this.type()`, which also needs to be checked during traversal */
    abstract children: Term[];
    constructor(public type: () => Term) {}
}

/** the universe type is special. it represents the "type of types". it turns out that it can't be its own
type, because that would cause Girard's paradox. however, since the universe level system is somewhat of its
own thing, I'll come back to it later. TODO: this. */
class Universe extends Term {
    children = [];
    constructor() { super(() => new Universe()); }
    toString() { return "Type"; }
}

/** the environment stores variables and their assigned values. */
class Environment {
    /** returns the `Term` represented by a variable */
    map: Map<symbol, Term> = new Map();
}

/** the meta context stores metavariables' assigned values (if they have them). */
class MetaContext {
    /** returns the `Term` represented by a metavariable (unsolved ones aren't recorded in this `Map`) */
    map: Map<symbol, Term> = new Map();
}

/** metavariables, probably the part of this that I've rewritten the most times. they're complicated!
metavariables hold the `Environment` in which they were defined, because they can only reference
those. wouldn't want something to go out of scope before it gets resolved... */
class Metavariable extends Term {
    children: Term[];
    constructor(public name: Name, public expectedType: Term, public localEnv: Environment) {
        super(() => expectedType);
        this.children = localEnv.map.values().toArray();
    }
    toString() { return "?" + this.name.name; }
}
