// `Data` is just anything that can be stored in a variable
// for example, 1, "yes", (x: number) => x, new Foo(), Foo, etc... are all data
// and number, string, number => number, Foo, *, etc... are their types
abstract class Data {
    private readonly _data!: void; // this stops unwanted things from being counted as `Data`
    abstract toString(): string;
}
// sometimes there isn't a useful piece of data (for example if this is a placeholder)
class Mystery extends Data {
    constructor(public description = "mystery") { super(); }
    toString() { return "φ " + this.description; }
}

// a value with its corresponding type. appears as the result of a finished evaluation.
// types are also values.
abstract class Value {
    // the reason that the type of `getType` is `() => Value` and not just `Value`
    // is because eagerly evaluating it would cause an infinite loop (because EVERYTHING has a type)
    constructor(public data: Data, public getType: () => Value = () => new UniverseType()) {}
    toString(): string { return `${this.data.toString()}${this.getType().toString() == "Type" ? "" : " : " + this.getType().toString()}`; }
    assignableTo(other: Value) { return this == other; }
    assignableFrom(other: Value) { return this == other; }
    coercesTo(other: Value) { return this.assignableTo(other) || other.assignableFrom(this); }
}
// this one is pretty special. it represents something that I don't know yet
// once I figure it out, it can be mutated to show its computed type to everyone
class Unknown extends Value {
    public binding?: Value;
    constructor(public name: symbol) { super(new Mystery(name.description!)); }
    toString() {
        return this.binding?.toString() ?? (this.name.description!.startsWith("† ") ? "" : "? ") + this.name.description!;
    }
    bind(value: Value) {
        this.binding = value;
    }
}

// types also have types... this is kind of  an infinite loop
// "universe levels" solve that problem! this is basically the same as how they are in Lean
class UniverseLevel extends Data {
    constructor(public level = 0) { super(); }
    toString() { return this.level == 0 ? "Type" : "Type " + this.level; }
}
class UniverseType extends Value {
    constructor(public universeLevel = 0) {
        super(new UniverseLevel(universeLevel), () => new UniverseType(universeLevel + 1));
    }
    toString(): string {
        // actually necessary to avoid an infite loop
        return this.universeLevel == 0 ? "Type" : "Type " + this.universeLevel;
    }
}
// used for testing, mainly
class OpaqueType extends Value {
    constructor(public desc: string, type: () => Value = () => new UniverseType()) { super(new Mystery(desc), type); }
}

// anything that can be evaluated to get a value
// `checkExprType` determines its type, and `evalExpr` determines its value
// note that `Expression`s are not `Data`, because when I say `const x = 2 + 4`, I want to evaluate the
// right hand side before putting it into the variable
// so "2 + 4" can't be `Data`, but `6` can be `Data`
abstract class Expression {
    abstract toString(): string;
    abstract checkExprType(env: Environment): Value;
    abstract evalExpr(env: Environment): Value;
    debug(env = new Environment()) {
        try {
            this.checkExprType(env).toString(); // check its type
            console.log(this.evalExpr(env).toString());
        } catch(e) {
            if(e instanceof Error) console.warn(e.message);
            else throw e;
        }
    }
}
// first, there needs to be a way to add a dummy expression that doesn't do anything
// this is helpful for testing
class OpaqueValue extends Value {
    constructor(public name: string, public type: () => Value = () => new UniverseType()) {
        super(new Mystery(name), type);
    }
}
class OpaqueExpr extends Expression {
    constructor(public name: string, public type: Value = new UniverseType()) { super(); }
    toString() { return this.name; }
    checkExprType(_: Environment) { return this.type; }
    evalExpr(_: Environment) { return new OpaqueValue(this.name, () => this.type); }
}

// the environment, which holds defined identifiers
type SymTable = Record<symbol, Value>;
class Environment {
    constructor(public parent?: Environment, public bindings: SymTable = {}) {}
    toString(): string {
        return "\n" + (Reflect.ownKeys(this.bindings) as symbol[])
            .map(x => `"${x.description}" : ${this.bindings[x]?.toString()}`)
            .join("\n")
            + (this.parent ? this.parent.toString() : "");
    }
    tryGet(name: symbol): Value | undefined {
        if(name in this.bindings) return this.bindings[name];
        else if(this.parent) return this.parent.tryGet(name);
        return undefined;
    }
    get(name: symbol): Value {
        if(this.tryGet(name)) return this.tryGet(name)!;
        throw new Error(`Couldn't find ${name.description} in environment (found ${(Reflect.ownKeys(this.all()) as symbol[]).length ? (Reflect.ownKeys(this.all()) as symbol[]).map(x => x.description!).join(", ") : "nothing"})`);
    }
    has(name: symbol): boolean { return name in this.bindings || this.parent?.has(name) || false; }
    and(name: symbol, value: Value) { return new Environment(this, {[name]: value}); }
    all(): SymTable {
        const before: SymTable = this.parent?.all() || {};
        for(const item of Reflect.ownKeys(this.bindings) as symbol[]) before[item] = this.bindings[item]!;
        return before;
    }
    // combine two environments into one
    under(child: Environment) { return new Environment(this, child.all()); }
}

// ok, let's start making some expressions!
// one of the most important expressions is defining a variable
// well, an invariable, since they're constant.
// since everything is an expression, after defining the variable you have to do something else
class Let extends Expression {
    constructor(public name: symbol, public value: Expression, public then: Expression) { super(); }
    toString() { return `${this.name.description!} = ${this.value.toString()}; ${this.then.toString()}`; }
    addPlaceholder(placeholderType: () => Value, env = new Environment()) {
        return env.and(this.name, new OpaqueValue(this.name.toString(), placeholderType));
    }
    checkExprType(env: Environment) {
        // when checking the type of a `Let`, initially we don't even know the type of the variable
        // first, let's put in a `Dummy` and try to see if the definition gives any clues
        const myValue = this.value.checkExprType(this.addPlaceholder(() => new Unknown(this.name), env));
        // then, use that to find the result of the `then`
        return this.then.checkExprType(this.addPlaceholder(() => myValue, env));
    }
    evalExpr(env: Environment) {
        // to evaluate a `Let` expression, first add its variable to the environment...
        const newVal = this.value.evalExpr(this.addPlaceholder(() => new Unknown(this.name), env)); // this part is necessary for recursion
        const newEnv = env.and(this.name, newVal);
        // ... then evaluate the "something else"
        return this.then.evalExpr(newEnv);
    }
}
// and, of course, we need a way to get the variables back out too
class Identifier extends Expression {
    constructor(public name: symbol) { super(); }
    toString() { return "ι " + this.name.description!; }
    checkExprType(env: Environment) {
        // the type of an `Identifier` expression is the type of whatever the variable is
        // it is an error if the variable is not defined by this point
        return env.get(this.name).getType();
    }
    evalExpr(env: Environment) {
        // nice and simple.
        return env.get(this.name);
    }
}

// ok, now let's try using the expressions above!
const letTest = new Let(
    Symbol.for("foo"), new OpaqueExpr("cat", new OpaqueType("animal")),
    new Identifier(Symbol.for("foo"))
);
letTest.debug();
// but what happens when something is defined to be itself?
const myselfTest = new Let(Symbol.for("myself"), new Identifier(Symbol.for("myself")), new Identifier(Symbol.for("myself")));
myselfTest.debug();
// it turns out that kinda just works
// weird...

// now, for a tricky part... functions!
// they use a special type, `Dummy`, as a placeholder while determining what their argument type should be
class FuncTypeData extends Data {
    constructor(public argType: Value, public returnType: Value) { super(); }
    toString() {
        // this can sometimes look ambiguous if the first part also has a "->" in it
        const firstPart = this.argType.toString();
        const maybeParenthesized = firstPart.includes("->") ? `(${firstPart})` : firstPart;
        return `${maybeParenthesized} -> ${this.returnType.toString()}`; 
    }
}
class FuncType extends Value {
    constructor(public argType: Value, public returnType: Value, public specialize: (input: Value) => Value = () => this.returnType) { super(new FuncTypeData(argType, returnType)); }
    assignableTo(other: Value) { return other instanceof FuncType && this.argType.coercesTo(other.argType) && this.returnType.coercesTo(other.returnType); }
}
class FuncData extends Data {
    constructor(public argument: symbol, public body: Expression, public context: Environment) { super(); }
    toString() { return "λ"; }
}
class Func extends Value {
    constructor(public lambda: Lambda, public context: Environment) {
        super(new FuncData(lambda.argument, lambda.body, context), () => lambda.checkExprType(context));
    }
}
class Lambda extends Expression {
    constructor(public argument: symbol, public body: Expression) { super(); }
    toString() { return "λ"; }
    addPlaceholder(placeholderType: () => Value, env = new Environment()) {
        return env.and(this.argument, new OpaqueValue(this.argument.description!, placeholderType));
    }
    checkExprType(env: Environment) {
        // this is a bit tricky, we need to (do our best to) infer the input type
        // intially, we don't know what it is
        const argType = new Unknown(this.argument);
        return new FuncType(
            argType,
            this.body.checkExprType(this.addPlaceholder(() => argType, env)),
            input => this.typeForInput(input, env)
        );
    }
    typeForInput(input: Value, env: Environment) {
        // this is used to give a more specific return type based on the input type
        // surprisingly useful!
        return this.body.checkExprType(env.and(this.argument, new OpaqueType(this.argument.description!, () => input)));
    }
    evalExpr(env: Environment) {
        return new Func(this, env);
    }
}

// let's test defining a function!
const lambdaTest = new Lambda(Symbol.for("x"), new Identifier(Symbol.for("x")));
lambdaTest.debug();

// of course, functions aren't very useful if you can't call them.
// so the next thing to build is `Call`...
class Call extends Expression {
    constructor(public func: Expression, public argument: Expression) { super(); }
    toString() { return `${this.func.toString()} (${this.argument.toString()})`; }
    checkExprType(env: Environment) {
        const func = this.func.checkExprType(env);
        const arg = this.argument.checkExprType(env);
        // we don't know whether this is a function or an unknown thing...
        if(func instanceof Unknown) {
            const returnType = new Unknown(Symbol("† result"));
            if(func == arg) throw new Error(`Binding ${func.toString()} to itself in ${this.func.toString()} will cause an infinite loop`);
            func.bind(new FuncType(arg, returnType));
            return returnType;
        }
        // ... but if it's neither, that's not good
        if(!(func instanceof FuncType)) {
            throw new Error(`${this.func.toString()} is not a function, it is: ${func.toString()}`);
        }
        const specialized = func.specialize((arg));
        return specialized;
    }
    evalExpr(env: Environment) {
        // to evaluate a `Call` expression, add the argument to the context then evaluate the body
        const func = this.func.evalExpr(env);
        if(!(func instanceof Func)) throw new Error(`${this.func.toString()} is not callable`);
        const arg = this.argument.evalExpr(env);
        const newEnv = func.context.and(func.lambda.argument, arg);
        return func.lambda.body.evalExpr(newEnv);
    }
}

// let's call the function we defined earlier
const callingTest = new Call(lambdaTest, new OpaqueExpr("cat", new OpaqueType("animal")));
callingTest.debug();

const callingTest2 = new Let(
    Symbol.for("id"), lambdaTest,
    new Call(new Identifier(Symbol.for("id")), new OpaqueExpr("cat", new OpaqueType("animal")))
);
callingTest2.debug();

// some more complicated functions...
// this one takes two arguments then returns the first
const firstOne = new Lambda(Symbol.for("x"), new Lambda(Symbol.for("y"), new Identifier(Symbol.for("x"))));
firstOne.debug();
// while this one takes two arguments and returns the second
const secondOne = new Lambda(Symbol.for("x"), new Lambda(Symbol.for("y"), new Identifier(Symbol.for("y"))));
secondOne.debug();
// let's see how they specialize when given an argument...
const partialApplication1 = new Call(firstOne, new OpaqueExpr("cat", new OpaqueType("animal")));
partialApplication1.debug();
const partialApplication2 = new Call(secondOne, new OpaqueExpr("cat", new OpaqueType("animal")));
partialApplication2.debug();
// ... and when they're fully applied...
const fullApplication1 = new Call(partialApplication1, new OpaqueExpr("triangle", new OpaqueType("shape")));
fullApplication1.debug();
const fullApplication2 = new Call(partialApplication2, new OpaqueExpr("triangle", new OpaqueType("shape")));
fullApplication2.debug();
// everything works as desired!
// let's test some higher-order functions, too
const callMe = new Lambda(
    Symbol.for("f"), new Lambda(Symbol.for("x"), new Call(
        new Identifier(Symbol.for("f")), new Identifier(Symbol.for("x"))
    ))
);
callMe.debug(); // it does some cool inference, and it works!
// but this one doesn't:
/*const callMeOnMe = new Lambda(
    Symbol.for("f"), new Call(new Identifier(Symbol.for("f")), new Identifier(Symbol.for("f")))
);*/
