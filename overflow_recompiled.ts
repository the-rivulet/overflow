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
    static howManyMetas = 0;
    public binding?: Value;
    constructor(public name: symbol) { super(new Mystery(name.description!)); }
    static nextMetavariable() {
        this.howManyMetas++;
        return new Unknown(Symbol("† " + this.howManyMetas));
    }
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
            const returnType = Unknown.nextMetavariable();
            if(func == arg) throw new Error(`Binding ${func.toString()} to itself in ${this.func.toString()} will cause an infinite loop`);
            func.bind(new FuncType(arg, returnType));
            return returnType;
        }
        // ... but if it's neither, that's not good
        if(!(func instanceof FuncType)) {
            throw new Error(`${this.func.toString()} is not a function, it is: ${func.toString()}`);
        }
        return func.specialize(arg);
        // TODO: see if this actually requires the argument type to be correct...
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
callMe.debug();
// it does some cool inference, and it works!
// but this one doesn't:
/*const callMeOnMe = new Lambda(
    Symbol.for("f"), new Call(new Identifier(Symbol.for("f")), new Identifier(Symbol.for("f")))
);*/

// what happens when you call a function recursively?
const onMe = new Let(
    Symbol.for("I'm going to loop myself!"), new Lambda(
        Symbol.for("x"), new Call(new Identifier(Symbol.for("I'm going to loop myself!")), new Identifier(Symbol.for("x")))
    ),
    new Identifier(Symbol.for("I'm going to loop myself!"))
);
onMe.debug();
// the function compiles just fine, but it's actually uncallable. weird.
/*const callOnMe = new Call(onMe, new OpaqueExpr("cat", new OpaqueType("animal")));*/

// next thing to add is classes!! they're a little tricky, so I'll have to be careful
// they're a little bit analogous to functions... kinda... maybe... slightly
// unlike some other programming languages, the type of a class is not Type.
// instead, it is `Signature`, which is like an intermediary that just holds all the constructors
// and the fields that each one wants.
// the type of `Signature` on the other hand...
class SignatureData extends Data {
    // here, the `Value`s in `Value[]` are types.
    // also this class is honestly kinda pointless lmeow
    constructor(public constructors: Record<symbol, Value[]>) { super(); }
    toString() { return "Γ"; } // it's usually obvious enough from context
}
class Signature extends Value {
    // do `Signature`s have an analogue of `FuncType.specialize` ?
    // recall that `specialize` attempts to determine a more specific return type for a given input type
    // classes, on the other hand, have a symbol and several input types instead of just one input type
    // and a class doesn't have an expression for the body, either... in fact there are no expressions involved anywhere
    // so, no `specialize`.
    constructor(public constructors: Record<symbol, Value[]>) { super(new SignatureData(constructors)); }
}
// these next two are very analogous to `FuncData` and `Func`
class ClassData extends Data {
    constructor(public id: symbol, public constructors: Record<symbol, Expression[]>, public context: Environment) { super(); }
    toString() { return this.id.description!; }
}
class Class extends Value {
    constructor(public factory: Factory, public context: Environment) {
        super(new ClassData(factory.id, factory.constructors, context), () => factory.checkExprType(context));
    }
}
class Factory extends Expression {
    constructor(public id: symbol, public constructors: Record<symbol, Expression[]>) { super(); }
    toString() { return "Ψ"; }
    checkExprType(env: Environment) {
        // as discussed above, a `Factory`'s type is its `Signature`
        // but how to get a `Signature`, you ask? well we need to turn those `Expression`s into `Value`s
        // this could be done by simply evaluating each one
        // `evalExpr` here is only a *little* bit dangerous.
        const myKeys = Reflect.ownKeys(this.constructors) as symbol[];
        return new Signature(myKeys.map(key => ({[key]: this.constructors[key]!.map(
            expr => expr.evalExpr(env)
        )})).reduce((p, c) => ({...p, ...c}), {}));
    }
    evalExpr(env: Environment) {
        // this is literally the same as `Lambda.evalExpr` but with `Func` changed to `Class`
        return new Class(this, env);
    }
}

// let's try making some booleans
const bool = new Factory(Symbol.for("Bool"), {[Symbol.for("true")]: [], [Symbol.for("false")]: []});
bool.debug();

// oh wait. we have to construct them! let's do that.
class ObjData extends Data {
    // an object's data consists of the class that was used to construct it, the constructor that was used,
    // and all of the fields
    constructor(public cls: Class, public cons: symbol, public fields: Value[]) { super(); }
    toString() { return `${this.cons.description!}${this.fields.length ? ` <${this.fields.map(x => x.toString()).join(", ")}>` : ""}`; }
}
class Obj extends Value {
    // an object, like true or 1 or (3.0, 4.0) or something else
    // the type of an `Obj` is the `Class` used to construct it.
    // the hierarchy: value -> `Obj` -> `Class` -> `Signature` -> `Type`
    constructor(public cls: Class, public cons: symbol, public fields: Value[]) { super(new ObjData(cls, cons, fields), () => cls); }
}
class Construct extends Expression {
    constructor(public cls: Expression, public cons: symbol, public fields: Expression[]) { super(); }
    toString() { return "TODO: find a sensible representation for this"; }
    checkExprType(env: Environment) {
        // `Construct` evaluates to `Obj`, meaning that its type should be `Class`...
        // it's potentially dangerous to simply evaluate `this.cls`, but that *is* what we're looking for, so...
        // let's go for it.
        return this.cls.evalExpr(env);
    }
    evalExpr(env: Environment) {
        const cls = this.cls.evalExpr(env);
        const fields = this.fields.map(x => x.evalExpr(env));
        if(cls instanceof Unknown) throw new Error("not implemented");
        if(fields.some(x => x instanceof Unknown)) throw new Error("not doing this rn");
        if(!(cls instanceof Class)) throw new Error(`${this.cls.toString()} is not a class`);
        return new Obj(cls, this.cons, fields);
        // TODO: ensure that the type and number of fields is appropriate
    }
}

// let's construct one of those booleans...
const _true = new Construct(bool, Symbol.for("true"), []);
_true.debug();
