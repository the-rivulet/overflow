// helper functions
function mapEach<T, U>(record: Record<symbol, T>, func: (t: T, k: symbol) => U): U[] {
    return (Reflect.ownKeys(record) as symbol[]).map(k => func(record[k]!, k));
}
function withEach<T, U>(record: Record<symbol, T>, func: (t: T, k: symbol) => U): Record<symbol, U> {
    return Object.fromEntries((Reflect.ownKeys(record) as symbol[]).map(k => [k, func(record[k]!, k)])) as Record<symbol, U>;
}
function size(record: Record<any, any>) {
    return Reflect.ownKeys(record).length;
}

// make the strings printed by `Expression.debug()` a little easier to read.
// this intentionally hardcodes natural numbers and a few other things
// so it'll need to be updated if I change the way I do those, or represent classes in general
function formatDebugOutput(output: string): string {
    let formatted = output.replace(/Θ : Ξ zero : Δ Nat/g, "0");
    // reduce successors, breaking when no changes are made during an iteration
    const succ = /Θ <pred=(\d+)> : Ξ succ : Δ Nat/g;
    while(true) {
        const next = formatted.replace(succ, (_, pred) => (BigInt(pred) + 1n).toString());
        if(next == formatted) return formatted;
        formatted = next;
    }
}

// `Data` is just anything that can be stored in a variable
// for example, 1, "yes", (x: number) => x, new Foo(), Foo, etc... are all data
// and number, string, number => number, Foo, *, etc... are their types
abstract class Data {
    private readonly _data!: void; // this stops unwanted things from being counted as `Data`
    toString(verbose = true) { return "[unrendered data]"; }
}
// sometimes there isn't a useful piece of data (for example if this is a placeholder)
class Mystery extends Data {
    constructor(public description = "mystery") { super(); }
    toString() { return "✦ " + this.description; }
}

// a value with its corresponding type. appears as the result of a finished evaluation.
// types are also values.
abstract class Value {
    // the reason that the type of `getType` is `() => Value` and not just `Value`
    // is because eagerly evaluating it would cause an infinite loop (because EVERYTHING has a type)
    constructor(public data: Data, public getType: () => Value = () => new UniverseType()) {}
    // a few types cause needless clutter so I remove them.
    toString(verbose = true): string {
        const t = this.getType().toString(verbose);
        return `${this.data.toString(verbose)}${t == "Type" ? "" : " : " + t}`;
    }
    assignableTo(other: Value) { return this == other; }
    assignableFrom(other: Value) { return this == other; }
    prune() {
        return this instanceof Unknown ? this.resolve() : this;
    }
    coercesTo(other: Value) {
        const source = this.prune(), target = other.prune();
        if(source == target) return true;
        return source.assignableTo(target) || target.assignableFrom(source);
    }
    // subtly different from `coercesTo`. this one is a 2-way street.
    unifiesWith(other: Value) {
        const source = this.prune(), target = other.prune();
        return source == target || (source.coercesTo(target) && target.coercesTo(source));
    }
    tryNormalize() {
        const resolved = this.prune();
        return resolved instanceof Signature ? resolved.inst : resolved;
    }
    tryGeneralize() {
        const resolved = this.prune();
        return resolved instanceof Constructor ? resolved.spec : resolved;
    }
    trySignature(): Value {
        const resolved = this.prune();
        return resolved instanceof Constructor ? resolved.signature : resolved;
    }
    tryUnwrap() {
        let resolved = this.prune();
        while(resolved instanceof TypeDeclaration) resolved = resolved.inner;
        return resolved;
    }
}

// some helpers for dealing with types
function equivalentTypes(a: Value, b: Value) {
    // returns true only if these types are mutually assignable and neither is `Unknown`
    if(a == b) return true;
    const left = a.prune(), right = b.prune();
    if(left == right) return true;
    if(left instanceof Unknown || right instanceof Unknown) return false;
    return left.coercesTo(right) && right.coercesTo(left);
}
function uniqueTypes(types: Value[]): Value[] {
    // removes duplicate types from a list
    const result: Value[] = [];
    for(const type of types) {
        if(!result.some(existing => equivalentTypes(existing, type))) result.push(type);
    }
    return result;
}
function intersectTypes(a: Value, b: Value): Value | undefined {
    // returns the narrower of the two types
    if(a == b) return a;
    const left = a.prune(), right = b.prune();
    if(left == right) return left;
    if(left instanceof Unknown || right instanceof Unknown) return undefined;
    if(left.coercesTo(right)) return left;
    if(right.coercesTo(left)) return right;
    return undefined;
}

// this one is pretty special. it represents something that I don't know yet
// once I figure it out, it can be mutated to show its computed type to everyone
class Unknown extends Value {
    static howManyMetas = 0;
    public binding?: Value;
    constructor(public name: symbol) { super(new Mystery(name.description!)); }
    addOverloads(options: Value[]): Value[] {
        // put this into OVERLOAD MODE, giving it multiple possible options
        // if it was already in OVERLOAD, only options compatible with the previous ones will be kept
        const choices = uniqueTypes(options);
        if(!choices.length) return [];
        const previous = this.binding instanceof OverloadTypes
            ? this.binding.overloadTypes
            : this.binding ? [this.binding] : undefined;
        const compatible = previous
            ? uniqueTypes(previous.flatMap(old => choices.map(option => intersectTypes(old, option)).filter(value => value != undefined)))
            : choices;
        if(!compatible.length) return [];
        this.binding = compatible.length == 1 ? compatible[0]! : new OverloadTypes(compatible);
        return compatible;
    }
    static nextMetavariable() {
        this.howManyMetas++;
        return Symbol("† " + this.howManyMetas);
    }
    toString(verbose = true) {
        return this.binding ? ("*" + this.binding.toString(verbose)) : (this.name.description!.startsWith("† ") ? "" : "? ") + this.name.description!;
    }
    bind(value: Value) {
        if(value == this) return;
        else if(this.binding) throw new Error(`${this.name.description} cannot be bound from ${this.binding.toString()} to ${value.toString()}`);
        else this.binding = value;
    }
    resolve(): Value {
        if(!this.binding) return this;
        else if(this.binding instanceof Unknown) this.binding = this.binding.resolve(); // recurse
        return this.binding;
    }
    // if this `Unknown` is overloaded, then it can be further narrowed every time inference happens
    compatibleWith(other: Value) {
        return this.addOverloads([other]).length > 0;
    }
    coercesTo(other: Value) {
        return this.binding instanceof OverloadTypes ? this.compatibleWith(other) : super.coercesTo(other);
    }
    assignableFrom(other: Value) {
        if(this == other) return true;
        else if(this.binding instanceof OverloadTypes) return this.compatibleWith(other);
        else if(this.binding) return this.resolve().assignableFrom(other);
        else { this.bind(other); return true; }
    }
    assignableTo(other: Value) {
        if(this == other) return true;
        else if(this.binding instanceof OverloadTypes) return this.compatibleWith(other);
        else if(this.binding) return this.resolve().assignableTo(other);
        else { this.bind(other); return true; }
    }
    unifiesWith(other: Value) {
        if(this == other) return true;
        else if(this.binding instanceof OverloadTypes) return this.compatibleWith(other);
        else if(this.binding) return this.resolve().unifiesWith(other);
        else { this.bind(other); return true; }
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

// a helpful little class
// it holds a value of one type while claiming that it's a different type
// but the different type has to be stricter than the real one, so there's no unsafety here
class TypeDeclaration extends Value {
    constructor(public inner: Value, public declaredType: Value) {
        const actualType = inner.getType();
        if(!actualType.coercesTo(declaredType)) {
            throw new Error(`Invalid declaration: ${inner.toString()} (of type ${actualType.toString()}) does not coerce to ${declaredType.toString()}`);
        }
        super(inner.data, () => declaredType);
    }
    toString(verbose = true) { return `${this.inner.data.toString(verbose)} » ${this.declaredType.toString(verbose)}`; }
}

class UnitType extends Value {
    constructor() { super(new Mystery("unit")); }
    assignableTo(other: Value) { return other instanceof UnitType; }
}

// anything that can be evaluated to get a value
// `checkExprType` determines its type, and `evalExpr` determines its value
// note that `Expression`s are not `Data`, because when I say `const x = 2 + 4`, I want to evaluate the
// right hand side before putting it into the variable
// so "2 + 4" can't be `Data`, but `6` can be `Data`
type DebugBindings = [symbol, Expression][];
abstract class Expression {
    abstract toString(): string;
    abstract checkExprType(env: Environment): Value;
    abstract evalExpr(env: Environment): Value;
    debug(bindings: DebugBindings = [], env = new Environment()) {
        try {
            // bind all the variables in `bindings`, going from the inside out
            let expr: Expression = this, depth = 0;
            while(depth < bindings.length) {
                depth++;
                const binding = bindings.at(-depth)!;
                expr = new Let(...binding, expr);
            }
            // then finally evaluate the result
            expr.checkExprType(env).toString(); // check its type to make sure it's valid
            console.log(formatDebugOutput(expr.evalExpr(env).toString()));
        } catch(e) {
            if(e instanceof Error) console.warn(e.stack);
            else throw e;
        }
    }
    definitionallyEquals(other: Expression, env: Environment, otherEnv: Environment = env): boolean {
        // to be overriden by subclasses 
        return this == other && env == otherEnv;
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
    definitionallyEquals(other: Expression, _: Environment, __: Environment): boolean { return this == other; }
}
class Literal extends Expression {
    constructor(public type: Value = new UniverseType()) { super(); }
    toString() { return this.type.toString(); }
    checkExprType(_: Environment) { return this.type; }
    evalExpr(_: Environment) { return new OpaqueValue(this.type.toString(), () => this.type); }
    definitionallyEquals(other: Expression, _: Environment, __: Environment) {
        if(!(other instanceof Literal)) return false;
        else if(this.type instanceof UnitType && other.type instanceof UnitType) return true;
        else if(this.type instanceof UniverseType && other.type instanceof UniverseType && this.type.universeLevel == other.type.universeLevel) return true;
        else return false;
    }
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
        const myUnknown = new Unknown(this.name);
        const innerEnv = this.addPlaceholder(() => myUnknown, env);
        const myValue = this.value.checkExprType(innerEnv);
        // patch it back in!
        if(myValue != myUnknown) {
            // wait, actually, before patching it back in, check whether it already got patched in earlier
            if(myUnknown.binding) {
                if(!myUnknown.unifiesWith(myValue)) {
                    throw new Error(`Recursive definition ${this.name.description} has incompatible types`);
                }
            } else {
                myUnknown.bind(myValue);
            }
        }
        return this.then.checkExprType(this.addPlaceholder(() => myValue, env));
    }
    evalExpr(env: Environment) {
        // basically do the same back-patching thing
        const myUnknown = new Unknown(this.name);
        const newEnv = this.addPlaceholder(() => myUnknown, env);
        const newVal = this.value.evalExpr(newEnv);
        const myValue = newVal.getType();
        if(myValue != myUnknown) {
            if(myUnknown.binding) {
                if(!myUnknown.unifiesWith(myValue)) {
                    throw new Error(`Recursive definition ${this.name.description} has incompatible types`);
                }
            } else {
                myUnknown.bind(myValue);
            }
        }
        // this is the patching part
        newEnv.bindings[this.name] = newVal; // update the binding in-place instead of making a new one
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
    definitionallyEquals(other: Expression, env: Environment, otherEnv: Environment = env) {
        if(!(other instanceof Identifier)) return false;
        const a = env.tryGet(this.name), b = otherEnv.tryGet(other.name);
        if(a == undefined || b == undefined) return false;
        else return a == b;
    }
}

// now, for a tricky part... functions!
// they use a special type as a placeholder while determining what their argument type should be
class FuncTypeData extends Data {
    constructor(public argType: Value, public returnType: Value) { super(); }
    toString() {
        // this can sometimes look ambiguous if the first part also has a "→" in it
        const firstPart = this.argType.toString();
        const maybeParenthesized = firstPart.includes("→") ? `(${firstPart})` : firstPart;
        return `${maybeParenthesized} → ${this.returnType.toString()}`; 
    }
}
class FuncType extends Value {
    constructor(public argType: Value, public returnType: Value, public specialize: (input: Value) => Value = () => this.returnType) { super(new FuncTypeData(argType, returnType)); }
    assignableTo(target: Value) {
        if(!(target instanceof FuncType)) return false;
        const requiredInput = target.argType.tryNormalize();
        const acceptedInput = this.argType.prune().tryNormalize();
        if(acceptedInput instanceof Unknown) {
            if(acceptedInput != requiredInput) acceptedInput.bind(requiredInput);
        } else if(!requiredInput.coercesTo(acceptedInput)) {
            return false;
        }
        // recheck the implementation with the required input type
        return this.specialize(requiredInput).assignableTo(target.returnType);
    }
    unifiesWith(other: Value) {
        return other instanceof FuncType
            && this.argType.unifiesWith(other.argType)
            && this.returnType.unifiesWith(other.returnType);
    }
}
// helper for constructing a function type explicitly
class FuncTypeLiteral extends Expression {
    constructor(public argument: Expression, public result: Expression) { super(); }
    toString() { return `(${this.argument.toString()} → ${this.result.toString()})`; }
    checkExprType(env: Environment) {
    return new FuncType(
        this.argument.checkExprType(env).tryNormalize(),
        this.result.checkExprType(env).tryNormalize()
    );
}
    evalExpr(env: Environment) {
        return new FuncType(
            this.argument.evalExpr(env),
            this.result.evalExpr(env)
        );
    }
}
class FuncData extends Data {
    constructor(public argument: symbol, public body: Expression, public context: Environment) { super(); }
    toString() { return "λ"; }
}
class Func extends Value {
    // `Func` caches its context, for 2 reasons:
    // 1. faster
    // 2. if it gets involved in recursion, avoids infinite loop of re-checking the same type
    private cache?: Value;
    constructor(public lambda: Lambda, public context: Environment) {
        super(new FuncData(lambda.argument, lambda.body, context), () => {
            if(!this.cache) this.cache = lambda.checkExprType(context);
            return this.cache;
        });
    }
}
class Lambda extends Expression {
    constructor(public argument: symbol, public body: Expression) { super(); }
    toString() { return "λ"; }
    addPlaceholder(placeholderType: () => Value, env = new Environment()) {
        return env.and(this.argument, new OpaqueValue(this.argument.description!, placeholderType));
    }
    checkExprType(env: Environment) {
        // initially the input is unknown, but we can try to infer it
        // if we find that it is `OverloadTypes`, we can try to deduplicate it
        const argType = new Unknown(this.argument);
        const bodyType = this.body.checkExprType(this.addPlaceholder(() => argType, env));
        if(argType.binding instanceof OverloadTypes && argType.binding.overloadTypes.length) {
            // call on each overload and return the one that works
            // if multiple work, then return a new `OverloadTypes`
            const overloads = argType.binding.overloadTypes.map(input => {
                const requiredInput = input.prune();
                return new FuncType(
                    requiredInput,
                    this.typeForInput(requiredInput, env),
                    specializedInput => this.typeForInput(specializedInput, env)
                );
            });
            return overloads.length == 1 ? overloads[0]! : new OverloadTypes(overloads);
        }
        return new FuncType(argType.prune(), bodyType, input => this.typeForInput(input, env));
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

// of course, functions aren't very useful if you can't call them.
// so the next thing to build is `Call`...
class Call extends Expression {
    constructor(public func: Expression, public argument: Expression) { super(); }
    toString() { return `${this.func.toString()} (${this.argument.toString()})`; }
    checkExprType(env: Environment) {
        const func = this.func.checkExprType(env).prune();
        const arg = this.argument.checkExprType(env);
        // we don't know whether this is a function or an unknown thing...
        if(func instanceof Unknown) {
            const returnType = new Unknown(Unknown.nextMetavariable());
            if(func == arg) throw new Error(`Binding ${func.toString()} to itself in ${this.func.toString()} will cause an infinite loop`);
            func.bind(new FuncType(arg.tryGeneralize(), returnType));
            return returnType;
        } else if(func instanceof OverloadTypes) {
            const mysterious = arg instanceof Unknown && (!arg.binding || arg.binding instanceof OverloadTypes);
            let validOverloads = func.overloadTypes.filter(overload => {
                if(!(overload instanceof FuncType)) return false;
                return mysterious || overload.argType.prune() instanceof Unknown || arg.assignableTo(overload.argType.prune());
            }) as FuncType[];
            let results: Value[];
            if(mysterious) {
                // we can do a bit of narrowing if this is an `Unknown`
                const candidates = arg.addOverloads(validOverloads.map(overload => overload.argType.prune()));
                const matches = validOverloads.flatMap(
                    overload => candidates
                    .map(candidate => intersectTypes(candidate, overload.argType.prune()))
                    .filter(input => input != undefined)
                    .map(input => overload.specialize(input))
                );
                results = matches;
            } else {
                results = validOverloads.map(overload => overload.specialize(arg));
            }
            if(!results.length) {
                throw new Error(`No overload accepts ${this.argument.toString()} (${arg.toString()}), accepted types are: ${func.overloadTypes.filter(o => o instanceof FuncType).map(t => t.argType.toString()).join(", ")}`);
            }
            // if all results are the same, un-overload, otherwise return all matches
            // and let someone else take care of the disambiguation
            const deduped = uniqueTypes(results);
            return deduped.length == 1 ? deduped[0]! : new OverloadTypes(deduped);
        }
        // ... but if it's neither, that's not good
        if(!(func instanceof FuncType)) {
            throw new Error(`${this.func.toString()} is not a function, it is: ${func.toString()}`);
        }
        const expected = func.argType.prune();
        if(expected instanceof Unknown) {
            const inferred = arg.tryGeneralize();
            if(expected != inferred) expected.bind(inferred);
        } else if(!arg.coercesTo(expected)) {
            throw new Error(`${this.argument.toString()} is not assignable to ${expected.toString()}, its type is: ${arg.toString()}`);
        }
        return func.specialize(arg);
    }
    evalExpr(env: Environment) {
        // to evaluate a `Call` expression, add the argument to the context then evaluate the body
        const func = this.func.evalExpr(env).tryUnwrap();
        const arg = this.argument.evalExpr(env);
        if(func instanceof Overloads) return func.tryEvery(arg);
        else if(!(func instanceof Func)) throw new Error(`${this.func.toString()} is not callable, it is: ${func.toString()}`);
        const newEnv = func.context.and(func.lambda.argument, arg);
        return func.lambda.body.evalExpr(newEnv);
    }
    definitionallyEquals(other: Expression, env: Environment, otherEnv: Environment) {
        if(!(other instanceof Call)) return false;
        return this.func.definitionallyEquals(other.func, env, otherEnv)
            && this.argument.definitionallyEquals(other.argument, env, otherEnv);
    }
}

// next thing to add is classes!! they're a little tricky, so I'll have to be careful
// they're a little bit analogous to functions... kinda... maybe... slightly
// unlike some other programming languages, the type of a class is not Type.
// instead, it is `Signature`, which is like an intermediary that just holds all the constructors
// and the fields that each one wants.
// the type of `Signature` on the other hand...
interface SomeConstructorInfo {
    parameters: Record<symbol, Expression>;
    resultIndex?: Expression;
}
function fillIndex(sci: SomeConstructorInfo): ConstructorInfo { return {parameters: sci.parameters, resultIndex: sci.resultIndex ?? new Literal(new UnitType())}; }
interface ConstructorInfo {
    parameters: Record<symbol, Expression>;
    resultIndex: Expression;
}
interface ResolvedConstructorInfo {
    parameters: Record<symbol, Value>;
    resultIndex: QuotedValue;
}

class SignatureData extends Data {
    // here, the `Value`s are types.
    constructor(public id: string, public constructors: Record<symbol, ResolvedConstructorInfo>, public indexType: Value) { super(); }
    toString(verbose: boolean) {
        const myKeys = Reflect.ownKeys(this.constructors) as symbol[];
        if(verbose) {
            // make the inner items non-verbose
            return `Γ ${this.id} (${myKeys.map(x => `${x.description}${size(this.constructors[x]!.parameters) ? `<${mapEach(this.constructors[x]!.parameters, (y, k) => k.description + "=" + y.toString(false)).join(", ")}>` : ""}${this.constructors[x]!.resultIndex.myType.assignableTo(new UnitType()) ? "" : `[${this.constructors[x]!.resultIndex.data.toString(false)}]`}`).join(", ")}${this.indexType.assignableTo(new UnitType()) ? "" : ` [${this.indexType.toString(false)}`})`;
        } else {
            return `Γ ${this.id} (${myKeys.map(x => `${x.description}${size(this.constructors[x]!.parameters) ? `<…>` : ""}${this.constructors[x]!.resultIndex.myType.assignableTo(new UnitType()) ? "" : "[…]"}`).join(", ")})`;
        }
    }
}
class Signature extends Value {
    // do `Signature`s have an analogue of `FuncType.specialize` ?
    // recall that `specialize` attempts to determine a more specific return type for a given input type
    // classes, on the other hand, have a symbol and several input types instead of just one input type
    // and a class doesn't have an expression for the body, either... in fact there are no expressions involved anywhere
    // so, no `specialize`.
    constructor(public id: string, public constructors: Record<symbol, ResolvedConstructorInfo>, public indexType: Value, public inst: Specification) { super(new SignatureData(id, constructors, indexType)); }
    assignableTo(other: Value) {
        return structurallyAssignable(this, other); // this is part of the United Class Federation, see below
    }
}
// these next two are very analogous to `FuncData` and `Func`
class ClassData extends Data {
    constructor(public id: string, public constructors: Record<symbol, ConstructorInfo>, public indexType: Expression, public context: Environment) { super(); }
    toString() { return "Λ"; }
}
class Class extends Value {
    // this caches its type for the same reason as `Func`
    private cache?: Value;
    constructor(public factory: Factory, public context: Environment) {
        super(new ClassData(factory.id, factory.constructors, factory.indexType, context), () => {
            if(!this.cache) this.cache = factory.checkExprType(context);
            return this.cache;
        });
    }
    assignableTo(other: Value) {
        return other instanceof Class && this.context == other.context && this.factory == other.factory;
    }
}

// this is similar but subtly different from `Factory`
// it's kind of like if `Factory` was a type, but also kinda not...
// idk how to describe it well
class Specification extends Value {
    constructor(public factory: Factory, public getSignature: () => Signature) { super(new Mystery(factory.id)); }
    toString() { return "Δ " + this.factory.id; }
    assignableTo(other: Value) {
        return structurallyAssignable(this, other); // this is part of the United Class Federation, see below
    }
}

class Factory extends Expression {
    // `constructors` stores all the ways to construct this type
    // `index` stores the type of the extra data (if any) that this class stores
    constructors: Record<symbol, ConstructorInfo>;
    constructor(public id: string, constructors: Record<symbol, SomeConstructorInfo>, public indexType: Expression = new Literal(new UnitType())) {
        super();
        this.constructors = withEach(constructors, fillIndex);
    }
    toString() { return "Ψ " + this.id; }
    checkExprType(env: Environment) {
        // this `indexType` here is (or at least should be) the common type of ALL the constructors' fields
        const indexType = this.indexType.checkExprType(env);
        const constructors: Record<symbol, ResolvedConstructorInfo> = {};
        for(const key of Reflect.ownKeys(this.constructors) as symbol[]) {
            const declaration = this.constructors[key]!;
            // put the defined parameters into a `new Environment` so that the index type can look at them
            const fieldEnv = new Environment(env, {});
            const parameters: Record<symbol, Value> = {};
            for(const field of Reflect.ownKeys(declaration.parameters) as symbol[]) {
                const fieldType = declaration.parameters[field]!.checkExprType(fieldEnv);
                parameters[field] = fieldType;
                fieldEnv.bindings[field] = new OpaqueValue(field.description!, () => fieldType);
            }
            const resultIndexType = declaration.resultIndex ? declaration.resultIndex.checkExprType(fieldEnv) : new UnitType();
            if(!resultIndexType.coercesTo(indexType)) {
                throw new Error(`Invalid result index for ${this.id}.${key.description}: expected ${indexType.toString()} but got ${resultIndexType.toString()}`);
            }
            constructors[key] = {parameters, resultIndex: new QuotedValue(declaration.resultIndex, fieldEnv)};
        }
        const s = new Signature(this.id, constructors, indexType, new Specification(this, () => s));
        return s;
    }
    evalExpr(env: Environment) {
        // this is literally the same as `Lambda.evalExpr` but with `Func` changed to `Class`
        return new Class(this, env);
    }
}

// oh wait. we have to construct them! let's do that.
// first, we need a type to describe an object created with a particular constructor
class ConsData extends Data {
    constructor(public signature: Signature, public cons: symbol, public resultIndex: QuotedValue) { super(); }
    toString() { return "Ξ " + this.cons.description!; }
}
class Constructor extends Value {
    constructor(public signature: Signature, public cons: symbol, public resultIndex: QuotedValue) {
        super(new ConsData(signature, cons, resultIndex), () => this.spec);
    }
    get spec() { return this.signature.inst; } // a handy helper
    assignableTo(other: Value) {
        return structurallyAssignable(this, other); // this is part of the United Class Federation, see below
    }
    get fields() {
        return this.spec.factory.constructors[this.cons]!;
    }
}

// and objects themselves...
class ObjData extends Data {
    // an object's data consists of the class that was used to construct it, the constructor that was used,
    // and all of the fields
    constructor(public cls: Class, public cons: symbol, public fields: Record<symbol, Value>, public index: QuotedValue) { super(); }
    toString() { return `Θ${size(this.fields) ? ` <${mapEach(this.fields, (x, k) => k.description + "=" + x.toString(false)).join(", ")}>` : ""}${this.index.myType.assignableTo(new UnitType()) ? "" : ` [${this.index.expression.evalExpr(this.index.context).toString()}]`}`; }
}
class Obj extends Value {
    // an object, like true or 1 or (3.0, 4.0) or something else
    // the type of an `Obj` is the `Class` used to construct it.
    // the hierarchy: value -> `Obj` -> `Constructor` -> `Class` -> `Signature` -> `Type`
    constructor(public cls: Class, public cons: symbol, public fields: Record<symbol, Value>, public index: QuotedValue) {
        super(new ObjData(cls, cons, fields, index), () => {
            const signature = cls.getType();
            if(!(signature instanceof Signature)) {
                throw new Error("Object's class does not have a valid signature");
            }
            return new Constructor(signature, cons, index);
        });
    }
}
class Construct extends Expression {
    constructor(public cls: Expression, public cons: symbol, public fields: Record<symbol, Expression>) { super(); }
    toString() { return `ζ (${this.cls.toString()}).${this.cons.description} (${mapEach(this.fields, (f, x) => x.description + "=" + f.toString()).join(", ")})`; }
    checkExprType(env: Environment) {
        // `Construct` evaluates to `Obj`, meaning that its type should be `Class`...
        // it's potentially dangerous to simply evaluate `this.cls`, though.
        // this is why `Signature`s exist!
        const signature = this.cls.checkExprType(env);
        // before just returning it, though, make sure that it's ok
        if(signature instanceof Unknown) {
            // the index type also becomes Unknown
            const unknownIndexType = new Unknown(Unknown.nextMetavariable());
            const unknownIndexExpr = new OpaqueExpr("unknown result index", unknownIndexType);
            const myFactory = new Factory(
                Unknown.nextMetavariable().description!,
                {[this.cons]: {parameters: this.fields, resultIndex: unknownIndexExpr}},
                new Literal(unknownIndexType)
            );
            const check = myFactory.checkExprType(env);
            // generalize the field types so the inferred class is not overly specific
            check.constructors[this.cons]!.parameters = withEach(
                this.fields,
                field => field.checkExprType(env).tryNormalize().tryGeneralize()
            );
            const resultIndex = check.constructors[this.cons]!.resultIndex;
            signature.bind(check);
            return new Constructor(check, this.cons, resultIndex);
        }
        if(!(signature instanceof Signature)) throw new Error(`${this.cls.toString()} doesn't have a class signature`);
        // using the signature, we can check the constructor to see if it's ok
        if(!(this.cons in signature.constructors)) {
            const consList = Reflect.ownKeys(signature.constructors) as symbol[];
            throw new Error(`${this.cons.description} is not a valid constructor (the constructors for ${signature.id} are: ${consList.length ? consList.map(x => x.description).join(", ") : "none"})`);
        }
        const expected = signature.constructors[this.cons]!.parameters, actual = withEach(this.fields, x => x.checkExprType(env));
        if(size(expected) != size(actual)) throw new Error(`Expected ${size(expected)} arguments for ${signature.id}.${this.cons.description}, but got ${size(actual)}`);
        // and check the types too
        mapEach(expected, (ex, i) => {
            // we need to do another signature to instance conversion
            // because it may have been missed earlier
            const e = ex.prune().tryNormalize(), a = actual[i]!.prune();
            // what if `a` is `Unknown`? then it's a lot like calling a function with an unknown argument and known expected type
            // simply bind it to the expected type
            if(a instanceof Unknown) {
                a.bind(e);
                return; // no issues here
            }
            if(e instanceof Unknown) {
                // special override: prefer inferring an object's class
                // (e.g. pass in false -> infer bool instead of false)
                e.bind(a instanceof Constructor ? a.spec : a);
                return; // no issues here either
            }
            if(!a.coercesTo(e)) throw new Error(`Wrong type for ${signature.id}.${this.cons.description}.${i.description}: expected ${e.toString()} but got ${a.toString()}`);
        });
        // bind the index...
        const declaration = signature.constructors[this.cons]!;
        const indexBindings = withEach(actual, (fieldType, name) =>
            new OpaqueValue(name.description!, () => fieldType)
        );
        const indexEnv = new Environment(declaration.resultIndex.context, indexBindings);
        const resultIndex = new QuotedValue(declaration.resultIndex.expression, indexEnv);
        if(!resultIndex.myType.coercesTo(signature.indexType)) {
            throw new Error(`Invalid instantiated index for ${signature.id}.${this.cons.description}: expected ${signature.indexType.toString()} but got ${resultIndex.myType.toString()}`);
        }
        return new Constructor(signature, this.cons, resultIndex);
    }
    evalExpr(env: Environment) {
        const cls = this.cls.evalExpr(env);
        const fields = withEach(this.fields, x => x.evalExpr(env));
        if(!(cls instanceof Class)) throw new Error(`${this.cls.toString()} is not a class`);
        if(!(this.cons in cls.factory.constructors)) throw new Error(`Bad constructor for ${this.cls.toString()}`);
        const resultIndexExpression = cls.factory.constructors[this.cons]!.resultIndex;
        const indexEnv = new Environment(cls.context, fields);
        const resultIndex = new QuotedValue(resultIndexExpression, indexEnv);
        return new Obj(cls, this.cons, fields, resultIndex);
    }
}

// we'll actually need one more class first to help with the stuff below
class FieldData extends Data {
    constructor(public name: symbol, public fields: ResolvedConstructorInfo | undefined) { super(); }
    toString(verbose: boolean) {
        const x = this.fields;
        if(verbose) {
            // make the inner items non-verbose
            return `η ${`${this.name.description}${x != undefined ? (size(x) ? `<${mapEach(x.parameters, (y, k) => k.description + "=" + y.toString(false)).join(", ")}>` : "") : "<?>"}`}`;
        } else {
            return `η ${this.name.description}`;
        }
    }
}
class Fields extends Value {
    constructor(public name: symbol, public fields: ResolvedConstructorInfo | undefined, public keepMeUpdated: (fields: Record<symbol, Value>) => void) { super(new FieldData(name, fields)); }
    // sadly, this isn't as useful anymore thanks to the More Names Update.
}
type SomeConstructors = Record<symbol, (ResolvedConstructorInfo | undefined)>;
class BlueprintData extends Data {
    constructor(public constructors: SomeConstructors) { super(); }
    toString(verbose: boolean) {
        const myKeys = Reflect.ownKeys(this.constructors) as symbol[];
        if(verbose) {
            // make the inner items non-verbose
            return `β (${myKeys.map(x => `${x.description}${this.constructors[x] != undefined ? (size(this.constructors[x]) ? `<${mapEach(this.constructors[x]!.parameters, (y, k) => k.description + "=" + y.toString(false)).join(", ")}>` : "") : "<?>"}`).join(", ")})`;
        } else {
            return `β (${myKeys.map(x => `${x.description}${this.constructors[x] != undefined ? (size(this.constructors[x]) ? `<…>` : "") : "<?>"}`).join(", ")})`;
        }
    }
}
class Blueprint extends Value {
    constructor(public constructors: SomeConstructors) { super(new BlueprintData(constructors)); }
    pickConstructor(cons: symbol) {
        if(!(cons in this.constructors)) throw new Error(`This blueprint doesn't have a constructor named ${cons.description}`);
        return new Fields(cons, this.constructors[cons], (fields) => { if(this.constructors[cons] != undefined) this.constructors[cons].parameters = fields; });
    }
    assignableFrom(other: Value) {
        return structurallyAssignable(other, this); // this is part of the United Class Federation, see below
    }
    assignableTo(other: Value): boolean {
        // basically the reverse process of `assignableFrom`
        if(!(other instanceof Signature || other instanceof Blueprint)) return false;
        return structurallyAssignable(this, other); // this is part of the United Class Federation, see below
    }
}

// `Constructor`s, `Specification`s, `Signature`s, and `Blueprint`s are all pretty similar
// but they're also kinda different.
// we really need a way to compare them
// but because they can be recursive, we first need to make sure we don't get stuck in loops
type TypeComparisonPairs = Map<Value, Set<Value>>; // this will store which `Value`s have been compared already
// this function keeps track of which values have been compared
// the `Value` on the left of `TypeComparisonPairs` is what we're comparing, and the `Set<Value>` is what
// it's already been compared to
function comparePair(source: Value, target: Value, seen: TypeComparisonPairs) {
    let targets = seen.get(source);
    if(targets?.has(target)) return true;
    if(!targets) {
        targets = new Set<Value>();
        seen.set(source, targets);
    }
    targets.add(target);
    return false;
}
// might be useful to make this a bit smarter
function compatibleIndexTemplates(actual: QuotedValue, required: QuotedValue): boolean {
    if(actual == required) return true;
    const left = actual.myType.prune(), right = required.myType.prune();
    if(left instanceof Unknown) return left.unifiesWith(right);
    if(right instanceof Unknown) return right.unifiesWith(left);
    if(left instanceof UnitType && right instanceof UnitType) return true;
    return false;
}
// this checks whether constructors are compatible
function compareConstructorMaps(sourceOwner: Value, source: SomeConstructors, targetOwner: Value, target: SomeConstructors, seen: TypeComparisonPairs) {
    if(comparePair(sourceOwner, targetOwner, seen)) return true; // yeah, we got that one already.
    const available = new Set(Reflect.ownKeys(source));
    for(const constructor of Reflect.ownKeys(target) as symbol[]) {
        if(!available.has(constructor)) return false;
        const actualInfo = source[constructor], requiredInfo = target[constructor];
        const actualFields = actualInfo?.parameters, requiredFields = requiredInfo?.parameters;
        const sameDeclaration = sourceOwner instanceof Signature && targetOwner instanceof Signature && sourceOwner.inst.factory == targetOwner.inst.factory;
        if(
            !sameDeclaration
            && actualInfo?.resultIndex
            && requiredInfo?.resultIndex
            && !compatibleIndexTemplates(actualInfo.resultIndex, requiredInfo.resultIndex)
        ) return false;
        // this means that the `target` was a `Blueprint` and didn't give a requirement for the fields
        if(requiredFields == undefined) continue;
        // this means the `source` was a `Blueprint` and doesn't know what its fields are yet
        // meaning that we have to assume it doesn't match
        if(actualFields == undefined) return false;
        // ok, no blue prince. let's get to comparing them.
        if(size(actualFields) != size(requiredFields)) return false;
        for(const i of Reflect.ownKeys(requiredFields)) {
            if(!(actualFields[i as symbol])) return false;
            if(!structurallyAssignable(actualFields[i as symbol]!, requiredFields[i as symbol]!, seen)) return false;
        }
    }
    return true;
}
// some extras for typeclasses!
function compareTCRequirements(actual: TCSignature, required: TCSignature, seen: TypeComparisonPairs = new Map()) {
    if(comparePair(actual, required, seen)) return true; // mhm, got that one already
    const available = new Set(Reflect.ownKeys(actual.requirements));
    for(const method of Reflect.ownKeys(required.requirements) as symbol[]) {
        if(!available.has(method)) return false;
        if(!actual.requirements[method]!.coercesTo(required.requirements[method]!)) return false;
    }
    return true;
}
// main hq of the United Class Federation
function structurallyAssignable(actual: Value, required: Value, seen: TypeComparisonPairs = new Map()): boolean {
    const source = actual.prune(), target = required.prune();
    if(source == target) return true;
    // we already have `unifiesWith` to deal with any `Unknown`s that might be in the way
    if(source instanceof Unknown) return source.unifiesWith(target);
    if(target instanceof Unknown) return target.unifiesWith(source);
    if(target instanceof OverloadTypes && required instanceof Unknown) {
        // super special exception: `OverloadTypes` inside an `Unknown`
        const validOverloads = target.overloadTypes.filter(overload => structurallyAssignable(source, overload, seen));
        if(validOverloads.length) {
            required.binding = (validOverloads.length == 1 ? validOverloads[0]! : new OverloadTypes(validOverloads));
            return true;
        }
    }
    // this table describes ALL the ways that `Constructor`, `Specification`, `Signature`, and `Blueprint`
    // can match up with each other
    if(source instanceof Constructor) {
        if(target instanceof Constructor) {
            return source.cons == target.cons
                && structurallyAssignable(source.signature, target.signature, seen)
                && compatibleIndexTemplates(source.resultIndex, target.resultIndex);
        } else if(target instanceof Specification) {
            return structurallyAssignable(source.signature, target.getSignature(), seen);
        } else if(target instanceof Signature) {
            return structurallyAssignable(source.signature, target, seen);
        } else if(target instanceof Blueprint) {
            return compareConstructorMaps(source.signature, source.signature.constructors, target, target.constructors, seen);
        }
        return false;
    } else if(source instanceof Specification) {
        if(target instanceof Specification) {
            return structurallyAssignable(source.getSignature(), target.getSignature(), seen);
        } else if(target instanceof Signature) {
            return structurallyAssignable(source.getSignature(), target, seen);
        } else if(target instanceof Blueprint) {
            const signature = source.getSignature();
            return compareConstructorMaps(signature, signature.constructors, target, target.constructors, seen);
        }
        return false;
    } else if(source instanceof Signature) {
        if(target instanceof Specification) {
            return structurallyAssignable(source, target.getSignature(), seen);
        } else if(target instanceof Signature) {
            return structurallyAssignable(source.indexType, target.indexType, seen)
                && compareConstructorMaps(source, source.constructors, target, target.constructors, seen);
        } else if(target instanceof Blueprint) {
            return compareConstructorMaps(source, source.constructors, target, target.constructors, seen);
        }
        return false;
    } else if(source instanceof Blueprint) {
        if(target instanceof Blueprint || target instanceof Signature) {
            return compareConstructorMaps(source, source.constructors, target, target.constructors, seen);
        }
        return false;
    }

    // some cases for typeclass stuff too
    if(source instanceof TCConstructor) {
        if(target instanceof TCConstructor) {
            return structurallyAssignable(source.signature, target.signature, seen)
                && compareTCRequirements(source.tcSignature, target.tcSignature, seen);
        } else if(target instanceof TCSpecification) {
            return target.accepts(source, seen);
        } else if(target instanceof TCSignature) {
            return compareTCRequirements(source.tcSignature, target, seen);
        }
        return false;
    } else if(source instanceof TCSpecification) {
        if(target instanceof TCSpecification) {
            return compareTCRequirements(source.getSignature(), target.getSignature(), seen);
        } else if(target instanceof TCSignature) {
            return compareTCRequirements(source.getSignature(), target, seen);
        }
        return false;
    } else if(source instanceof TCSignature) {
        if(target instanceof TCSignature) {
            return compareTCRequirements(source, target, seen);
        }
        return false;
    }

    // fall back to normal assignability
    return source.assignableTo(target);
}

// these fields are cool and all, but right now they're kinda pointless
// let's add a way to access them!
// it will expect a particular `Constructor`, because otherwise how do you dereference stuff
class Destructure extends Expression {
    constructor(public obj: Expression, public rebind: Record<symbol, symbol>, public then: Expression) { super(); }
    toString() { return "χ " + this.obj.toString(); }
    checkExprType(env: Environment) {
        // check the type of the object being destructured...
        const obj = this.obj.checkExprType(env).prune();
        let fieldTypes: Record<symbol, Value>, fieldNames: symbol[];
        // ... and see if it's a `Constructor` or a `Fields`
        if(obj instanceof Constructor) {
            // a known constructor already has a complete field signature
            fieldTypes = obj.signature.constructors[obj.cons]!.parameters;
            fieldNames = Reflect.ownKeys(fieldTypes) as symbol[];
        } else if(obj instanceof Fields) {
            // we don't fully know which fields this has
            // we can kinda infer it from `rebind`, but not totally
            fieldTypes = obj.fields?.parameters ?? {};
            for(const name of Reflect.ownKeys(this.rebind) as symbol[]) {
                if(!(name in fieldTypes)) fieldTypes[name] = new Unknown(name);
            }
            if(obj.fields != undefined) obj.fields.parameters = fieldTypes;
            obj.keepMeUpdated(fieldTypes);
            fieldNames = Reflect.ownKeys(fieldTypes) as symbol[];
        } else {
            throw new Error(`${this.obj.toString()} does not have fields, it is: ${obj.toString()}`);
        }
        // bind known fields
        const table: SymTable = {};
        for(const name of fieldNames) {
            const fieldType = fieldTypes[name]!;
            table[this.rebind[name] || name] = new OpaqueValue(name.description ?? name.toString(), () => fieldType.tryNormalize());
        }
        const innerEnv = new Environment(env, table);
        return this.then.checkExprType(innerEnv);
    }
    evalExpr(env: Environment) {
        // to evaluate `Destructure`, first evaluate the object
        const obj = this.obj.evalExpr(env);
        if(!(obj instanceof Obj)) throw new Error(`${this.obj.toString()} is not an object, it is: ${obj.getType().toString()}`);
        // bind each field...
        const table: SymTable = {};
        mapEach(obj.fields, (t, k) => {
            // add the field under the given name
            table[this.rebind[k] || k] = t;
        });
        const innerEnv = new Environment(env, table);
        return this.then.evalExpr(innerEnv);
    }
}

// great! but this isn't very useful when we don't already know the object's type
// it would be better if there was some way to run a different thing depending on which constructor was used
// in fact, pattern matching is pretty essential, so let's try to implement it!
class Pattern extends Expression {
    constructor(public object: Expression, public bindTo: symbol | undefined, public cases: Record<symbol, Expression>) { super(); }
    toString() { return `μ ${this.object.toString()}`; }
    checkExprType(env: Environment) {
        const myCases = Reflect.ownKeys(this.cases) as symbol[];
        if(!myCases.length) throw new Error(`No cases in pattern for ${this.object.toString()}`);
        const type = this.object.checkExprType(env).prune();
        // determine which constructors are valid, required, and selected.
        let validConstructors: Set<symbol> | undefined;
        let requiredConstructors: symbol[] | undefined;
        // plus some other stuff.
        let blueprint: Blueprint | undefined;
        if(type instanceof Unknown) {
            // attempt to bind `type` to an appropriate `Blueprint`
            // the inner fields will be temporarily replaced by nothings
            const fields: SomeConstructors = {};
            for(const c of myCases) fields[c] = undefined;
            const bp = new Blueprint(fields);
            blueprint = bp;
            type.bind(bp);
        } else if(type instanceof Constructor) {
            validConstructors = new Set(Reflect.ownKeys(type.signature.constructors) as symbol[]);
            requiredConstructors = [type.cons];
        } else if(type instanceof Specification) {
            validConstructors = new Set(Reflect.ownKeys(type.factory.constructors) as symbol[]);
            requiredConstructors = [...validConstructors];
        } else if(type instanceof Blueprint) {
            // luckily we already have a way to handle blueprints
            blueprint = type;
            for(const cons of myCases) {
                // add any missing cases
                if(!(cons in blueprint.constructors)) {
                    blueprint.constructors[cons] = undefined;
                }
            }
        } else {
            throw new Error(`${this.object.toString()} is not pattern-matchable, it is: ${type.toString()}`);
        }
        // check for duplicate and invalid arms
        const seen = new Set<symbol>();
        for(const arm of myCases) {
            if(seen.has(arm)) throw new Error("Duplicate case");
            seen.add(arm);
            if(validConstructors && !validConstructors.has(arm)) {
                throw new Error(`Invalid constructor: ${arm.description}`);
            }
        }
        // check exhaustiveness
        for(const cons of requiredConstructors ?? []) {
            if(!seen.has(cons)) {
                throw new Error(`Non-exhaustive match: missing ${cons.description}`);
            }
        }
        // type-check all branches
        const branchResults = myCases.map(arm => {
            // for each branch, we know what the type of the match expression is whatever the case is
            // how we deal with that depends on what the expression is to begin with
            // for a `Specification`, we want to create a `Constructor` of the appropriate type,
            // for a `Constructor` we make a specialized `Constructor`, etc...
            let narrowedType: Value;
            if(type instanceof Specification) {
                const signature = type.getSignature();
                narrowedType = new Constructor(signature, arm, signature.constructors[arm]!.resultIndex);
            } else if(type instanceof Constructor) {
                const resultIndex = type.cons == arm ? type.resultIndex : type.signature.constructors[arm]!.resultIndex;
                narrowedType = new Constructor(type.signature, arm, resultIndex);
            } else if(blueprint) {
                narrowedType = blueprint.pickConstructor(arm);
            } else {
                narrowedType = type;
            }
            const newEnv = this.bindTo
            ? env.and(this.bindTo, new OpaqueValue(this.bindTo.description!, () => narrowedType))
            : this.object instanceof Identifier
            ? env.and(this.object.name, new OpaqueValue(this.object.name.description!, () => narrowedType))
            : env;
            return this.cases[arm]!.checkExprType(newEnv);
        });
        // if we already know what the constructor is, we can infer the result more precisely
        const results = type instanceof Constructor ? [branchResults[myCases.indexOf(type.cons)]!] : branchResults;
        // generalize the result types as necessary
        let resultType = results[0]!;
        results.slice(1).forEach((bodyType) => {
            // this is going to be pretty similar to `Constructor.checkExprType`
            const actual = bodyType.prune(), expected = resultType.prune();
            if(actual instanceof Unknown) {
                if(expected instanceof Unknown) {
                    if(actual != expected) actual.bind(expected);
                    return; // yay!
                }
                const common = expected.tryGeneralize();
                if(actual != common) actual.bind(common);
                resultType = common;
                return;
            } else if(!bodyType.coercesTo(resultType)) {
                const generalized = resultType.tryGeneralize();
                if(bodyType.coercesTo(generalized)) {
                    resultType = generalized;
                } else if(resultType instanceof OverloadTypes) {
                    // if there are already multiple overloads, only add a new one
                    // if it doesn't collide with any existing ones
                    resultType.overloadTypes = uniqueTypes([...resultType.overloadTypes, bodyType]);
                } else {
                    resultType = new OverloadTypes([resultType, bodyType]);
                }
            }
        });
        return resultType;
    }
    evalExpr(env: Environment) {
        // this is comically short compared to the monstrosity above it
        const object = this.object.evalExpr(env);
        if(!(object instanceof Obj)) throw new Error(`${this.object.toString()} is not an object, it is: ${object.toString()}`);
        const arm = this.cases[object.cons];
        if(!arm) throw new Error(`The constructor ${object.cons.description} didn't match any arm`);
        // evaluate the appropriate arm, and add the match symbol so the arm can see it
        return arm.evalExpr(
            this.bindTo ? env.and(this.bindTo, object)
            : this.object instanceof Identifier ? env.and(this.object.name, object)
            : env
        );
    }
}

// going to add a convenient helper for constructing generic types
// the long way to do it would be like this:
/*const list = new Lambda(S("T"), new Let(S("list"), new Factory(
    S("List"), () => ({
        [S("nil")]: [],
        [S("cons")]: [new Identifier(S("T")), new Identifier(S("list"))]
    })
), new Identifier(S("list"))));
const makeMeANewList = () => new Call(list, new Literal(new Unknown(S("T"))));
const someBools = new Construct(makeMeANewList(), S("cons"), [
    _false, new Construct(makeMeANewList(), S("cons"), [
        _true, new Construct(makeMeANewList(), S("nil"), [])
    ])
]);*/
// but I think that can be automated a bit
class GenericClass extends Expression {
    lambda: Lambda;
    constructors: Record<symbol, ConstructorInfo>;
    constructor(
        public classMarker: symbol,
        public genericMarkers: symbol[],
        constructors: Record<symbol, SomeConstructorInfo>,
        public indexType: Expression = new Literal(new UnitType())
    ) {
        super();
        this.constructors = withEach(constructors, fillIndex);
        // slurp up the generics one by one...
        let counter = 1, lambda = new Lambda(genericMarkers.at(-1)!, new Let(classMarker, new Factory(this.uppercaseName, this.constructors, indexType), new Identifier(classMarker)));
        while(counter < genericMarkers.length) {
            counter++;
            lambda = new Lambda(genericMarkers.at(-counter)!, lambda);
        }
        this.lambda = lambda;
    }
    private get uppercaseName() { return this.classMarker.description![0]!.toUpperCase() + this.classMarker.description!.slice(1); }
    toString() { return `Ω ${this.uppercaseName}<${this.genericMarkers.map(x => x.description).join(", ")}>`; }
    desugar() { return this.lambda; }
    makeMeANewOne() {
        // ...then resolve them in the opposite order
        let counter = 1, result = new Call(this.lambda, new Literal(new Unknown(this.genericMarkers[0]!)));
        while(counter < this.genericMarkers.length) {
            result = new Call(result, new Literal(new Unknown(this.genericMarkers[counter]!)))
            counter++;
        }
        return result;
    }
    checkExprType(env: Environment) {
        return this.makeMeANewOne().checkExprType(env);
    }
    evalExpr(env: Environment) {
        return this.makeMeANewOne().evalExpr(env);
    }
}

// ok time for another layer of abstraction... TYPECLASSES!
// they are not classes. and also aren't really types. they're more like interfaces.
// they define named fields that a class can implement
// actually, typeclasses *are* a lot like classes... which means I'll be making basically the same toolchain again
class TCSigData extends Data {
    constructor(public id: string, public requirements: Record<symbol, Value>) { super(); }
    toString(verbose: boolean) {
        const myKeys = Reflect.ownKeys(this.requirements) as symbol[];
        if(verbose) {
            return `Ր ${this.id} (${myKeys.map(x => `${x.description}<${this.requirements[x]!.toString(false)}>`).join(", ")})`;
        } else {
            return `Ր ${this.id} (${myKeys.map(x => `${x.description}<…>`).join(", ")})`;
        }
    }
}
class TCSignature extends Value {
    constructor(public id: string, public requirements: Record<symbol, Value>, public inst: TCSpecification) { super(new TCSigData(id, requirements)); }
    assignableTo(other: Value) {
        return structurallyAssignable(this, other);
    }
}
class TCData extends Data {
    constructor(public id: string, public requirements: Record<symbol, Expression>, public context: Environment) { super(); }
    toString() { return "Ը"; }
}
class Typeclass extends Value {
    private cache?: Value;
    constructor(public factory: TypeclassFactory, public context: Environment) {
        super(new TCData(factory.id, factory.requirements, context), () => {
            if(!this.cache) this.cache = factory.checkExprType(context);
            return this.cache;
        });
    }
    assignableTo(other: Value) {
        return other instanceof Typeclass && this.context == other.context && this.factory == other.factory;
    }
}
class TCSpecification extends Value {
    constructor(public factory: TypeclassFactory, public context: Environment, public getSignature: () => TCSignature) { super(new Mystery(factory.id)); }
    toString() { return "Թ " + this.factory.id; }
    assignableTo(other: Value) {
        return structurallyAssignable(this, other);
    }
    for(classType: Value) {
        const normalized = classType instanceof Signature ? classType.inst : classType.tryNormalize();
        return this.factory.checkExprType(this.context, normalized);
    }
    accepts(implementation: TCConstructor, seen: TypeComparisonPairs = new Map()) {
        const required = this.for(implementation.signature.inst);
        return required instanceof TCSignature && compareTCRequirements(implementation.tcSignature, required, seen);
    }
}
class Self extends Value {
    constructor(public name: symbol) {
        super(new Mystery(name.description));
    }
    toString() {
        return "$";
    }
    assignableTo(other: Value) {
        return other instanceof Self && this.name == other.name;
    }
}
class TypeclassFactory extends Expression {
    // typeclasses are actually a lot like classes
    // maybe that's the reason for the name...
    constructor(public id: string, public classMarker: symbol | undefined, public requirements: Record<symbol, Expression>) { super(); }
    toString() { return "Ֆ " + this.id; }
    checkExprType(env: Environment, classType?: Value) {
        const ctor = this.requirements;
        const myKeys = Reflect.ownKeys(ctor) as symbol[];
        const requirements: Record<symbol, Value> = {};
        // optionally, an explicit type for the placeholder can be passed in
        // (this is what `TCSpecification.for` does)
        const markerType = classType ?? (this.classMarker ? new Self(this.classMarker) : new Unknown(Unknown.nextMetavariable()));
        const requirementEnv = this.classMarker
            ? env.and(this.classMarker, new OpaqueValue(this.classMarker.description!, () => markerType))
            : env;
        for(const key of myKeys) {
            requirements[key] = ctor[key]!.checkExprType(requirementEnv).tryNormalize();
        }
        const s = new TCSignature(this.id, requirements, new TCSpecification(this, env, () => s));
        return s;
    }
    evalExpr(env: Environment) {
        return new Typeclass(this, env);
    }
}
// just like regular classes have `Construct`, which creates an `Obj`...
// typeclasses have `Implement`, which creates an `Implementation`
// we really are just redoing the entire object toolchain huh
// well at least it'll probably be easier this time
class TCConsData extends Data {
    constructor(public signature: Signature, public tcSignature: TCSignature) { super(); }
    toString() { return "impl for " + this.signature.toString(); }
}
class TCConstructor extends Value {
    constructor(public signature: Signature, public tcSignature: TCSignature) { super(new TCConsData(signature, tcSignature), () => this.tcSpec); }
    get tcSpec() { return this.tcSignature.inst; } // a handy helper
    assignableTo(other: Value) {
        return structurallyAssignable(this, other);
    }
}
class ImplementationData extends Data {
    // an implementation of a typeclass
    constructor(public typeclass: Typeclass, public cls: Class, public implementation: Record<symbol, Value>) { super(); }
    toString() {
        const myKeys = Reflect.ownKeys(this.implementation) as symbol[];
        return `չ (${myKeys.map(x => `${x.description}<${this.implementation[x]!.toString()}>`).join(", ")})`;
    }
}
class Implementation extends Value {
    constructor(public typeclass: Typeclass, public cls: Class, public implementation: Record<symbol, Value>, public specializedSignature: TCSignature) {
        super(new ImplementationData(typeclass, cls, implementation), () => {
            const signature = cls.getType();
            if(!(signature instanceof Signature)) throw new Error("Object's class does not have a valid signature");
            return new TCConstructor(signature, this.specializedSignature);
        });
    }
}
class Implement extends Expression {
    constructor(public typeclass: Expression, public cls: Expression, public implementation: Record<symbol, Expression>) { super(); }
    toString() { return `չ`; }
        checkExprType(env: Environment) {
        // check all the relevant types...
        const signature = this.cls.checkExprType(env), signatureX = this.typeclass.checkExprType(env);
        if(signature instanceof Unknown) {
            throw new Error("Implement for unknown class is not implemented yet");
        }
        if(!(signature instanceof Signature)) throw new Error(`${this.cls.toString()} doesn't have a class signature`);
        if(signatureX instanceof Unknown) {
            throw new Error("Implement unknown typeclass is not implemented yet");
        }
        if(!(signatureX instanceof TCSignature)) throw new Error(`${this.typeclass.toString()} doesn't have a typeclass signature`);
        // specialize the typeclass signature
        // since we now know which `Specification` we're dealing with
        const specialized = signatureX.inst.for(signature.inst);
        if(!(specialized instanceof TCSignature)) {
            throw new Error(`Could not specialize typeclass ${signatureX.id} for ${signature.id}`);
        }
        // temporarily add this to its own env so that it can see itself for recursion
        const selfInstance = new TCConstructor(signature, specialized);
        const name = `impl for ${signature.id}`;
        const newEnv = env.and(Symbol(name), new OpaqueValue(name, () => selfInstance));
        // ensure that the given implementation implements exactly what is called for
        const fields = Reflect.ownKeys(this.implementation) as symbol[];
        const required = Reflect.ownKeys(specialized.requirements) as symbol[];
        for(const field of required) {
            if(!(field in this.implementation)) throw new Error(`Missing implementation for ${field.description}`);
        }
        for(const field of fields) {
            if(!(field in specialized.requirements)) throw new Error(`The typeclass doesn't require a property called ${field.description}`);
        }
        for(const field of required) {
            const expected = specialized.requirements[field]!;
            const actual = this.implementation[field]!.checkExprType(newEnv);
            if(!actual.coercesTo(expected)) {
                throw new Error(`Incorrect implementation of ${signatureX.id}.${field.description} (expected ${expected.toString()} but got ${actual.toString()})`);
            }
        }
        return selfInstance;
    }
    evalExpr(env: Environment) {
        // get all the relevant info
        const cls = this.cls.evalExpr(env).tryUnwrap();
        if(!(cls instanceof Class)) throw new Error(`${this.cls.toString()} is not a class`);
        const typeclass = this.typeclass.evalExpr(env).tryUnwrap();
        if(!(typeclass instanceof Typeclass)) throw new Error(`${this.typeclass.toString()} is not a typeclass`);
        const classSignature = cls.getType();
        if(!(classSignature instanceof Signature)) throw new Error("Object's class does not have a valid signature");
        const tcSignature = typeclass.getType();
        if(!(tcSignature instanceof TCSignature)) throw new Error("Object's typeclass does not have a valid signature");
        const specialized = tcSignature.inst.for(classSignature.inst);
        if(!(specialized instanceof TCSignature)) throw new Error(`Could not specialize typeclass ${tcSignature.id} for ${classSignature.id}`);
        // yeah it's backpatching time again!!
        // this is necessary because a lot of types compare themselves recursively
        const selfType = new TCConstructor(classSignature, specialized);
        const selfName = Symbol(`self ${classSignature.id}`);
        const implementationEnv = env.and(
            selfName,
            new OpaqueValue(selfName.description!, () => selfType)
        );

        // add some explicit type declarations to help the type checker
        const required = Reflect.ownKeys(specialized.requirements) as symbol[];
        const impls: SymTable = {};
        for(const field of required) {
            const rawValue = this.implementation[field]!.evalExpr(implementationEnv);
            const declaredType = specialized.requirements[field]!.tryNormalize();
            impls[field] = new TypeDeclaration(rawValue, declaredType);
        }
        const result = new Implementation(typeclass, cls, impls, specialized);
        implementationEnv.bindings[selfName] = result;
        return result;
    }
}

// call a method from a typeclass
class Invoke extends Expression {
    constructor(public instance: Expression, public method: symbol) { super(); }
    toString() { return `${this.instance.toString()}.${this.method.description}`; }
    checkExprType(env: Environment) {
        const instanceType = this.instance.checkExprType(env).prune();
        if(!(instanceType instanceof TCConstructor)) throw new Error(`${this.instance.toString()} is not an implementation, it is: ${instanceType.toString()}`);
        const methodType = instanceType.tcSignature.requirements[this.method];
        if(!methodType) throw new Error(`${this.instance.toString()} does not have an implementation for ${this.method.description}`);
        return methodType;
    }
    evalExpr(env: Environment) {
        const instance = this.instance.evalExpr(env);
        if(!(instance instanceof Implementation)) throw new Error(`${this.instance.toString()} is not an implementation record, it is: ${instance.toString()}`);
        const method = instance.implementation[this.method];
        if(!method) throw new Error(`${this.instance.toString()} does not have an implementation for ${this.method.description}`);
        return method;
    }
}

// ok, the basics of typeclasses are in place.
// but you know what would be really cool? automatically finding an appropriate typeclass in the environment and using it
// that would be epic
// correction: that *will* be epic and I am about to do it
// first, I need something similar to `Blueprint` that can hold multiple possible overloads until one is picked
class OverloadTypesData extends Data {
    constructor(public overloadTypes: Value[]) { super(); }
    toString(verbose = true) { return `${this.overloadTypes.length} overloads${verbose ? ` (${this.overloadTypes.map(x => x.toString()).join(", ")})` : ""}`; }
}
class OverloadTypes extends Value {
    constructor(public overloadTypes: Value[]) { super(new OverloadTypesData(overloadTypes)); }
    // coercion *can* work on overloads, but every possible overload type has to work
    assignableTo(target: Value) {
        return this.overloadTypes.length > 0 && this.overloadTypes.every(type => type.coercesTo(target));
    }
    assignableFrom(source: Value) {
        return this.overloadTypes.length > 0 && this.overloadTypes.every(type => source.coercesTo(type));
    }
}
// of course, those will need to be handled in other expressions...
// and unlike `Blueprint`, they can remain even at runtime
// which means there will need to be a separate class to handle the runtime version... ugh
class OverloadsData extends Data {
    constructor(public overloads: Value[]) { super(); }
    toString(verbose = true) { return `${this.overloads.length} overloads${verbose ? ` (${this.overloads.map(x => x.toString()).join(", ")})` : ""}`; }
}
class Overloads extends Value {
    constructor(public overloads: Value[]) { super(new OverloadsData(overloads)); }
    tryEvery(arg: Value) {
        // the normal `Call.evalExpr()` flow goes like this:
        /*const func = ..., arg = ...;
        if(!(func instanceof Func)) throw new Error(`${this.func.toString()} is not callable, it is: ${func.toString()}`);
        const newEnv = func.context.and(func.lambda.argument, arg);
        return func.lambda.body.evalExpr(newEnv);*/
        // so we'll basically do that but on every candidate
        if(!this.overloads.length) throw new Error("No overloads to evaluate");
        const valid = this.overloads.flatMap(overload => {
            const o = overload.tryUnwrap();
            if(!(o instanceof Func)) return [];
            if(!(arg.getType().coercesTo((o.getType() as FuncType).argType))) return [];
            const newEnv = o.context.and(o.lambda.argument, arg);
            return [o.lambda.body.evalExpr(newEnv)];
        });
        if(!valid.length) {
            throw new Error(`No runtime overload accepts an argument of type ${arg.getType().toString()}`);
        }
        return (valid.length == 1 || valid.every((o) => o.assignableTo(valid[0]!))) ? valid[0]! : new Overloads(valid);
    }
}

class InvokeAuto extends Expression {
    constructor(public typeclass: Expression, public method: symbol) { super(); }
    toString() { return `${this.typeclass.toString()}.${this.method.description}`; }
    checkExprType(env: Environment) {
        const tc = this.typeclass.checkExprType(env);
        if(!(tc instanceof TCSignature)) throw new Error(`${this.typeclass.toString()} does not have a typeclass signature, it is: ${tc.toString()}`);
        const variables = Reflect.ownKeys(env.all()) as symbol[];
        const instances = [...new Set(variables.flatMap(v => {
            const value = env.get(v).getType().prune();
            return value instanceof TCConstructor && value.tcSpec.factory == tc.inst.factory && value.tcSignature.requirements[this.method] != undefined ? [value] : [];
        }))];
        if(!instances.length) throw new Error(`Didn't find any instances for ${tc.id}.${this.method.description} in ${env.toString()}`); 
        // get the method type! return all overloads if there are multiple
        const methodTypes = instances.map(i => i.tcSignature.requirements[this.method]!);
        return methodTypes.length == 1 ? methodTypes[0]! : new OverloadTypes(methodTypes);
    }
    evalExpr(env: Environment) {
        const tc = this.typeclass.evalExpr(env);
        if(!(tc instanceof Typeclass)) throw new Error(`${this.typeclass.toString()} is not a typeclass, it is: ${tc.toString()}`);
        const variables = Reflect.ownKeys(env.all()) as symbol[];
        const instances = [...new Set(variables
            .map(v => env.get(v))
            .filter(value =>
                value instanceof Implementation &&
                value.typeclass.factory == tc.factory &&
                value.implementation[this.method] != undefined
            ))] as Implementation[];
        if(!instances.length) throw new Error(`During runtime, didn't find any instances in ${env.toString()}`);
        // get the method! TODO: return all overloads if there are multiple
        const methods = instances.map(i => i.implementation[this.method]!);
        return methods.length == 1 ? methods[0]! : new Overloads(methods);
    }
}

// we're so close to starting to make propositions!!
// however, a lot of propositions involve expressions... but in their TYPE!!
// that means expressions need to be types now I guess
class QuotedTypeData extends Data {
    constructor(public innerType: Value) { super(); }
    toString() { return `⟦${this.innerType.toString()}⟧`; } // check out these fancy brackets I found on the interwebs
}
class QuotedType extends Value {
    constructor(public innerType: Value) { super(new QuotedTypeData(innerType)); }
    assignableTo(other: Value) { return other instanceof QuotedType && this.innerType.coercesTo(other.innerType); }
}
class QuotedValueData extends Data {
    constructor(public expression: Expression, public context: Environment, public innerType: Value) { super(); }
    toString() { return `"${this.expression.toString()}"`; }
}
class QuotedValue extends Value {
    myType: Value;
    constructor(public expression: Expression, public context: Environment) {
        const myType = expression.checkExprType(context);
        super(new QuotedValueData(expression, context, myType), () => new QuotedType(myType));
        this.myType = myType;
    }
}

// a literal expression that we're holding without evaluating it
// this allows expressions themselves to be used as types... woah...
class Quote extends Expression {
    constructor(public expression: Expression) { super(); }
    toString() { return `"${this.expression.toString()}"`; }
    capture(env: Environment) {
        return new QuotedValue(this.expression, env);
    }
    checkExprType(env: Environment) { return this.capture(env).getType(); }
    evalExpr(env: Environment) { return this.capture(env); }
}
// opposite of `Quote`.
class Evaluate extends Expression {
    constructor(public quote: Expression) { super(); }
    toString() { return `eval(${this.quote.toString()})`; }
    checkExprType(env: Environment) {
        const code = this.quote.checkExprType(env).prune().tryUnwrap();
        if(!(code instanceof QuotedType)) throw new Error(`${this.quote.toString()} is not quoted code, it is: ${code.toString()}`);
        return code.innerType;
    }
    evalExpr(env: Environment) {
        const code = this.quote.evalExpr(env).tryUnwrap();
        if(!(code instanceof QuotedValue)) throw new Error(`${this.quote.toString()} did not evaluate to a quoted value`);
        return code.expression.evalExpr(code.context);
    }
}

// now that we have index types, there has to be a way to actually extract them
class Index extends Expression {
    constructor(public obj: Expression) { super(); }
    toString() { return `(${this.obj.toString()}).index`; }
    checkExprType(env: Environment) {
        const objType = this.obj.checkExprType(env).prune().tryUnwrap();
        if(objType instanceof Constructor) return objType.signature.indexType;
        else if(objType instanceof Signature) return objType.indexType;
        else if(objType instanceof Specification) return objType.getSignature().indexType;
        else if(objType instanceof Unknown) return new Unknown(Unknown.nextMetavariable());
        else throw new Error(`Couldn't find an index type on ${this.obj.toString()}, it is: ${objType.toString()}`);
    }
    evalExpr(env: Environment) {
        const obj = this.obj.evalExpr(env).tryUnwrap();
        if(!(obj instanceof Obj)) throw new Error(`${this.obj.toString()} is not an object, it is: ${obj.toString()}`);
        return obj.index.expression.evalExpr(obj.index.context);
    }
}

// time for some advanced index typing
// this value is a wrapper around `Signature` that also specifies the `QuotedValue` that it should have
class IndexedTypeData extends Data {
    constructor(public signature: Signature, public index: QuotedValue) { super(); }
    toString() { return this.signature.toString() + " with index " + this.index.toString(); }
}
class IndexedType extends Value {
    constructor(public signature: Signature, public index: QuotedValue) {
        super(new IndexedTypeData(signature, index));
    }
}

/////////////////////////////////////////////////////////////////////////////////////
// this area will be used to run tests.
// first, defining some variables...
const S = Symbol.for;

const letTest = new Let(
    S("foo"), new OpaqueExpr("cat", new OpaqueType("animal")),
    new Identifier(S("foo"))
);
letTest.debug(); / ✦ cat : ✦ animal /
// but what happens when something is defined to be itself?
const myselfTest = new Let(S("myself"), new Identifier(S("myself")), new Identifier(S("myself")));
myselfTest.debug(); / ✦ myself : ? myself /
// it turns out that it... kinda just works. weird...

// let's test defining a function!
const lambdaTest = new Lambda(S("x"), new Identifier(S("x")));
lambdaTest.debug(); / λ : ? x → ? x /
const callingTest = new Call(lambdaTest, new OpaqueExpr("cat", new OpaqueType("animal")));
callingTest.debug(); / ✦ cat : ✦ animal /
const callingTest2 = new Let(
    S("id"), lambdaTest,
    new Call(new Identifier(S("id")), new OpaqueExpr("cat", new OpaqueType("animal")))
);
callingTest2.debug(); / ✦ cat : ✦ animal /

// some more complicated functions...
// this one takes two arguments then returns the first
const firstOne = new Lambda(S("x"), new Lambda(S("y"), new Identifier(S("x"))));
firstOne.debug(); / λ : ? x → ? y → ? x /
// while this one takes two arguments and returns the second
const secondOne = new Lambda(S("x"), new Lambda(S("y"), new Identifier(S("y"))));
secondOne.debug(); / λ : ? x → ? y → ? y /
// let's see how they specialize when given an argument...
const partialApplication1 = new Call(firstOne, new OpaqueExpr("cat", new OpaqueType("animal")));
partialApplication1.debug(); / λ : ? y → ✦ animal /
const partialApplication2 = new Call(secondOne, new OpaqueExpr("cat", new OpaqueType("animal")));
partialApplication2.debug(); / λ : ? y → ? y /
// ... and when they're fully applied...
const fullApplication1 = new Call(partialApplication1, new OpaqueExpr("triangle", new OpaqueType("shape")));
fullApplication1.debug(); / ✦ cat : ✦ animal /
const fullApplication2 = new Call(partialApplication2, new OpaqueExpr("triangle", new OpaqueType("shape")));
fullApplication2.debug(); / ✦ triangle : ✦ shape /
// everything works as desired!
// but this one doesn't:
const callMeOnMe = new Lambda(
    S("f"), new Call(new Identifier(S("f")), new Identifier(S("f")))
);
callMeOnMe/*.debug()*/; / Binding ? f to itself in ι f will cause an infinite loop /

// what happens when you call a function recursively?
const onMe = new Let(
    S("I'm going to loop myself!"), new Lambda(
        S("x"), new Call(new Identifier(S("I'm going to loop myself!")), new Identifier(S("x")))
    ),
    new Identifier(S("I'm going to loop myself!"))
);
onMe.debug(); / λ : ? x → † 2 /; // returns an `Unknown` because the result type cannot be determined

// try making some booleans
const bool = new Factory(("Bool"), ({[S("true")]: {parameters: {}}, [S("false")]: {parameters: {}}}));
bool.debug(); / Λ : Γ Bool (true, false) /
const _true = new Construct(bool, S("true"), {});
_true.debug(); / Θ : Ξ true : Δ Bool /
const _false = new Construct(bool, S("false"), {});
_false.debug(); / Θ : Ξ false : Δ Bool /

// and what about a class to hold a bool?
const boolHolder = new Factory(("BoolHolder"), ({[S("mk")]: {parameters: {[S("held")]: bool}}}));
boolHolder.debug(); / Λ : Γ BoolHolder (mk<held=Γ Bool (true, false)>) /
const falseHeld = new Construct(boolHolder, S("mk"), {[S("held")]: bool});
falseHeld.debug(); / Θ <held=Θ : Ξ false : Δ Bool> : Ξ mk : Δ BoolHolder /
// let's make a function that encloses bools
const hold = new Lambda(S("b"), new Construct(
    boolHolder, S("mk"), {[S("held")]: new Identifier(S("b"))}
));
hold.debug(); / λ : Δ Bool → Ξ mk : Δ BoolHolder /

// classes are first-class objects now! check this one out:
const callMkTrueOnIt = new Lambda(S("it"), new Construct(
    new Identifier(S("it")),
    S("mk"),
    {[S("held")]: _true}
));
// this works, and automagically infers the needed type (the number here is just an arbitrary ID)
callMkTrueOnIt.debug(); / λ : Γ † 4 (mk<held=Ξ true : Δ Bool>) → Ξ mk : Δ † 4 /
new Call(callMkTrueOnIt, boolHolder).debug(); / Θ <Θ : Ξ true : Δ Bool> : Ξ mk : Δ BoolHolder /

// how 'bout another type? here's a few `Maybe`s for ya, straight out of Haskell
// this is a lambda that returns a factory... a factory factory if you will
const maybe = new Lambda(S("T"), new Factory(
    "Maybe", {
        [S("nothing")]: {parameters: {}},
        [S("just")]: {parameters: {[S("item")]: new Identifier(S("T"))}}
    }
));
maybe.debug(); / λ : ? x → Γ Maybe (nothing, just<item=? x>) /
const callMeMaybe = new Construct(new Call(maybe, bool), S("just"), {[S("item")]: _true});
callMeMaybe.debug(); / Θ <item=Θ : Ξ true : Δ Bool> : Ξ just : Δ Maybe /
// it works! but it's kind of annoying to pass a parameter like that...
// what if I'm lazy and don't want to add another `Call` every time I want to make a `Maybe`?
// future rivu update: this test looks a little out of place now because the way I previously created it
// has now been superseded by a new syntax
const anotherMaybe = new GenericClass(S("anotherMaybe"), [S("T")], ({
    [S("nothing")]: {parameters: {}},
    [S("just")]: {parameters: {[S("item")]: new Identifier(S("T"))}}
}));
anotherMaybe.debug(); / Λ : Γ AnotherMaybe (nothing, just<item=? T>) /
const callMeAgain = new Construct(anotherMaybe, S("just"), {[S("item")]: _false});
callMeAgain.debug(); / Θ <item=Θ : Ξ false : Δ Bool> : Ξ just : Δ AnotherMaybe /; // tada! `anotherMaybe` infers the type!
const callOneMoTime = new Construct(anotherMaybe, S("just"), {[S("item")]: lambdaTest});
callOneMoTime.debug(); / Θ <item=λ : ? x → ? x> : Ξ just : Δ AnotherMaybe /; // it automatically works!

// just for fun, what about a loopy type?
const nat = new Let(S("nat"), new Factory(
    "Nat", {
        [S("zero")]: {parameters: {}},
        [S("succ")]: {parameters: {[S("pred")]: new Identifier(S("nat"))}}
    }
), new Identifier(S("nat")));
nat.debug(); / Λ : Γ Nat (zero, succ<pred=*Γ Nat (zero, succ<…>)>) /
const _0 = new Construct(nat, S("zero"), {});
_0.debug(); / Θ : Ξ zero : Δ Nat /
const _1 = new Construct(nat, S("succ"), {[S("pred")]: _0});
_1.debug(); / Θ <pred=Θ : Ξ zero : Δ Nat> : Ξ succ : Δ Nat /
const _2 = new Construct(nat, S("succ"), {[S("pred")]: _1});
_2.debug(); / Θ <pred=Θ <pred=Θ : Ξ zero : Δ Nat> : Ξ succ : Δ Nat> : Ξ succ : Δ Nat /

// let's try getting some fields!
const basicClass = new Construct(boolHolder, S("mk"), {[S("held")]: _true});
basicClass.debug(); / Θ <held=Θ : Ξ true : Δ Bool> : Ξ mk : Δ BoolHolder /
const soTrue = new Destructure(basicClass, {}, new Identifier(S("held")));
soTrue.debug(); / Θ : Ξ true : Δ Bool /
const not = new Lambda(S("b"), new Pattern(new Identifier(S("b")), undefined, {
    [S("true")]: _false,
    [S("false")]: _true
}));
not.debug(); / λ : β (true<?>, false<?>) → Δ Bool /
const flipIt = new Call(not, _true);
flipIt.debug(); / Θ : Ξ false : Δ Bool /

// what happens if I try to dereference a pattern?
const numberOrZero = new Lambda(S("n"), new Pattern(new Identifier(S("n")), undefined, {
    [S("nothing")]: _0,
    [S("just")]: new Destructure(new Identifier(S("n")), {[S("item")]: S("item")}, new Identifier(S("item")))
}));
numberOrZero.debug(); / λ : β (nothing<?>, just<item=*Δ Nat>) → Δ Nat /
const nothin = new Call(numberOrZero, new Construct(anotherMaybe, S("nothing"), {}));
nothin.debug(); / Θ : Ξ zero : Δ Nat /
const justOne = new Call(numberOrZero, new Construct(anotherMaybe, S("just"), {[S("item")]: _1}));
justOne.debug(); / Θ <pred=Θ : Ξ zero : Δ Nat> : Ξ succ : Δ Nat /

// the most complex function I've written yet.
const isItEven = new Let(S("is it even?"), new Lambda(S("num"), new Pattern(new Identifier(S("num")), undefined, {
    [S("zero")]: _true, // 0 is even...
    [S("succ")]: new Destructure(
        new Identifier(S("num")), {[S("pred")]: S("num-1")},
        new Pattern(new Identifier(S("num-1")), undefined, {
            [S("zero")]: _false, // ... but 1 is not.
            [S("succ")]: new Destructure(
                new Identifier(S("num-1")), {[S("pred")]: S("num-2")},
                // if n > 2, then its parity equals (it - 2)'s parity
                new Call(new Identifier(S("is it even?")), new Identifier(S("num-2")))
            )
        })
    )
})), new Identifier(S("is it even?")));
isItEven.debug(); / λ : β (zero<?>, succ<pred=*β (zero<?>, succ<…>)>) → Δ Bool /
const is1Even = new Call(isItEven, _1);
is1Even.debug(); / Θ : Ξ false : Δ Bool /
const is2Even = new Call(isItEven, _2);
is2Even.debug(); / Θ : Ξ true : Δ Bool /

// sooooooo much inference...
const list = new GenericClass(S("list"), [S("T")], ({
    [S("nil")]: {parameters: {}},
    [S("cons")]: {parameters: {[S("head")]: new Identifier(S("T")), [S("tail")]: new Identifier(S("list"))}}
}));
list.debug(); / Λ : Γ List (nil, cons<head=? T, tail=*Γ List (nil, cons<…>)>) /
const someBools = new Construct(list, S("cons"), {
    [S("head")]: _false, [S("tail")]: new Construct(list, S("cons"), {
        [S("head")]: _true, [S("tail")]: new Construct(list, S("nil"), {})
    })
});
someBools.debug(); / Θ <head=Θ : Ξ false : Δ Bool, tail=Θ <head=Θ : Ξ true : Δ Bool, tail=Θ : Ξ nil : Δ List> : Ξ cons : Δ List> : Ξ cons : Δ List /
const aFewNats = new Construct(list, S("cons"), {
    [S("head")]: _2, [S("tail")]: new Construct(list, S("cons"), {
        [S("head")]: _1, [S("tail")]: new Construct(list, S("nil"), {})
    })
});
aFewNats.debug(); / Θ <head=Θ <pred=Θ <pred=Θ : Ξ zero : Δ Nat> : Ξ succ : Δ Nat> : Ξ succ : Δ Nat, tail=Θ <head=Θ <pred=Θ : Ξ zero : Δ Nat> : Ξ succ : Δ Nat, tail=Θ : Ξ nil : Δ List> : Ξ cons : Δ List> : Ξ cons : Δ List /

// ok, typeclass time!
const coolness = new TypeclassFactory("Coolness", undefined, {[S("cool")]: bool});
coolness.debug(); / Ը : Ր Coolness (cool<Γ Bool (true, false)>) /
const boolIsCool = new Implement(coolness, bool, {[S("cool")]: _true});
boolIsCool.debug(); / չ (cool<Θ » Δ Bool>) : impl for Γ Bool (true, false) : Թ Coolness /
const natIsUncool = new Implement(coolness, nat, {[S("cool")]: _false});
natIsUncool.debug(); / չ (cool<Θ » Δ Bool>) : impl for Γ Nat (zero, succ<pred=*Γ Nat (zero, succ<…>)>) : Թ Coolness /

// let's also do a more complicated one
const same = new TypeclassFactory("Same", S("me"), {
    [S("equals")]: new FuncTypeLiteral(new Identifier(S("me")),
        new FuncTypeLiteral(new Identifier(S("me")), bool)
    )
});
same.debug(); / Ը : Ր Same (equals<$ → $ → Δ Bool>) /
// let me write up some implementations rq
const boolEquals = new Implement(same, bool, {
    [S("equals")]: new Lambda(S("x"), new Lambda(S("y"),
        new Pattern(new Identifier(S("x")), undefined, {
            [S("true")]: new Identifier(S("y")),
            [S("false")]: new Pattern(new Identifier(S("y")), undefined, {
                [S("true")]: _false,
                [S("false")]: _true,
            })
        })
    ))
});
boolEquals.debug(); / չ (equals<λ » Δ Bool → Δ Bool → Δ Bool>) : impl for Γ Bool (true, false) : Թ Same /
const natEquals = new Implement(same, nat, {
    [S("equals")]: new Lambda(S("x"), new Lambda(S("y"),
        new Pattern(new Identifier(S("x")), undefined, {
            [S("zero")]: new Pattern(new Identifier(S("y")), undefined, {
                [S("zero")]: _true,
                [S("succ")]: _false,
            }),
            [S("succ")]: new Pattern(new Identifier(S("y")), undefined, {
                [S("zero")]: _false,
                [S("succ")]: new Destructure(new Identifier(S("x")), {[S("pred")]: S("x-1")},
                    new Destructure(new Identifier(S("y")), {[S("pred")]: S("y-1")},
                        new Call(
                            new Call(new InvokeAuto(same, S("equals")), new Identifier(S("x-1"))),
                            new Identifier(S("y-1"))
                        )
                    )
                ),
            })
        })
    ))
});
natEquals.debug(); / չ (equals<λ » Δ Nat → Δ Nat → Δ Bool>) : impl for Γ Nat (zero, succ<pred=*Γ Nat (zero, succ<…>)>) : Թ Same /
// testing automatic typeclass resolution
const twoEnv = [[S("beq"), boolEquals], [S("neq"), natEquals]] as DebugBindings;
new InvokeAuto(same, S("equals")).debug(twoEnv); / 2 overloads (λ » Δ Bool → Δ Bool → Δ Bool, λ » Δ Nat → Δ Nat → Δ Bool) /
new Call(new Call(new InvokeAuto(same, S("equals")), _true), _false).debug(twoEnv); / Θ : Ξ false : Δ Bool /
new Call(new Call(new InvokeAuto(same, S("equals")), _2), _2).debug(twoEnv); / Θ : Ξ true : Δ Bool /
// when there are multiple possible overloads but they all return the same type
// they get collapsed into one. see below...
const tooManyOverloads = [[S("beq1"), boolEquals], [S("beq2"), boolEquals]] as DebugBindings;
new Call(new Call(new InvokeAuto(same, S("equals")), _true), _false).debug(tooManyOverloads); / Θ : Ξ false : Δ Bool /
// ... and below.
const equate = new Lambda(S("x"), new Lambda(S("y"),
    new Call(new Call(new InvokeAuto(same, S("equals")), new Identifier(S("x"))), new Identifier(S("y")))
));
equate.debug(twoEnv); / λ : 2 overloads (Δ Bool → Δ Bool → Δ Bool, Δ Nat → Δ Nat → Δ Bool) /
const doesItEqual1 = new Call(equate, _1);
doesItEqual1.debug(twoEnv); / λ : Δ Nat → Δ Bool /
const yesItDoes = new Call(doesItEqual1, _1);
yesItDoes.debug(twoEnv); / Θ : Ξ true : Δ Bool /

// I also made `Pattern` use overloads if it finds mismatched types because ... why not
const zeroOrTrue = new Lambda(S("num"), new Pattern(new Identifier(S("num")), undefined, {
    [S("zero")]: _0,
    [S("succ")]: _true
}));
zeroOrTrue.debug(); / λ : β (zero<?>, succ<?>) → 2 overloads (Ξ zero : Δ Nat, Ξ true : Δ Bool) /

// testing out quotes
const __1 = new Quote(_1);
__1.debug(); / "ζ (nat = Ψ Nat; ι nat).succ (pred=ζ (nat = Ψ Nat; ι nat).zero ())" : [Ξ succ : Δ Nat] /
new Evaluate(__1).debug(); / Θ <pred=Θ : Ξ zero : Δ Nat> : Ξ succ : Δ Nat /
// trying to quote something that isn't defined will give an error

// indexed types!! yippee!! they're kinda like types that run code when you instantiate them
// kinda useful when you want to hold more information than just a type's parameters
// let's make a `List` that also keeps track of its length
const vec = new GenericClass(S("vec"), [S("T")], ({
    [S("nil")]: {parameters: {}, resultIndex: _0},
    [S("cons")]: {parameters: {
        [S("head")]: new Identifier(S("T")), [S("tail")]: new Identifier(S("vec"))
    }, resultIndex: new Construct(nat, S("succ"), {[S("pred")]: new Index(new Identifier(S("tail")))})}
}), nat);
vec.debug();
const emptyVec = new Construct(vec, S("nil"), {});
emptyVec.debug();
new Index(emptyVec).debug();
const singletonVec = new Construct(vec, S("cons"), {
    [S("head")]: _true,
    [S("tail")]: emptyVec
});
singletonVec.debug();
new Index(singletonVec).debug();
const twoElementVec = new Construct(vec, S("cons"), {
    [S("head")]: _false,
    [S("tail")]: singletonVec
});
twoElementVec.debug();
new Index(twoElementVec).debug();

// pairs and equality, oh my
const pair = new GenericClass(S("pair"), [S("A")], {
    [S("mk")]: {
        parameters: {
            [S("fst")]: new Identifier(S("A")),
            [S("snd")]: new Identifier(S("A")),
        }
    }
});
const pairOfA = new Call(pair.desugar(), new Identifier(S("A")));
const equals = new GenericClass(S("equals"), [S("A")], {
    [S("refl")]: {
        parameters: {
            [S("value")]: new Identifier(S("A")),
        },
        resultIndex: new Construct(pairOfA, S("mk"), {
            [S("fst")]: new Identifier(S("value")),
            [S("snd")]: new Identifier(S("value")),
        })
    }
}, pairOfA);
equals.debug();
const oneEqOne = new Construct(equals, S("refl"), {[S("value")]: _1});
oneEqOne.debug();
