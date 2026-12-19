import { Inductive, InductiveDefinition, InductiveTypeValue } from "../inductive/inductive.js";
import { CallExpr, IdExpr } from "../kernel/expression.js";
import { emptyScopes, Name, Universe } from "../kernel/term.js";
import { falseCons, installBool, trueCons } from "../prelude/bool.js";
import { installNat, natDefinition, natType, succCons, successor, zero, zeroCons } from "../prelude/nat.js";
import { installOption, noneCons, optionDefinition, optionType, someCons } from "../prelude/option.js";
import { headCons, nilCons, vecDefinition } from "../prelude/vec.js";
import { expectThrows, test, testDefEq } from "./helpers.js";

const scopes = emptyScopes();

// inductive types, oh my...
// try constructing some objects
const boolInfo = installBool(scopes);
const _false = new IdExpr(falseCons.name).check(boolInfo.scopes);
const alsoFalse = new IdExpr(falseCons.name).check(boolInfo.scopes);
const _true = new IdExpr(trueCons.name).check(boolInfo.scopes);
test("constructing a basic inductive type works", () => (_false.type(boolInfo.scopes) instanceof InductiveTypeValue));
testDefEq("identical objects are definitionally equal", () => [_false, alsoFalse, boolInfo.scopes, true] as const);
testDefEq("different objects are not definitionally equal", () => [_false, _true, boolInfo.scopes, false] as const);

// next up: numbers
// construct the 0 value directly
const natInfo = installNat(boolInfo.scopes);
const zeroExpr = new IdExpr(zeroCons.name);
const oneExpr = new CallExpr(new IdExpr(succCons.name), zeroExpr);
const checkedOne = oneExpr.check(natInfo.scopes);
test(
    "generated successor constructor produces a ConstructorValue",
    () => (checkedOne.whnf(natInfo.scopes) instanceof Inductive)
);
test("generated successor constructor rejects Bool", () => {
    try {
        new CallExpr(new IdExpr(succCons.name), new IdExpr(trueCons.name)).check(natInfo.scopes);
        return false;
    } catch {
        return true;
    }
});
test("constructing 1 works", () => (successor(zero).type(natInfo.scopes) instanceof InductiveTypeValue));
testDefEq("1 = 1 definitionally", () => [successor(zero), successor(zero), natInfo.scopes, true] as const);
testDefEq("1 =/= 0 definitionally", () => [successor(zero), zero, natInfo.scopes, false] as const);

// Option is a shared prelude inductive, just like Bool and Nat.
const optionInfo = installOption(natInfo.scopes);
const optionScopes = optionInfo.scopes;
// `Option.none(Nat)`
const noneNatTerm = new CallExpr(new IdExpr(noneCons.name), new IdExpr(natDefinition.name)).check(optionScopes);
// `Option.some(Nat)`
const someNatTerm = new CallExpr(
    new CallExpr(new IdExpr(someCons.name), new IdExpr(natDefinition.name)),
    new IdExpr(zeroCons.name)
).check(optionScopes);
test("non-indexed inductive type family can be constructed", () => {
    const family = new CallExpr(new IdExpr(optionDefinition.name), new IdExpr(natDefinition.name)).check(optionScopes).whnf(optionScopes);
    return family instanceof InductiveTypeValue &&
        family.definition == optionDefinition &&
        family.parameters[0]!.isDefEq(natInfo.familyTerm, optionScopes) &&
        family.indices.length == 0;
});
test("none<Nat> has the right type", () =>
    noneNatTerm.whnf(optionScopes) instanceof Inductive &&
    noneNatTerm.type(optionScopes).isDefEq(optionType(natType), optionScopes)
);
test("some<Nat> 0 has the right type", () =>
    someNatTerm.whnf(optionScopes) instanceof Inductive &&
    someNatTerm.type(optionScopes).isDefEq(optionType(natType), optionScopes)
);
testDefEq("constructor values distinguish different fields", () => [someNatTerm, new CallExpr(
    new CallExpr(new IdExpr(someCons.name), new IdExpr(natDefinition.name)),
    new CallExpr(new IdExpr(succCons.name), new IdExpr(zeroCons.name))
).check(optionScopes), optionScopes, false] as const);

// vectors! the final boss of indexed types, I guess
const installedVec = vecDefinition.install(natInfo.scopes);
const vecScopes = installedVec.scopes;
const vecName = vecDefinition.name;
const vecNilExpr = new CallExpr(new IdExpr(nilCons.name), new IdExpr(natDefinition.name));
const vecNilTerm = vecNilExpr.check(vecScopes);
const vecConsExpr = new CallExpr(
    new CallExpr(
        new CallExpr(
            new CallExpr(new IdExpr(headCons.name), new IdExpr(natDefinition.name)),
            new IdExpr(zeroCons.name)
        ),
        new IdExpr(zeroCons.name)
    ),
    vecNilExpr
);
const vecConsTerm = vecConsExpr.check(vecScopes);
const expectedVecLengthOne = new InductiveTypeValue(
    vecDefinition,
    [natType],
    [successor(zero)]
);
test("indexed inductive family installs its parameterized indexed type", () => {
    const family = new CallExpr(
        new CallExpr(new IdExpr(vecName), new IdExpr(natDefinition.name)),
        new IdExpr(zeroCons.name)
    ).check(vecScopes).whnf(vecScopes);
    return family instanceof InductiveTypeValue &&
        family.definition == vecDefinition &&
        family.parameters[0]!.isDefEq(natType, vecScopes) &&
        family.indices[0]!.isDefEq(zero, vecScopes);
});
test("Vec.nil produces a ConstructorValue", () => (vecNilTerm.whnf(vecScopes) instanceof Inductive));
test("Vec.cons computes its indexed result type", () => (vecConsTerm.type(vecScopes).isDefEq(expectedVecLengthOne, vecScopes)));
test("Vec.cons retains its supplied fields", () => {
    const value = vecConsTerm.whnf(vecScopes);
    return value instanceof Inductive &&
        value.definition == vecDefinition &&
        value.constructorDefinition.name == headCons.name &&
        value.parameters.length == 1 &&
        value.fields.length == 3 &&
        value.fields[1]!.isDefEq(zero, vecScopes) &&
        value.fields[2]!.whnf(vecScopes) instanceof Inductive;
});
test("constructor values normalize recursively", () => {
    const normalized = vecConsTerm.normalize(vecScopes);
    return normalized instanceof Inductive && normalized.type(vecScopes).isDefEq(expectedVecLengthOne, vecScopes);
});
testDefEq("constructor values preserve constructor identity", () => [vecNilTerm, vecNilExpr.check(vecScopes), vecScopes, true] as const);
testDefEq("different constructors are distinct", () => [vecNilTerm, vecConsTerm, vecScopes, false] as const);
expectThrows("constructor checks dependent field types", () => new CallExpr(
    new CallExpr(
        new CallExpr(
            new CallExpr(new IdExpr(headCons.name), new IdExpr(natDefinition.name)),
            new IdExpr(zeroCons.name)
        ),
        new IdExpr(trueCons.name)
    ),
    vecNilExpr
).check(vecScopes));
expectThrows("constructor rejects invalid result index declarations", () => {
    const badIndexed = new InductiveDefinition(
        new Name("BadIndex"), 0, [],
        [{binder: new Name("i"), type: _ => natType}],
        [{name: new Name("badIndexCtor"), fields: [], resultIndices: _ => [new Universe(0)]}]
    );
    badIndexed.install(vecScopes); // this shouldn't work
});

