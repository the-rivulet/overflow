import { ConstructorDefinition, Inductive, InductiveDefinition, InductiveTypeValue, scopedValue } from "../inductive/inductive.js";
import { InductiveRec, InductiveRecExpr } from "../inductive/recursor.js";
import { CallExpr, Expression, IdExpr, PiExpr, PiTypeExpr, UniverseExpr } from "../kernel/expression.js";
import { applyMany, Call, ClosedPi, ClosedPiType, Closure, MetaContext, Metavariable, Name, Pi, PiType, Scopes, Term, TypeClosure, TypeContext, Universe, ValueContext, Variable } from "../kernel/term.js";
import { installBinaryTree, treeDefinition, treeLeafCons, treeNodeCons } from "../prelude/binaryTree.js";
import { boolDefinition, falseCons, installBool, trueCons } from "../prelude/bool.js";
import { installNat, natDefinition, natType, succCons, successor, zero, zeroCons } from "../prelude/nat.js";
import { headCons, nilCons, vecDefinition } from "../prelude/vec.js";
import { installList, listCons, listConsCons, listDefinition, listNil, listNilCons, listType } from "../prelude/list.js";
import { installOption, noneCons, optionDefinition, optionType, someCons } from "../prelude/option.js";
import { installPair, pair, pairCons, pairDefinition, pairType } from "../prelude/pair.js";
import { eqDefinition, eqType, installEq, refl, reflConstructor } from "../prelude/eq.js";
import { installEqTheorems, jName, symmName, transName } from "../library/eq.js";
import { describe, expect, it } from "vitest";

const scopes = {tc: new TypeContext(), vc: new ValueContext(), mc: new MetaContext()};

// the simplest "test" function imaginable
function test(description: string, condition: boolean | (() => boolean)) {
    it(description, () => {
        const result = typeof condition === "function" ? condition() : condition;
        expect(result).toBe(true);
    });
}

// ensuring that the type checker does not allow incorrect expressions
function expectThrows(description: string, action: () => unknown) {
    it(description, () => {
        expect(action).toThrow(Error);
    });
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
function testDefEq(
    description: string,
    left: Term,
    right: Term,
    testScopes: Scopes,
    expected: boolean
) {
    it(description, () => {
        expect(left.isDefEq(right, testScopes)).toBe(expected);
        expect(right.isDefEq(left, testScopes)).toBe(expected);
    });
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
const outerValue = polymorphicIdentity.evaluateIn(scopes);
it("polymorphic identity evaluates to ClosedPi", () => expect(outerValue instanceof ClosedPi, "polymorphic identity evaluates to ClosedPi").toBe(true));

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

const capturedFunction = nestedFunction1.evaluateIn(scopes);

// specialization!
describe("capturing a function works", () => {
    expect(capturedFunction).toBeInstanceOf(ClosedPi);
    const functionAfterA = (capturedFunction as ClosedPi).closure().apply(new Universe());
    expect(functionAfterA).toBeInstanceOf(ClosedPi);
    const nestedClosure = functionAfterA as ClosedPi;
    const neutralX1 = bindNew(scopes, new Name("x1"), new Universe());
    const neutralX2 = bindNew(neutralX1.scopes, new Name("x2"), new Universe());
    const closureX1 = nestedClosure.closure().apply(neutralX1.variable);
    const closureX1Again = nestedClosure.closure().apply(neutralX1.variable);
    const closureX2 = nestedClosure.closure().apply(neutralX2.variable);
    testDefEq("closures capturing the same neutral value are equal", closureX1, closureX1Again, neutralX2.scopes, true);
    testDefEq("closures capturing different neutral values are unequal", closureX1, closureX2, neutralX2.scopes, false);
});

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
    const once = term.whnf(testScopes), twice = once.whnf(testScopes);
    test(description, once.constructor == twice.constructor && once.isDefEq(twice, testScopes) && twice.isDefEq(once, testScopes));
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

describe("function evaluates to a ClosedPi", () => {
    expect(evaluatedFunction).toBeInstanceOf(ClosedPi);
    test("ClosedPi evaluation preserves object identity", evaluatedFunction.evaluate() == evaluatedFunction);
    test("ClosedPi preserves its original captured environment", evaluatedFunction.myScopes.vc == originalVC);
    // applying the function should still return C, not D.
    const functionResult = evaluatedFunction.closure().apply(replacementD.variable);
    test("ClosedPi applications use the original captured environment", functionResult instanceof Variable && functionResult.name.id == capturedC.variable.name.id);
});

const functionTypeTerm = (y => new PiTypeExpr(y, new UniverseExpr(0), new IdExpr(capturedC.variable.name)))(new Name("y")).check(replacementD.scopes);
const evaluatedFunctionType = functionTypeTerm.evaluate(originalVC);
describe("function evaluates to a ClosedPi (part 2)", () => {
    expect(evaluatedFunctionType).toBeInstanceOf(ClosedPiType);
    test("ClosedPiType evaluation preserves object identity", evaluatedFunctionType.evaluate() == evaluatedFunctionType);
    test("ClosedPiType preserves its original captured environment", evaluatedFunctionType.myScopes.vc == originalVC);
    const probe = new Variable(new Name("probe"), new Universe(0));
    const codomain = evaluatedFunctionType.outType.apply(probe);
    test("ClosedPiType codomain uses the original captured environment", codomain instanceof Variable && codomain.name.id == capturedC.variable.name.id);
});

describe("ordinary term evaluation preserves fixed points", () => {
    const functionName = new Name("stableNeutralFunction");
    const argumentName = new Name("stableNeutralArgument");
    const neutralFunction = new Variable(functionName, new Universe(0));
    const neutralArgument = new Variable(argumentName, new Universe(0));
    const neutralCall = new Call(neutralFunction, neutralArgument);
    test("neutral Call.evaluate preserves identity", neutralCall.evaluate(new ValueContext()) == neutralCall);
    test("neutral Call.evaluateIn preserves identity", neutralCall.evaluateIn(scopes) == neutralCall);
    test("neutral Call.whnf preserves identity", neutralCall.whnf(scopes) == neutralCall);
    const capturedName = new Name("callEvaluateInCapturedValue");
    const capturedValue = new Variable(capturedName, new Universe(0));
    const capturedScopes: Scopes = {
        tc: scopes.tc.extend(capturedName.id, new Universe(0)),
        vc: scopes.vc.extend(capturedName.id, capturedValue),
        mc: scopes.mc
    };
    const functionBinder = new Name("callEvaluateInBinder");
    const scopeCapturingFunction = new Pi(
        functionBinder,
        new Universe(0),
        new Variable(capturedName, new Universe(0))
    );
    const scopeCapturingCall = new Call(scopeCapturingFunction, new Universe(0));
    test("Call.evaluateIn retains the full captured scope", scopeCapturingCall.evaluateIn(capturedScopes) == capturedValue);
    const fieldBinder = new Name("stableCallField");
    const constructor: ConstructorDefinition = {
        name: new Name("stableCallConstructor"),
        fields: [{binder: fieldBinder, type: _ => new Universe(0)}]
    };
    const definition = new InductiveDefinition(
        new Name("StableCallContainer"), 0, [], [], [constructor]
    );
    const value = new Inductive(definition, constructor, [], [neutralCall], []);
    test("Inductive.evaluate reaches a fixed point through ordinary Call.evaluate", value.evaluate(scopes.vc) == value);
    test("Inductive.evaluateIn reaches a fixed point through ordinary Call.evaluateIn", value.evaluateIn(scopes) == value);
    test("Inductive.whnf stabilizes when a field contains a neutral call", value.whnf(scopes) == value);
    const betaBinder = new Name("ordinaryEvaluationBetaBinder");
    const identityFunction = new Pi(betaBinder, new Universe(0), new Variable(betaBinder, new Universe(0)));
    const betaRedex = new Call(identityFunction, new Universe(0));
    const betaReducedValue = new Inductive(definition, constructor, [], [betaRedex], []).evaluate(scopes.vc);
    test("Inductive.evaluate uses regular Call.evaluate for beta-redex fields", betaReducedValue instanceof Inductive && betaReducedValue.fields[0] instanceof Universe);
});

/** helper function for checking if a term is 'beta-normal'. basically, false if `normalize` would do anything */
function isBetaNormal(term: Term, scopes: Scopes): boolean {
    if(term instanceof Universe) return true;
    else if(term instanceof Variable) {
        const head = term.whnf(scopes);
        if(head instanceof Variable && head.name.id == term.name.id) return true;
        else return isBetaNormal(head, scopes);
    } else if(term instanceof Call) {
        const func = term.func.whnf(scopes);
        if(func instanceof ClosedPi) return false;
        return isBetaNormal(term.func, scopes) && isBetaNormal(term.arg, scopes);
    } else if(term instanceof ClosedPiType) {
        const baseCtx = term.myScopes;
        const neutral = new Variable(term.binder, term.inType);
        const env = term.outType.getScopes(neutral, baseCtx), codomain = term.outType.compute(env);
        return isBetaNormal(term.inType, {...scopes, vc: baseCtx.vc}) && isBetaNormal(codomain, {...scopes, vc: env.vc});
    } else if(term instanceof PiType) {
        const baseCtx = term.outType.scopes;
        const neutral = new Variable(term.binder, term.inType);
        const env = term.outType.getScopes(neutral, baseCtx), codomain = term.outType.compute(env);
        return isBetaNormal(term.inType, {...scopes, vc: baseCtx.vc}) && isBetaNormal(codomain, {...scopes, vc: env.vc});
    } else if(term instanceof ClosedPi) {
        const baseCtx = term.myScopes.vc;
        const neutral = new Variable(term.binder, term.inType);
        const bodyCtx = baseCtx.extend(term.binder.id, neutral);
        return isBetaNormal(term.inType, {...scopes, vc: baseCtx}) && isBetaNormal(term.body, {...scopes, vc: bodyCtx});
    } else if(term instanceof Pi) {
        const neutral = new Variable(term.binder, term.inType);
        const bodyCtx = scopes.vc.extend(term.binder.id, neutral);
        return isBetaNormal(term.inType, scopes) && isBetaNormal(term.body, {...scopes, vc: bodyCtx});
    }
    return true;
}
function normalizeAndCheck(description: string, input: Term, expected: Term, testScopes: Scopes) {
    const result = input.normalize(testScopes);
    test(description, isBetaNormal(result, testScopes) && result.isDefEq(expected, testScopes) && expected.isDefEq(result, testScopes));
    return result;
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
const expectedIdentity = (x => new PiExpr(
    x,
    new UniverseExpr(0),
    new IdExpr(x)
))(new Name("x")).check(scopes);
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
const normalizedDependentType = dependentType.normalize(scopes);
test("dependent codomain normalizes when instantiated", () => {
    if(!(normalizedDependentType instanceof PiType)) return false;
    const probe = new Variable(new Name("probe"), new Universe(0));
    const codomain = normalizedDependentType.outType.apply(probe);
    return codomain instanceof Variable
        && codomain.name.id == probe.name.id
        && isBetaNormal(normalizedDependentType, scopes);
});

const domainA = new Name("A"), domainX = new Name("x");
const reducibleDomain = new CallExpr(
    new PiExpr(domainA, new UniverseExpr(1), new IdExpr(domainA)),
    new UniverseExpr(0)
);
const functionWithReducibleDomain = new PiExpr(domainX, reducibleDomain, new IdExpr(domainX)).check(scopes);
const normalizedDomainFunction = functionWithReducibleDomain.normalize(scopes);
test("function input types are normalized", () =>
    normalizedDomainFunction instanceof Pi &&
    normalizedDomainFunction.inType instanceof Universe &&
    normalizedDomainFunction.inType.level == 0 &&
    isBetaNormal(normalizedDomainFunction, scopes)
);
test("normalizing an already normalized term changes nothing", () => {
    if(!normalizedNested) return false;
    const once = normalizedNested.normalize(scopes);
    const twice = once.normalize(scopes);
    return isBetaNormal(once, scopes) &&
        isBetaNormal(twice, scopes) &&
        once.isDefEq(twice, scopes) &&
        twice.isDefEq(once, scopes);
});

const bBinding = bindNew(aScopes, new Name("b"), new Universe(0));
test("normalizing nested functions preserves captured arguments", () => {
    if(!normalizedNested) return false;
    const closedOuter = normalizedNested.evaluate(bBinding.scopes.vc);
    if(!(closedOuter instanceof ClosedPi)) return false;
    const inner = closedOuter.closure().apply(aVariable);
    if(!(inner instanceof ClosedPi)) return false;
    const result = inner.closure().apply(bBinding.variable);
    return result instanceof Variable && result.name.id == aVariable.name.id;
});

// metavariable time!!!
const mc = scopes.mc;

const metaA = new Metavariable(new Name("a"), new Universe(0), scopes.tc, scopes.vc);
const metaB = new Metavariable(new Name("b"), new Universe(0), scopes.tc, scopes.vc);
const mx = new Name("x"), my = new Name("y"), mz = new Name("z");
const argument = new Name("argument");
const xVariable = new Variable(mx, new Universe(0)), yVariable = new Variable(my, new Universe(0));
// environment: x -> y, y -> ?a, z -> ?b
const capturedVC = scopes.vc.extend(mx.id, yVariable).extend(my.id, metaA).extend(mz.id, metaB);
const source = xVariable;
const closure = new Closure(argument, env => source.evaluate(env), capturedVC, source);
test("closure includes dependencies from captured values", closure.dependencies.has(metaA.name.id));
test("closure follows transitive captured dependencies", closure.dependencies.has(metaA.name.id));
test("closure ignores unrelated environment values", !closure.dependencies.has(metaB.name.id));
test("resolved captured variables are no longer free", closure.freeVariables.size == 0);

const neutralVC = scopes.vc.extend(mx.id, xVariable);
const neutralClosure = new Closure(argument, env => source.evaluate(env), neutralVC, source);
test("neutral captured variables remain free", neutralClosure.freeVariables.has(mx.id));

const closedFunction = new Pi(argument, new Universe(0), source).evaluate(capturedVC);
test("ClosedPi includes dependencies from captured values", closedFunction.dependencies.has(metaA.name.id));
test("ClosedPi excludes unrelated captured dependencies", !closedFunction.dependencies.has(metaB.name.id));

const goodTypeMeta = Metavariable.fresh(new Universe(1), scopes);
test("valid universe assignment succeeds", mc.assign(goodTypeMeta, new Universe(0)));
test("assigned metavariable can be retrieved", mc.get(goodTypeMeta.name.id) instanceof Universe);

const badTypeMeta = Metavariable.fresh(new Universe(0), scopes);
test("assignment with an incorrect type fails", !mc.assign(badTypeMeta, new Universe(0)));

const directCycle = Metavariable.fresh(new Universe(1), scopes);
test("direct self-dependency is rejected", !mc.assign(directCycle, directCycle));

const first = Metavariable.fresh(new Universe(1), scopes), second = Metavariable.fresh(new Universe(1), scopes);
test("first metavariable can depend on second", mc.assign(first, second));
test("indirect dependency cycle is rejected", !mc.assign(second, first));
test("already assigned metavariable cannot be overwritten", !mc.assign(first, new Universe(0)));

const metaBeforeX = Metavariable.fresh(new Universe(0), scopes);
const xVar = new Variable(new Name("x"), new Universe(0)), scopesWithX = xVar.addTo(scopes);
test("out-of-scope variable assignment is rejected", !mc.assign(metaBeforeX, xVar));
const metaAfterX = Metavariable.fresh(new Universe(0), scopesWithX);
test("in-scope variable assignment succeeds", mc.assign(metaAfterX, xVar));

const outerMeta = Metavariable.fresh(new Universe(1), scopes);
const innerMeta = Metavariable.fresh(new Universe(1), scopesWithX);
test("metavariable from a larger context is rejected", !mc.assign(outerMeta, innerMeta));

const m = Metavariable.fresh(new Universe(1), scopes);
const n = Metavariable.fresh(new Universe(1), scopes);
const p = Metavariable.fresh(new Universe(1), scopes);
const success = mc.transaction(() => {
    mc.assign(m, new Universe(0));
    mc.assign(n, m);
    const third = mc.assign(p, p); // this should fail
    return third;
});
test("transaction fails when a later assignment is invalid", !success);
test("first assignment was rolled back", mc.get(m.name.id) == undefined);
test("second assignment was rolled back", mc.get(n.name.id) == undefined);
test("failed assignment remains unsolved", mc.get(p.name.id) == undefined);
test("dependency edge from second assignment was rolled back", !mc.dependsOn(n.name.id, m.name.id));

const baseline = Metavariable.fresh(new Universe(1), scopes), temporary = Metavariable.fresh(new Universe(1), scopes);
test("baseline assignment succeeds", mc.assign(baseline, new Universe(0)));
const baselineValue = mc.get(baseline.name.id);
const result = mc.transaction(() => {
    mc.assign(temporary, baseline); // should work
    return mc.assign(temporary, temporary); // should fail (reassignment)
});
test("transaction with a pre-existing assignment fails", !result);
test("pre-existing solution survives rollback", mc.get(baseline.name.id) == baselineValue);
test("temporary assignment is rolled back", mc.get(temporary.name.id) == undefined);

const committedM = Metavariable.fresh(new Universe(1), scopes);
const committedN = Metavariable.fresh(new Universe(1), scopes);
const committed = mc.transaction(() => {
    if(!mc.assign(committedM, new Universe(0))) return false;
    return mc.assign(committedN, committedM);
});
test("successful transaction commits", committed);
test("first committed solution is retained", mc.get(committedM.name.id) instanceof Universe);
test("second committed solution is retained", mc.get(committedN.name.id) == committedM);
test("committed dependency edge is retained", mc.dependsOn(committedN.name.id, committedM.name.id));

const exceptional = Metavariable.fresh(new Universe(1), scopes);
let caughtError = false;
try {
    mc.transaction(() => {
        mc.assign(exceptional, new Universe(0));
        throw new Error("simulated failure");
    });
} catch(error) {
    caughtError = error instanceof Error && error.message == "simulated failure";
}
test("transaction propagates exceptions", caughtError);
test("transaction rolls back after an exception", mc.get(exceptional.name.id) == undefined);

const manualA = Metavariable.fresh(new Universe(1), scopes), manualB = Metavariable.fresh(new Universe(1), scopes);
const snapshot = mc.snapshot();
mc.assign(manualA, new Universe(0));
mc.assign(manualB, manualA);
mc.restore(snapshot);
test(
    "manual restore removes assignments made after snapshot",
    mc.get(manualA.name.id) == undefined && mc.get(manualB.name.id) == undefined
);
test("manual restore removes dependency edges", !mc.dependsOn(manualB.name.id, manualA.name.id));

// unification time!!
const scopesForUnification: Scopes = {...scopes, mc: new MetaContext()};

const testMeta = Metavariable.fresh(new Universe(1), scopesForUnification);
test("unification solves a metavariable", () => testMeta.tryUnify(new Universe(0), scopesForUnification));
test("solved metavariable resolves to its solution", () => {
    const result = testMeta.whnf(scopesForUnification);
    return result instanceof Universe && result.level == 0;
});

const reflexive = Metavariable.fresh(new Universe(1), scopesForUnification);
test("an unsolved metavariable unifies with itself", () => reflexive.tryUnify(reflexive, scopesForUnification));
test("reflexive unification leaves no assignment", () => scopesForUnification.mc.get(reflexive.name.id) == undefined);

const badType = Metavariable.fresh(new Universe(0), scopesForUnification);
test("unification rejects an incorrectly typed solution", () => !badType.tryUnify(new Universe(0), scopesForUnification));
test("failed type unification leaves no assignment", () => scopesForUnification.mc.get(badType.name.id) == undefined);

const cyclic = Metavariable.fresh(new Universe(1), scopesForUnification);
test("unification rejects a direct occurs-check cycle", () => !cyclic.tryUnify(
    new Call(new Universe(0), cyclic),
    scopesForUnification
));
test("direct occurs-check failure leaves no assignment", () => scopesForUnification.mc.get(cyclic.name.id) == undefined);

const fType2 = new PiTypeExpr(new Name("z"), new UniverseExpr(0), new UniverseExpr(0)).check(scopesForUnification);
const fBinding2 = bindNew(scopesForUnification, new Name("f"), fType2);
const aBinding2 = bindNew(fBinding2.scopes, new Name("a"), new Universe(0));
const m2 = Metavariable.fresh(new Universe(0), aBinding2.scopes);
const leftApplication = new Call(fBinding2.variable, m2);
const rightApplication = new Call(fBinding2.variable, aBinding2.variable);

test("unification solves metavariables inside applications", () => leftApplication.tryUnify(
    rightApplication,
    aBinding2.scopes
));
test("application metavariable resolves to its argument", () => m2.whnf(aBinding2.scopes).isDefEq(
    aBinding2.variable, aBinding2.scopes
));

const i = identity.check(scopes), identityType = i.type(scopes);
const f2 = Metavariable.fresh(identityType, scopes);
test("function metavariable can be assigned", scopes.mc.assign(f2, i));
const binding = bindNew(scopes, new Name("a"), new Universe(0));
const application = new Call(f2, binding.variable);
test(
    "application reduces through a solved function metavariable",
    application.whnf(binding.scopes).isDefEq(binding.variable, binding.scopes)
);

// tests to infer types and decide whether they are fully constrained or underconstrained.
interface InferenceResult { term: Term; type: Term;}
function inferExpression(expression: Expression, scopes: Scopes): InferenceResult {
    const snapshot = scopes.mc.snapshot();
    try {
        const term = expression.check(scopes), type = term.type(scopes).whnf(scopes);
        const unresolved = scopes.mc.findUnsolvedMetavariables([term, type]);
        if(unresolved.length) {
            const details = unresolved.map(meta => `${meta.toString()} : ${meta.expectedType.toString()}`).join(", ");
            throw new Error(`some metavariables weren't solved in ${expression.toString()}: ${details}`);
        }
        return {term, type};
    } catch (error) {
        scopes.mc.restore(snapshot);
        throw error;
    }
}

// type inference tests
const inferenceScopes: Scopes = {...scopes, mc: new MetaContext()};

// create a simple type and a value of that type
const natName = new Name("Nat");
const zeroName = new Name("zero");
const natBinding = bindNew(inferenceScopes, natName, new Universe(0));
const zeroBinding = bindNew(natBinding.scopes, zeroName, natBinding.variable);
const inferredIdentity = (x => new PiExpr(x, new IdExpr(x)))(new Name("x"));
const identityAppliedToZero = new CallExpr(inferredIdentity, new IdExpr(zeroName));
const inferredApplication = inferExpression(identityAppliedToZero, zeroBinding.scopes);
test(
    "application infers an unannotated function parameter",
    inferredApplication.type.isDefEq(natBinding.variable, zeroBinding.scopes)
);

expectThrows("standalone unannotated identity is underconstrained", () => {
    const y = new Name("y");
    inferExpression(new PiExpr(y, new IdExpr(y)), zeroBinding.scopes);
});

const expectedNatToNat = new PiTypeExpr(new Name("n"), new IdExpr(natName), new IdExpr(natName)).check(zeroBinding.scopes);
const checkedIdentity = (y => new PiExpr(y, new IdExpr(y)))(new Name("y")).verify(zeroBinding.scopes, expectedNatToNat);
test(
    "unannotated identity checks against Nat -> Nat",
    checkedIdentity.type(zeroBinding.scopes).isDefEq(expectedNatToNat, zeroBinding.scopes)
);

expectThrows("lambda body must match its expected codomain", () => {
    new PiExpr(new Name("bad"), new IdExpr(natName)).verify(zeroBinding.scopes, expectedNatToNat);
});

// testing `Call` refining metavariables
const provisionalScopes: Scopes = {...scopes, mc: new MetaContext()};
const blah = bindNew(provisionalScopes, new Name("blah"), new Universe(0));
const unknownFunctionType = Metavariable.fresh(new Universe(1), blah.scopes);
const unknownFunction = bindNew(blah.scopes, new Name("f"), unknownFunctionType);
const apple = new CallExpr(
    new IdExpr(unknownFunction.variable.name),
    new IdExpr(blah.variable.name)
).check(unknownFunction.scopes);
test(
    "applying a function with an unknown type constrains its type",
    unknownFunctionType.whnf(blah.scopes) instanceof PiType
);
const inferredFunctionType = unknownFunctionType.whnf(blah.scopes);
test(
    "provisional function domain is inferred from its argument",
    inferredFunctionType instanceof PiType &&
    inferredFunctionType.inType.whnf(blah.scopes).isDefEq(blah.variable.type(blah.scopes), blah.scopes)
);
test(
    "provisional codomain retains its dependence on the argument",
    apple.type(blah.scopes) instanceof Call
);

const rollbackScopes: Scopes = {...scopes, mc: new MetaContext()};
const unknownType = Metavariable.fresh(new Universe(1), rollbackScopes);
const toRollBack = bindNew(rollbackScopes, new Name("f"), unknownType);
const invalidArgument = new CallExpr(new IdExpr(toRollBack.variable.name), new UniverseExpr(2));
expectThrows(
    "invalid application rolls back provisional function type",
    () => invalidArgument.check(toRollBack.scopes)
);
test(
    "failed application leaves function type unsolved",
    unknownType.whnf(toRollBack.scopes) == unknownType
);

// inductive types, oh my...
// try constructing some objects
const boolInfo = installBool(scopes);
const _false = new IdExpr(falseCons.name).check(boolInfo.scopes);
const alsoFalse = new IdExpr(falseCons.name).check(boolInfo.scopes);
const _true = new IdExpr(trueCons.name).check(boolInfo.scopes);
test("constructing a basic inductive type works", _false.type(boolInfo.scopes) instanceof InductiveTypeValue);
testDefEq("identical objects are definitionally equal", _false, alsoFalse, boolInfo.scopes, true);
testDefEq("different objects are not definitionally equal", _false, _true, boolInfo.scopes, false);

// next up: numbers
// construct the 0 value directly
const natInfo = installNat(boolInfo.scopes);
const zeroExpr = new IdExpr(zeroCons.name);
const oneExpr = new CallExpr(new IdExpr(succCons.name), zeroExpr);
const checkedOne = oneExpr.check(natInfo.scopes);
test(
    "generated successor constructor produces a ConstructorValue",
    checkedOne.whnf(natInfo.scopes) instanceof Inductive
);
test("generated successor constructor rejects Bool", () => {
    try {
        new CallExpr(new IdExpr(succCons.name), new IdExpr(trueCons.name)).check(natInfo.scopes);
        return false;
    } catch {
        return true;
    }
});
test("constructing 1 works", successor(zero).type(natInfo.scopes) instanceof InductiveTypeValue);
testDefEq("1 = 1 definitionally", successor(zero), successor(zero), natInfo.scopes, true);
testDefEq("1 =/= 0 definitionally", successor(zero), zero, natInfo.scopes, false);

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
testDefEq("constructor values distinguish different fields", someNatTerm, new CallExpr(
    new CallExpr(new IdExpr(someCons.name), new IdExpr(natDefinition.name)),
    new CallExpr(new IdExpr(succCons.name), new IdExpr(zeroCons.name))
).check(optionScopes), optionScopes, false);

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
test("Vec.nil produces a ConstructorValue", vecNilTerm.whnf(vecScopes) instanceof Inductive);
test("Vec.cons computes its indexed result type", vecConsTerm.type(vecScopes).isDefEq(expectedVecLengthOne, vecScopes));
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
testDefEq("constructor values preserve constructor identity", vecNilTerm, vecNilExpr.check(vecScopes), vecScopes, true);
testDefEq("different constructors are distinct", vecNilTerm, vecConsTerm, vecScopes, false);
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
        new Name("BadIndex"),
        0,
        [],
        [{binder: new Name("i"), type: _ => natType}],
        [{name: new Name("badIndexCtor"), fields: [], resultIndices: _ => [new Universe(0)]}]
    );
    badIndexed.install(vecScopes); // this shouldn't work
});

// oh no, binary trees
const treeInfo = installBinaryTree(vecScopes);

// General-purpose container types shared by the nested-induction tests below.
const preludeListInfo = installList(treeInfo.scopes);
const preludePairInfo = installPair(preludeListInfo.scopes);
test("constructing a binary tree works", () => {
    const treeNode = new CallExpr(
        new CallExpr(new IdExpr(treeNodeCons.name), new IdExpr(treeLeafCons.name)),
        new CallExpr(
            new CallExpr(new IdExpr(treeNodeCons.name), new IdExpr(treeLeafCons.name)),
            new IdExpr(treeLeafCons.name)
        )
    ).check(treeInfo.scopes);
    return true;
});
test("recursive occurrence analyzer identifies both direct recursive fields", () =>
    treeDefinition.analyzeRecursiveOccurrences(treeNodeCons, [], treeInfo.scopes)
        .filter(occurrence => occurrence.plan.kind == "recursive")
        .map(occurrence => occurrence.index)
        .join(",") == "0,1"
);

// induction!
const natExprIHName = new Name("predecessorIH");
const natRecExpression = new InductiveRecExpr(
    natDefinition,
    new PiExpr(
        new Name("natExprValue"),
        new IdExpr(natDefinition.name),
        new IdExpr(natDefinition.name)
    ),
    new Map<symbol, Expression>([
        [zeroCons.name.id, new IdExpr(zeroCons.name)],
        [succCons.name.id, new PiExpr(
            new Name("predecessor"),
            new PiExpr(
                natExprIHName,
                new CallExpr(new IdExpr(succCons.name), new IdExpr(natExprIHName))
            )
        )]
    ]),
    new CallExpr(new IdExpr(succCons.name), new IdExpr(zeroCons.name))
);
const checkedNatRecExpression = natRecExpression.check(natInfo.scopes);
test("InductiveRecExpr checks Nat branches and infers their binder types", () =>
    checkedNatRecExpression instanceof InductiveRec &&
    checkedNatRecExpression.type(natInfo.scopes).isDefEq(natType, natInfo.scopes)
);
test("InductiveRecExpr reduces the checked Nat eliminator", () =>
    checkedNatRecExpression.whnf(natInfo.scopes).isDefEq(successor(zero), natInfo.scopes)
);

const checkedBoolRecExpression = new InductiveRecExpr(
    boolDefinition,
    new PiExpr(new Name("boolExprValue"), new IdExpr(boolDefinition.name), new IdExpr(natDefinition.name)),
    new Map<symbol, Expression>([
        [falseCons.name.id, new IdExpr(zeroCons.name)],
        [trueCons.name.id, new CallExpr(new IdExpr(succCons.name), new IdExpr(zeroCons.name))]
    ]),
    new IdExpr(trueCons.name)
).check(natInfo.scopes);
test("InductiveRecExpr handles non-recursive Bool constructors", () =>
    checkedBoolRecExpression.whnf(natInfo.scopes).isDefEq(successor(zero), natInfo.scopes)
);

const optionTypeExpression = new CallExpr(
    new IdExpr(optionDefinition.name), new IdExpr(natDefinition.name)
);
const checkedOptionRecExpression = new InductiveRecExpr(
    optionDefinition,
    new PiExpr(new Name("optionExprValue"), optionTypeExpression, new IdExpr(natDefinition.name)),
    new Map<symbol, Expression>([
        [noneCons.name.id, new IdExpr(zeroCons.name)],
        [someCons.name.id, new PiExpr(new Name("someValue"), new IdExpr(zeroCons.name))]
    ]),
    new CallExpr(
        new CallExpr(new IdExpr(someCons.name), new IdExpr(natDefinition.name)),
        new IdExpr(zeroCons.name)
    )
).check(optionScopes);
test("InductiveRecExpr infers parameters from a parameterized target", () =>
    checkedOptionRecExpression instanceof InductiveRec &&
    checkedOptionRecExpression.parameters.length == 1 &&
    checkedOptionRecExpression.parameters[0]!.isDefEq(natType, optionScopes)
);
test("InductiveRecExpr checks the Option branch telescope", () =>
    checkedOptionRecExpression.type(optionScopes).isDefEq(natType, optionScopes)
);

const leftIH = new Name("leftIH"), rightIH = new Name("rightIH");
const checkedTreeRecExpression = new InductiveRecExpr(
    treeDefinition,
    new PiExpr(new Name("treeExprValue"), new IdExpr(treeDefinition.name), new IdExpr(natDefinition.name)),
    new Map<symbol, Expression>([
        [treeLeafCons.name.id, new IdExpr(zeroCons.name)],
        [treeNodeCons.name.id, new PiExpr(new Name("left"), new PiExpr(
                new Name("right"), new PiExpr(
                    leftIH, new PiExpr(
                        rightIH,
                        new CallExpr(new IdExpr(succCons.name), new IdExpr(rightIH))
                    )
                )
            )
        )]
    ]),
    new CallExpr(
        new CallExpr(new IdExpr(treeNodeCons.name), new IdExpr(treeLeafCons.name)),
        new IdExpr(treeLeafCons.name)
    )
).check(treeInfo.scopes);
test("InductiveRecExpr derives branch types with multiple induction hypotheses", () =>
    checkedTreeRecExpression.type(treeInfo.scopes).isDefEq(natType, treeInfo.scopes)
);
test("InductiveRecExpr supplies both binary-tree induction hypotheses", () =>
    checkedTreeRecExpression.whnf(treeInfo.scopes).isDefEq(successor(zero), treeInfo.scopes)
);

const vecExprMotiveIndexName = new Name("vecExprLength");
const vecTypeAtExprLength = new CallExpr(
    new CallExpr(new IdExpr(vecDefinition.name), new IdExpr(natDefinition.name)),
    new IdExpr(vecExprMotiveIndexName)
);
const checkedVecRecExpression = new InductiveRecExpr(
    vecDefinition,
    new PiExpr(
        vecExprMotiveIndexName,
        new IdExpr(natDefinition.name),
        new PiExpr(new Name("vecExprValue"), vecTypeAtExprLength, new IdExpr(natDefinition.name))
    ),
    new Map<symbol, Expression>([
        [nilCons.name.id, new IdExpr(zeroCons.name)],
        [headCons.name.id, new PiExpr(
            new Name("length"), new PiExpr(
                new Name("head"), new PiExpr(
                    new Name("tail"), new PiExpr(new Name("tailIH"), new IdExpr(zeroCons.name))
                )
            )
        )]
    ]),
    vecConsExpr
).check(vecScopes);
test("InductiveRecExpr derives indexed Vec branch types from declarations", () =>
    checkedVecRecExpression.type(vecScopes).isDefEq(natType, vecScopes)
);
test("InductiveRecExpr reduces indexed Vec using its recursive tail", () =>
    checkedVecRecExpression.whnf(vecScopes).isDefEq(zero, vecScopes)
);

expectThrows("InductiveRecExpr rejects a missing branch", () => new InductiveRecExpr(
    natDefinition,
    new PiExpr(new Name("n"), new IdExpr(natDefinition.name), new IdExpr(natDefinition.name)),
    new Map<symbol, Expression>([[zeroCons.name.id, new IdExpr(zeroCons.name)]]),
    new IdExpr(zeroCons.name)
).check(natInfo.scopes));
expectThrows("InductiveRecExpr rejects a branch with the wrong type", () => new InductiveRecExpr(
    natDefinition,
    new PiExpr(new Name("n"), new IdExpr(natDefinition.name), new IdExpr(natDefinition.name)),
    new Map<symbol, Expression>([
        [zeroCons.name.id, new IdExpr(trueCons.name)],
        [succCons.name.id, new PiExpr(new Name("n"), new PiExpr(new Name("ih"), new IdExpr(zeroCons.name)))]
    ]),
    new IdExpr(zeroCons.name)
).check(natInfo.scopes));
expectThrows("InductiveRecExpr rejects an incorrect variable", () => new InductiveRecExpr(
    natDefinition,
    new PiExpr(new Name("n"), new IdExpr(natDefinition.name), new IdExpr(natDefinition.name)),
    new Map<symbol, Expression>([
        [zeroCons.name.id, new IdExpr(zeroCons.name)],
        [succCons.name.id, new PiExpr(new Name("n"), new PiExpr(new Name("ih"), new IdExpr(zeroCons.name)))]
    ]),
    new IdExpr(trueCons.name)
).check(natInfo.scopes));

// test implicit parameters
const implicitOptionParameter = new Name("ImplicitA");
const implicitNoneCons: ConstructorDefinition = {name: new Name("implicitNone"), fields: []};
const implicitSomeCons: ConstructorDefinition = {
    name: new Name("implicitSome"),
    fields: [{
        binder: new Name("implicitValue"),
        type: innerScopes => scopedValue(innerScopes, implicitOptionParameter)
    }]
};
const implicitOptionDefinition = new InductiveDefinition(
    new Name("ImplicitOption"), 0,
    [{binder: implicitOptionParameter, type: _ => new Universe(0), implicit: true}],
    [],
    [implicitNoneCons, implicitSomeCons]
);
const implicitOptionInfo = implicitOptionDefinition.install(optionScopes);
const implicitOptionScopes = implicitOptionInfo.scopes;
const implicitOptionNatType = new InductiveTypeValue(implicitOptionDefinition, [natType], []);
const inferredImplicitNone = new IdExpr(implicitNoneCons.name).verify(implicitOptionScopes, implicitOptionNatType);
const inferredImplicitSome = new CallExpr(
    new IdExpr(implicitSomeCons.name),
    new IdExpr(zeroCons.name)
).check(implicitOptionScopes);
test("identifier elaboration inserts a leading implicit parameter", () =>
    inferredImplicitNone instanceof Call &&
    inferredImplicitNone.whnf(implicitOptionScopes) instanceof Inductive
);
test("expected type solves an implicit parameter on a nullary constructor", () =>
    inferredImplicitNone.type(implicitOptionScopes).isDefEq(implicitOptionNatType, implicitOptionScopes)
);
test("solved implicit parameters appear in normalized constructor types", () =>
    inferredImplicitNone.type(implicitOptionScopes).normalize(implicitOptionScopes).isDefEq(implicitOptionNatType, implicitOptionScopes)
);
test("an explicit constructor field infers its implicit parameter", () =>
    inferredImplicitSome.whnf(implicitOptionScopes) instanceof Inductive &&
    inferredImplicitSome.type(implicitOptionScopes).isDefEq(implicitOptionNatType, implicitOptionScopes)
);
test("family applications keep their parameters explicit", () => {
    const family = new CallExpr(
        new IdExpr(implicitOptionDefinition.name),
        new IdExpr(natDefinition.name)
    ).check(implicitOptionScopes);
    return family.whnf(implicitOptionScopes).isDefEq(implicitOptionNatType, implicitOptionScopes);
});
expectThrows("implicit constructor parameter is inferred, not consumed as an explicit argument", () =>
    new CallExpr(new IdExpr(implicitNoneCons.name), new IdExpr(natDefinition.name)).check(implicitOptionScopes)
);

// an explicit application can expose another implicit binder.
//               vvvvvvvvvv this part is implicit
// (x : Nat) -> {A : Type 0} -> (value : A) -> Nat
const mixedExplicitName = new Name("mixedExplicit");
const mixedImplicitName = new Name("mixedImplicit");
const mixedValueName = new Name("mixedValue");
const mixedFunctionName = new Name("mixedFunction");
const mixedFunction = new Pi(mixedExplicitName, natType, new Pi(mixedImplicitName, new Universe(0), new Pi(
    mixedValueName, new Variable(mixedImplicitName, new Universe(0)), zero
), true));
const mixedFunctionType = mixedFunction.type(implicitOptionScopes);
const mixedFunctionScopes: Scopes = {
    ...implicitOptionScopes,
    tc: implicitOptionScopes.tc.extend(mixedFunctionName.id, mixedFunctionType),
    vc: implicitOptionScopes.vc.extend(mixedFunctionName.id, mixedFunction)
};
const mixedApplication = new CallExpr(
    new CallExpr(new IdExpr(mixedFunctionName), new IdExpr(zeroCons.name)),
    new IdExpr(zeroCons.name)
).check(mixedFunctionScopes);
test("Pi implicitness survives conversion to PiType", () =>
    mixedFunctionType instanceof PiType && !mixedFunctionType.implicit &&
    mixedFunctionType.outType.apply(zero, mixedFunctionType.outType.scopes) instanceof PiType &&
    (mixedFunctionType.outType.apply(zero, mixedFunctionType.outType.scopes) as PiType).implicit
);
test("application elaboration inserts implicits exposed after explicit arguments", () =>
    mixedApplication instanceof Call &&
    mixedApplication.func instanceof Call &&
    mixedApplication.func.func instanceof Call &&
    mixedApplication.type(mixedFunctionScopes).isDefEq(natType, mixedFunctionScopes)
);
test("implicit function metadata survives evaluation and normalization", () => {
    const e = mixedFunction.evaluateIn(implicitOptionScopes);
    const et = e.type(implicitOptionScopes);
    const n = e.normalize(implicitOptionScopes);
    const nt = n.type(implicitOptionScopes);
    return et instanceof PiType && !et.implicit &&
        et.outType.apply(zero, et.outType.scopes) instanceof PiType &&
        (et.outType.apply(zero, et.outType.scopes) as PiType).implicit &&
        nt instanceof PiType && !nt.implicit &&
        nt.outType.apply(zero, nt.outType.scopes) instanceof PiType &&
        (nt.outType.apply(zero, nt.outType.scopes) as PiType).implicit;
});

// "positivity checking"
// weird name, but it's important!
function constantPiTypeForPositivity(binder: Name, domain: Term, codomain: Term, capturedScopes: Scopes) {
    return new PiType(binder, domain, new TypeClosure(binder, domain, _ => codomain, capturedScopes, codomain));
}
test("positivity checker accepts direct recursive Nat, Vec, and Tree fields", () => {
    natDefinition.validatePositivity(natInfo.scopes);
    vecDefinition.validatePositivity(vecScopes);
    treeDefinition.validatePositivity(treeInfo.scopes);
    return true;
});
const negativeDefinition = new InductiveDefinition(
    new Name("Negative"), 0, [], [], [{
        name: new Name("negative"),
        fields: [{
            binder: new Name("handler"),
            type: fieldScopes => constantPiTypeForPositivity(
                new Name("negativeInput"),
                new InductiveTypeValue(negativeDefinition, [], []),
                natType,
                fieldScopes
            )
        }]
    }]
);
test("positivity checker rejects recursive occurrences in function domains", () => {
    try {
        negativeDefinition.install(treeInfo.scopes);
        return false;
    } catch(error) {
        return error instanceof Error && error.message.includes("negative position");
    }
});

const nestedPositiveDefinition = new InductiveDefinition(
    new Name("NestedPositive"), 0, [], [], [{
        name: new Name("nestedPositive"),
        fields: [{
            binder: new Name("nested"),
            type: _ => new InductiveTypeValue(
                optionDefinition,
                [new InductiveTypeValue(nestedPositiveDefinition, [], [])],
                []
            )
        }]
    }]
);

const nonUniformParameter = new Name("UniformA");
const nonUniformDefinition = new InductiveDefinition(
    new Name("NonUniform"), 0,
    [{binder: nonUniformParameter, type: _ => new Universe(0)}],
    [],
    [{
        name: new Name("nonUniform"),
        fields: [{
            binder: new Name("recursive"),
            type: _ => new InductiveTypeValue(nonUniformDefinition, [natType], [])
        }]
    }]
);
test("positivity checker rejects non-uniform recursive parameters", () => {
    try {
        nonUniformDefinition.install(treeInfo.scopes);
        return false;
    } catch(error) {
        return error instanceof Error && error.message.includes("Non-uniform recursive parameters");
    }
});

const functionFieldDefinition = new InductiveDefinition(
    new Name("FunctionField"), 0, [], [], [{
        name: new Name("functionField"),
        fields: [{
            binder: new Name("handler"),
            type: fieldScopes => constantPiTypeForPositivity(new Name("input"), natType, natType, fieldScopes)
        }]
    }]
);
test("positivity checker permits non-recursive function fields", () => {
    functionFieldDefinition.install(treeInfo.scopes);
    return true;
});

test("positivity checker accepts nested positive recursion and derives a nested IH", () => {
    const nestedPositiveInfo = nestedPositiveDefinition.install(treeInfo.scopes);
    const occurrences = nestedPositiveDefinition.analyzeRecursiveOccurrences(
        nestedPositiveDefinition.constructors[0]!, [],
        nestedPositiveInfo.scopes
    );
    return occurrences.length == 1 && occurrences[0]!.plan.kind == "nested";
});

// to test nested occurence checks, I'll use "Rose", which is basically a fancier "List"
// where instead of (A, List<A>) it can be (A, SomeContainer<Rose<A>>)
function buildNestedRoseFixture() {
    // Rose<A> = leaf : A -> Rose<A>
    //         | node : A -> List<Rose<A>> -> Rose<A>
    const roseParameter = new Name("RoseA");
    const roseLeafCons: ConstructorDefinition = {
        name: new Name("roseLeaf"),
        fields: [{
            binder: new Name("roseLeafLabel"),
            type: fieldScopes => scopedValue(fieldScopes, roseParameter)
        }]
    };
    const roseNodeCons: ConstructorDefinition = {
        name: new Name("roseNode"),
        fields: [
            {binder: new Name("roseNodeLabel"), type: fieldScopes => scopedValue(fieldScopes, roseParameter)},
            {binder: new Name("roseNodeChildren"), type: fieldScopes => new InductiveTypeValue(
                listDefinition,
                [new InductiveTypeValue(
                    roseDefinition,
                    [scopedValue(fieldScopes, roseParameter)],
                    []
                )],
                []
            )}
        ]
    };
    let roseDefinition!: InductiveDefinition;
    roseDefinition = new InductiveDefinition(
        new Name("Rose"), 0,
        [{binder: roseParameter, type: _ => new Universe(0)}],
        [],
        [roseLeafCons, roseNodeCons]
    );
    // vvv this install will only work if nested positivity checking works
    const roseInfo = roseDefinition.install(preludeListInfo.scopes);
    const roseType = new InductiveTypeValue(roseDefinition, [natType], []);
    const listRoseType = listType(roseType);
    // build some values
    const makeList = (items: Term[]) => {
        let result: Term = listNil(roseType);
        for(let i = items.length - 1; i >= 0; i--) {
            result = listCons(roseType, items[i]!, result);
        }
        return result;
    };
    const makeLeaf = () => new Inductive(roseDefinition, roseLeafCons, [natType], [zero], []);
    const makeNode = (children: Term[]): Term => new Inductive(
        roseDefinition, roseNodeCons, [natType], [zero, makeList(children)], []
    );
    const roseValue = makeNode([makeNode([makeLeaf()]), makeLeaf()]);

    // P : Rose Nat -> Type
    const motiveValueName = new Name("roseMotiveValue");
    const motiveInputName = new Name("roseMotiveInput");
    const natFunctionType = new PiType(motiveInputName, natType, new TypeClosure(
        motiveInputName, natType, _ => natType, roseInfo.scopes, natType
    ));
    const roseMotive = new Pi(
        motiveValueName,
        roseType,
        natFunctionType
    ).evaluateIn(roseInfo.scopes);
    // create the "lifting plan"...
    const parameterScopes = roseDefinition.scopesForParameters([natType], roseInfo.scopes);
    const labelVariable = new Variable(roseNodeCons.fields[0]!.binder, natType);
    const childrenVariable = new Variable(roseNodeCons.fields[1]!.binder, listRoseType);
    const nodeFieldScopes = childrenVariable.addTo(labelVariable.addTo(parameterScopes));
    const occurrences = roseDefinition.analyzeRecursiveOccurrences(
        roseNodeCons,
        [natType],
        roseInfo.scopes,
        [labelVariable, childrenVariable]
    );
    const nestedOccurrence = occurrences[0]!;
    if(nestedOccurrence.plan.kind != "nested") {
        throw new Error("Expected Rose.node children to have a nested occurrence plan");
    }
    const lifting = nestedOccurrence.plan.lifting;
    const allListDefinition = lifting.liftedDefinition;
    const nestedIHType = roseDefinition.occurrenceHypothesisType(
        nestedOccurrence.plan,
        roseMotive,
        childrenVariable,
        nodeFieldScopes
    );
    const predicateValueName = new Name("rosePredicateValue");
    const predicateValue = new Variable(predicateValueName, roseType);
    const rosePredicate = new Pi(
        predicateValueName,
        roseType,
        new Call(roseMotive, predicateValue)
    ).evaluateIn(roseInfo.scopes);

    // build the eliminator for `List`'s recursion family thing
    const valuesName = new Name("allRoseValues");
    const valuesVariable = new Variable(valuesName, listRoseType);
    const evidenceName = new Name("allRoseEvidence");
    const evidenceType = new InductiveTypeValue(
        allListDefinition, [roseType, rosePredicate], [valuesVariable]
    );
    const allListMotive = new Pi(
        valuesName,
        listRoseType,
        new Pi(evidenceName, evidenceType, natFunctionType)
    ).evaluateIn(roseInfo.scopes);

    const allListNilCons = lifting.liftedConstructors.get(listNilCons.name.id)!;
    const allListConsCons = lifting.liftedConstructors.get(listConsCons.name.id)!;
    const headName = new Name("allRoseHead"), headVariable = new Variable(headName, roseType);
    const tailName = new Name("allRoseTail"), tailVariable = new Variable(tailName, listRoseType);
    const headIHName = new Name("allRoseHeadIH");
    const headIHType = new Call(rosePredicate, headVariable);
    const headIHVariable = new Variable(headIHName, headIHType);
    const tailIHName = new Name("allRoseTailIH"), tailIHType = new InductiveTypeValue(
        allListDefinition, [roseType, rosePredicate], [tailVariable]
    );
    const tailRecursorIHName = new Name("allRoseTailRecursorIH");
    const tailRecursorIHVariable = new Variable(tailRecursorIHName, natFunctionType);
    const composeInputName = new Name("allRoseComposeInput");
    const composeInputVariable = new Variable(composeInputName, natType);
    const composeFunctions = new Pi(composeInputName, natType, new Call(
            headIHVariable, new Call(tailRecursorIHVariable, composeInputVariable)
    ));

    // all_cons has fields head, tail, headIH, tailIH, ...
    const allListConsCase = new Pi(headName, roseType, new Pi(
        tailName, listRoseType, new Pi(
            headIHName, headIHType, new Pi(
                tailIHName, tailIHType, new Pi(tailRecursorIHName, natFunctionType, composeFunctions)
            )
        )
    ));
    const allListNilInputName = new Name("allRoseNilInput");
    const allListNilInput = new Variable(allListNilInputName, natType);
    const allListNilCase = new Pi(allListNilInputName, natType, allListNilInput);
    // the Rose.node branch binds the AllList evidence
    const nodeIHName = new Name("roseNodeChildrenIH");
    const nodeIHVariable = new Variable(nodeIHName, nestedIHType);
    const nodeAllListRecursor = new InductiveRec(
        allListDefinition, [roseType, rosePredicate], allListMotive,
        new Map<symbol, Term>([
            [allListNilCons.name.id, allListNilCase],
            [allListConsCons.name.id, allListConsCase]
        ]), nodeIHVariable
    );
    const roseNodeCase = new Pi(
        roseNodeCons.fields[0]!.binder,
        natType,
        new Pi(
            roseNodeCons.fields[1]!.binder,
            listRoseType,
            new Pi(nodeIHName, nestedIHType, nodeAllListRecursor)
        )
    );
    const leafInputName = new Name("roseLeafInput");
    const leafInputVariable = new Variable(leafInputName, natType);
    const successorFunction = scopedValue(roseInfo.scopes, succCons.name);
    const roseLeafCase = new Pi(
        roseLeafCons.fields[0]!.binder, natType,
        new Pi(leafInputName, natType, new Call(successorFunction, leafInputVariable))
    );
    const roseRecursor = new InductiveRec(
        roseDefinition, [natType], roseMotive,
        new Map<symbol, Term>([
            [roseLeafCons.name.id, roseLeafCase],
            [roseNodeCons.name.id, roseNodeCase]
        ]), roseValue
    );
    return {
        listDefinition,
        roseDefinition,
        scopes: roseInfo.scopes,
        roseType,
        allListDefinition,
        natFunctionType,
        nestedIHType,
        nestedPlan: nestedOccurrence.plan,
        roseValue,
        roseRecursor
    };
}
// whew, that was a lot.

test("positivity checker accepts List<Rose<A>> and derives a nested lifting plan", () => {
    const fixture = buildNestedRoseFixture();
    return fixture.nestedPlan.kind == "nested" &&
        fixture.nestedPlan.familyType.definition == fixture.listDefinition &&
        fixture.nestedPlan.lifting.liftedDefinition == fixture.allListDefinition;
});
test("Rose.node receives an indexed AllList induction hypothesis", () => {
    const fixture = buildNestedRoseFixture();
    return fixture.nestedIHType instanceof InductiveTypeValue &&
        fixture.nestedIHType.definition == fixture.allListDefinition &&
        fixture.nestedIHType.indices.length == 1 &&
        fixture.roseRecursor.type(fixture.scopes).isDefEq(fixture.natFunctionType, fixture.scopes);
});
test("nested List/Rose induction hypotheses are constructed and consumed during reduction", () => {
    const fixture = buildNestedRoseFixture();
    const functionResult = fixture.roseRecursor.whnf(fixture.scopes);
    const result = new Call(functionResult, zero).whnf(fixture.scopes);
    return result.isDefEq(successor(successor(zero)), fixture.scopes);
});

/** ok, now for a different `Rose`. this one uses pairs instead of lists.
if `mode` is true, both parameters will be tracked as separate `Rose`s */
function buildNestedPairRoseFixture(mode: boolean) {
    const roseA = new Name(`NestedPairRoseA_${mode}`);
    const leafCons: ConstructorDefinition = {
        name: new Name(`nestedPairRoseLeaf_${mode}`),
        fields: [{
            binder: new Name(`nestedPairRoseLabel_${mode}`),
            type: s => scopedValue(s, roseA)
        }]
    };
    let roseDefinition!: InductiveDefinition; // recursion, oh no...
    const nodeCons: ConstructorDefinition = {
        name: new Name(`nestedPairRoseNode_${mode}`), fields: [{
            binder: new Name(`nestedPairRosePair_${mode}`), type: s => {
                const recursiveRose = new InductiveTypeValue(
                    roseDefinition, [scopedValue(s, roseA)], []
                );
                return pairType(recursiveRose, mode ? recursiveRose : scopedValue(s, roseA));
            }
        }]
    };
    roseDefinition = new InductiveDefinition(
        new Name(`NestedPairRose_${mode}`), 0,
        [{binder: roseA, type: _ => new Universe(0)}],
        [],
        [leafCons, nodeCons]
    );
    const roseInfo = roseDefinition.install(preludePairInfo.scopes);
    const roseType = new InductiveTypeValue(roseDefinition, [natType], []);
    const recursivePairType = pairType(roseType, mode ? roseType : natType);
    const occurrences = roseDefinition.analyzeRecursiveOccurrences(
        nodeCons,
        [natType],
        roseInfo.scopes,
        [new Variable(nodeCons.fields[0]!.binder, recursivePairType)]
    );
    const nestedPlan = occurrences[0]!.plan;
    if(nestedPlan.kind != "nested") throw new Error("Expected nested Pair occurrence in Rose.node");
    return {
        pairDefinition,
        pairCons,
        roseDefinition,
        leafCons,
        nodeCons,
        scopes: roseInfo.scopes,
        roseType,
        pairType: recursivePairType,
        nestedPlan
    };
}
// ok why are these things so long? I have got to find a more efficient way to do this induction

test("nested Pair<Rose, A> can track only the recursive parameter position", () => {
    const fixture = buildNestedPairRoseFixture(false);
    return fixture.nestedPlan.kind == "nested" &&
        fixture.nestedPlan.parameters.length == 1 &&
        fixture.nestedPlan.parameters[0]!.parameterIndex == 0 &&
        fixture.nestedPlan.lifting.trackedParameterIndices.length == 1 &&
        fixture.nestedPlan.lifting.trackedParameterIndices[0] == 0 &&
        fixture.nestedPlan.lifting.liftedDefinition.parameters.length == 3;
});
test("nested Pair<Rose, Rose> can track both parameter positions", () => {
    const fixture = buildNestedPairRoseFixture(true);
    const lifting = fixture.nestedPlan.lifting;
    const liftedPairConstructor = lifting.liftedConstructors.get(fixture.pairCons.name.id)!;
    return fixture.nestedPlan.kind == "nested" &&
        fixture.nestedPlan.parameters.length == 2 &&
        fixture.nestedPlan.parameters[0]!.parameterIndex == 0 &&
        fixture.nestedPlan.parameters[1]!.parameterIndex == 1 &&
        lifting.trackedParameterIndices.length == 2 &&
        lifting.trackedParameterIndices[0] == 0 &&
        lifting.trackedParameterIndices[1] == 1 &&
        lifting.liftedDefinition.parameters.length == 4 &&
        liftedPairConstructor.fields.length == 4;
});
test("nested Pair<Rose, Rose> constructs and consumes both induction hypotheses", () => {
    const fixture = buildNestedPairRoseFixture(true);
    const lifting = fixture.nestedPlan.lifting;
    const allPairDefinition = lifting.liftedDefinition;
    const allPairConstructor = lifting.liftedConstructors.get(fixture.pairCons.name.id)!;
    const functionTypeInputName = new Name("nestedPairFunctionTypeInput");
    const natFunctionType = new PiType(
        functionTypeInputName,
        natType,
        new TypeClosure(functionTypeInputName, natType, _ => natType, fixture.scopes, natType)
    );
    const roseMotiveValueName = new Name("nestedPairRoseMotiveValue");
    const roseMotive = new Pi(
        roseMotiveValueName,
        fixture.roseType,
        natFunctionType
    ).evaluateIn(fixture.scopes);
    const rosePredicateValueName = new Name("nestedPairRosePredicateValue");
    const rosePredicateValue = new Variable(rosePredicateValueName, fixture.roseType);
    const rosePredicate = new Pi(
        rosePredicateValueName,
        fixture.roseType,
        new Call(roseMotive, rosePredicateValue)
    ).evaluateIn(fixture.scopes);
    const allPairParameters = [fixture.roseType, fixture.roseType, rosePredicate, rosePredicate];
    const pairIndexName = new Name("nestedPairMotiveIndex");
    const pairIndex = new Variable(pairIndexName, fixture.pairType);
    const allPairEvidenceName = new Name("nestedPairMotiveEvidence");
    const allPairEvidenceType = new InductiveTypeValue(
        allPairDefinition,
        allPairParameters,
        [pairIndex]
    );
    const allPairMotive = new Pi(
        pairIndexName,
        fixture.pairType,
        new Pi(allPairEvidenceName, allPairEvidenceType, natFunctionType)
    ).evaluateIn(fixture.scopes);
    // extract the fields...
    const firstName = allPairConstructor.fields[0]!.binder;
    const secondName = allPairConstructor.fields[1]!.binder;
    const firstIHName = allPairConstructor.fields[2]!.binder;
    const secondIHName = allPairConstructor.fields[3]!.binder;
    const firstIH = new Variable(firstIHName, natFunctionType);
    const secondIH = new Variable(secondIHName, natFunctionType);
    const pairFunctionInputName = new Name("nestedPairFunctionInput");
    const input = new Variable(pairFunctionInputName, natType);
    const allPairCase = new Pi(firstName, fixture.roseType, new Pi(
            secondName, fixture.roseType, new Pi(
                firstIHName, natFunctionType, new Pi(
                    secondIHName, natFunctionType, new Pi(
                        pairFunctionInputName, natType,
                        new Call(firstIH, new Call(secondIH, input))
                    )
                )
            )
        )
    );
    const allPairRecursor = (evidence: Term) => new InductiveRec(
        allPairDefinition,
        allPairParameters,
        allPairMotive,
        new Map<symbol, Term>([[allPairConstructor.name.id, allPairCase]]),
        evidence
    );
    const nodeFieldName = fixture.nodeCons.fields[0]!.binder;
    const nodeField = new Variable(nodeFieldName, fixture.pairType);
    const nodeFieldScopes = nodeField.addTo(fixture.scopes);
    const nodeIHType = fixture.roseDefinition.occurrenceHypothesisType(
        fixture.nestedPlan,
        roseMotive,
        nodeField,
        nodeFieldScopes
    );
    const nodeIHName = new Name("nestedPairRoseNodeIH");
    const nodeIH = new Variable(nodeIHName, nodeIHType);
    const roseNodeCase = new Pi(
        nodeFieldName,
        fixture.pairType,
        new Pi(nodeIHName, nodeIHType, allPairRecursor(nodeIH))
    );
    const leafLabelName = fixture.leafCons.fields[0]!.binder;
    const leafInputName = new Name("nestedPairLeafInput");
    const leafInput = new Variable(leafInputName, natType);
    const succ = scopedValue(fixture.scopes, succCons.name);
    const roseLeafCase = new Pi(
        leafLabelName,
        natType,
        new Pi(leafInputName, natType, new Call(succ, leafInput))
    );
    
    const makeLeaf = () => new Inductive(
        fixture.roseDefinition,
        fixture.leafCons,
        [natType],
        [zero],
        []
    );
    const pairValue = pair(
        fixture.roseType, fixture.roseType, makeLeaf(), makeLeaf()
    );
    const roseValue = new Inductive(
        fixture.roseDefinition,
        fixture.nodeCons,
        [natType],
        [pairValue],
        []
    );
    const roseRecursor = new InductiveRec(
        fixture.roseDefinition,
        [natType],
        roseMotive,
        new Map<symbol, Term>([
            [fixture.leafCons.name.id, roseLeafCase],
            [fixture.nodeCons.name.id, roseNodeCase]
        ]),
        roseValue
    );
    const functionResult = roseRecursor.whnf(fixture.scopes);
    const applied = new Call(functionResult, zero).whnf(fixture.scopes);
    return applied.isDefEq(successor(successor(zero)), fixture.scopes);
});

test("combined lifting adds one recursive IH for a two-parameter recursive container", () => {
    const biListA = new Name("CombinedBiListA");
    const biListB = new Name("CombinedBiListB");
    const biListNil: ConstructorDefinition = {
        name: new Name("combinedBiListNil"),
        fields: []
    };
    let biListDefinition!: InductiveDefinition;
    const biListCons: ConstructorDefinition = {
        name: new Name("combinedBiListCons"),
        fields: [
            {binder: new Name("combinedBiListHeadA"), type: s => scopedValue(s, biListA)},
            {binder: new Name("combinedBiListHeadB"), type: s => scopedValue(s, biListB)},
            {
                binder: new Name("combinedBiListTail"), type: s => new InductiveTypeValue(
                    biListDefinition,
                    [scopedValue(s, biListA), scopedValue(s, biListB)],
                    []
                )
            }
        ]
    };
    biListDefinition = new InductiveDefinition(
        new Name("CombinedBiList"), 0,
        [{binder: biListA, type: _ => new Universe(0)}, {binder: biListB, type: _ => new Universe(0)}],
        [],
        [biListNil, biListCons]
    );
    const info = biListDefinition.install(treeInfo.scopes);
    const lifting = biListDefinition.deriveParameterLifting([0, 1], info.scopes);
    const liftedCons = lifting.liftedConstructors.get(biListCons.name.id)!;
    const plans = lifting.constructors.get(biListCons.name.id)!;
    return lifting.trackedParameterIndices.length == 2 &&
        plans[0]!.parameterOccurrences.length == 1 &&
        plans[1]!.parameterOccurrences.length == 1 &&
        plans[2]!.recursive &&
        liftedCons.fields.length == 6 &&
        liftedCons.fields[3]!.binder.name.includes("ih_1") &&
        liftedCons.fields[4]!.binder.name.includes("ih_2") &&
        liftedCons.fields[5]!.binder.name.includes("ih");
});

describe("propositional equality and J", () => {
    const emptyScopes: Scopes = {tc: new TypeContext(), vc: new ValueContext(), mc: new MetaContext()};
    const eqInfo = installEq(installNat(emptyScopes).scopes);
    const eqTheorems = {...eqInfo, ...installEqTheorems(eqInfo.scopes)};
    const scopes = eqTheorems.scopes;

    it("defines equality with the left endpoint as a parameter and the right endpoint as an index", () => {
        expect(eqDefinition.parameters).toHaveLength(2);
        expect(eqDefinition.indices).toHaveLength(1);
        expect(eqDefinition.constructors).toEqual([reflConstructor]);
    });

    it("constructs reflexivity at Eq A x x", () => {
        const proof = refl(natType, zero);
        expect(proof.type(scopes).isDefEq(eqType(natType, zero, zero), scopes)).toBe(true);
    });

    it("installs refl with the expected constructor type", () => {
        const reflFunction = eqTheorems.constructorTerms.get(reflConstructor.name.id)!;
        const appliedRefl = new Call(new Call(reflFunction, natType), zero);
        expect(appliedRefl.type(scopes).isDefEq(eqType(natType, zero, zero), scopes)).toBe(true);
    });

    it("does not make reflexivity inhabit an equality between distinct endpoints", () => {
        const one = successor(zero), proof = refl(natType, zero);
        expect(proof.type(scopes).isDefEq(eqType(natType, zero, one), scopes)).toBe(false);
    });

    it("installs J as an ordinary term in the supplied scope", () => {
        const installedJ = scopes.vc.get(jName.id);
        expect(installedJ).toBe(eqTheorems.jTerm);
        expect(scopes.tc.get(jName.id)).toBe(eqTheorems.jType);
        const checkedIdentifier = new IdExpr(jName).check(scopes);
        expect(checkedIdentifier.type(scopes).isDefEq(eqTheorems.jType, scopes)).toBe(true);
    });

    it("J has a dependent function type", () => {
        expect(eqTheorems.jType.toString()).toContain("J_A");
        expect(eqTheorems.jTerm.type(scopes).isDefEq(eqTheorems.jType, scopes)).toBe(true);
    });

    it("J computes to its base case on reflexivity", () => {
        const motiveYName = new Name("J_constant_motive_y");
        const motiveY = new Variable(motiveYName, natType);
        const motiveProofName = new Name("J_constant_motive_proof");
        const motive = new Pi(motiveYName, natType, new Pi(
            motiveProofName, eqType(natType, zero, motiveY), natType
        ));
        const proof = refl(natType, zero);
        const application = applyMany(eqTheorems.jTerm, [natType, zero, motive, zero, zero, proof]);
        expect(application.type(scopes).isDefEq(natType, scopes)).toBe(true);
        expect(application.whnf(scopes).isDefEq(zero, scopes)).toBe(true);
    });

    it("supports a motive that depends on the equality proof itself", () => {
        const motiveYName = new Name("J_proof_dependent_y");
        const motiveY = new Variable(motiveYName, natType);
        const motiveProofName = new Name("J_proof_dependent_proof");
        const motiveProofType = eqType(natType, zero, motiveY);
        const motiveProof = new Variable(motiveProofName, motiveProofType);
        const motive = new Pi(motiveYName, natType, new Pi(
            motiveProofName,
            motiveProofType,
            eqType(motiveProofType, motiveProof, motiveProof)
        ));

        const baseEqualityType = eqType(natType, zero, zero);
        const baseProof = refl(natType, zero);
        const baseCase = refl(baseEqualityType, baseProof);
        const result = applyMany(
            eqTheorems.jTerm,
            [natType, zero, motive, baseCase, zero, baseProof]
        );
        const expectedType = eqType(baseEqualityType, baseProof, baseProof);
        expect(result.type(scopes).isDefEq(expectedType, scopes)).toBe(true);
        expect(result.whnf(scopes).isDefEq(baseCase, scopes)).toBe(true);
    });

    it("does not reduce J when its equality proof is neutral", () => {
        const rightName = new Name("J_neutral_right");
        const right = new Variable(rightName, natType);
        const rightScopes = right.addTo(scopes);

        const proofName = new Name("J_neutral_proof");
        const proof = new Variable(proofName, eqType(natType, zero, right));
        const proofScopes = proof.addTo(rightScopes);

        const motiveYName = new Name("J_neutral_motive_y");
        const motiveY = new Variable(motiveYName, natType);
        const motiveProofName = new Name("J_neutral_motive_proof");
        const motiveProofType = eqType(natType, zero, motiveY);
        const motiveProof = new Variable(motiveProofName, motiveProofType);
        const motive = new Pi(motiveYName, natType, new Pi(
            motiveProofName,
            motiveProofType,
            eqType(motiveProofType, motiveProof, motiveProof)
        ));
        const baseEqualityType = eqType(natType, zero, zero);
        const baseProof = refl(natType, zero);
        const baseCase = refl(baseEqualityType, baseProof);
        const application = applyMany(
            eqTheorems.jTerm,
            [natType, zero, motive, baseCase, right, proof]
        );
        expect(application.type(proofScopes).isDefEq(
            eqType(eqType(natType, zero, right), proof, proof), proofScopes
        )).toBe(true);
        expect(application.whnf(proofScopes)).toBeInstanceOf(InductiveRec);
    });
    it("installs symmetry and transitivity correctly", () => {
        expect(scopes.vc.get(symmName.id)).toBe(eqTheorems.symmTerm);
        expect(scopes.tc.get(symmName.id)).toBe(eqTheorems.symmType);
        expect(scopes.vc.get(transName.id)).toBe(eqTheorems.transTerm);
        expect(scopes.tc.get(transName.id)).toBe(eqTheorems.transType);
        expect(eqTheorems.symmTerm.type(scopes).isDefEq(eqTheorems.symmType, scopes)).toBe(true);
        expect(eqTheorems.transTerm.type(scopes).isDefEq(eqTheorems.transType, scopes)).toBe(true);
        expect(new IdExpr(symmName).check(scopes).type(scopes).isDefEq(eqTheorems.symmType, scopes)).toBe(true);
        expect(new IdExpr(transName).check(scopes).type(scopes).isDefEq(eqTheorems.transType, scopes)).toBe(true);
    });

    it("symmetry has the expected type and maps refl to refl", () => {
        const proof = refl(natType, zero);
        const result = applyMany(eqTheorems.symmTerm, [natType, zero, zero, proof]);

        expect(result.type(scopes).isDefEq(eqType(natType, zero, zero), scopes)).toBe(true);
        expect(result.whnf(scopes).isDefEq(proof, scopes)).toBe(true);
    });

    it("symmetry remains stuck on a neutral equality proof", () => {
        const rightName = new Name("sym_neutral_right");
        const right = new Variable(rightName, natType);
        const rightScopes = right.addTo(scopes);
        const proofName = new Name("sym_neutral_proof");
        const proof = new Variable(proofName, eqType(natType, zero, right));
        const proofScopes = proof.addTo(rightScopes);
        const result = applyMany(eqTheorems.symmTerm, [natType, zero, right, proof]);

        expect(result.type(proofScopes).isDefEq(eqType(natType, right, zero), proofScopes)).toBe(true);
        expect(result.whnf(proofScopes)).toBeInstanceOf(InductiveRec);
    });

    it("transitivity has the expected type and maps two refl proofs to refl", () => {
        const firstProof = refl(natType, zero);
        const secondProof = refl(natType, zero);
        const result = applyMany(eqTheorems.transTerm, [
            natType, zero, zero, zero, firstProof, secondProof
        ]);

        expect(result.type(scopes).isDefEq(eqType(natType, zero, zero), scopes)).toBe(true);
        expect(result.whnf(scopes).isDefEq(firstProof, scopes)).toBe(true);
    });

    it("transitivity remains stuck when the second equality proof is neutral", () => {
        const rightName = new Name("trans_neutral_right");
        const right = new Variable(rightName, natType), rightScopes = right.addTo(scopes);
        const firstProof = refl(natType, zero);
        const proofName = new Name("trans_neutral_proof");
        const secondProof = new Variable(proofName, eqType(natType, zero, right));
        const proofScopes = secondProof.addTo(rightScopes);
        const result = applyMany(eqTheorems.transTerm, [
            natType, zero, zero, right, firstProof, secondProof
        ]);

        expect(result.type(proofScopes).isDefEq(eqType(natType, zero, right), proofScopes)).toBe(true);
        expect(result.whnf(proofScopes)).toBeInstanceOf(InductiveRec);
    });

    it("transitivity returns its first proof when the second proof is reflexivity", () => {
        const middleName = new Name("trans_refl_middle");
        const middle = new Variable(middleName, natType), middleScopes = middle.addTo(scopes);
        const firstProofName = new Name("trans_refl_first_proof");
        const firstProof = new Variable(firstProofName, eqType(natType, zero, middle));
        const firstProofScopes = firstProof.addTo(middleScopes);
        const secondProof = refl(natType, middle);
        const result = applyMany(eqTheorems.transTerm, [
            natType, zero, middle, middle, firstProof, secondProof
        ]);
        expect(result.type(firstProofScopes).isDefEq(eqType(natType, zero, middle), firstProofScopes)).toBe(true);
        expect(result.whnf(firstProofScopes).isDefEq(firstProof, firstProofScopes)).toBe(true);
    });
});
