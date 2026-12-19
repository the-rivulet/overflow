import { describe, expect, it } from "vitest";
import { ConstructorDefinition, Inductive, InductiveDefinition } from "../inductive/inductive.js";
import { CallExpr, IdExpr, PiExpr, PiTypeExpr, UniverseExpr } from "../kernel/expression.js";
import { Call, ClosedPi, ClosedPiType, emptyScopes, Name, Pi, Scopes, Term, Universe, ValueContext, Variable } from "../kernel/term.js";
import { bindNew, test, testDefEq } from "./helpers.js";

const scopes = emptyScopes();

testDefEq("identical universes are definitionally equal", () => [new Universe(0), new Universe(0), scopes, true] as const);
testDefEq("different universes are not definitionally equal", () => [new Universe(0), new Universe(1), scopes, false] as const);

const sharedName = new Name("x"), sharedType = new Universe(0);
const sameSymbol = bindNew(scopes, sharedName, sharedType);
const sameSymbolCopy = new Variable(sharedName, sharedType);
testDefEq("variables with the same symbol are equal", () => [sameSymbol.variable, sameSymbolCopy, sameSymbol.scopes, true] as const);

const firstVariable = bindNew(scopes, new Name("x"), sharedType);
const secondVariable = bindNew(firstVariable.scopes, new Name("x"), sharedType);
testDefEq("variables with the same name but different symbols are unequal", () => [firstVariable.variable, secondVariable.variable, secondVariable.scopes, false] as const);

const leftPiType = (x => new PiTypeExpr(x, new UniverseExpr(0), new IdExpr(x)))(new Name("x")).check(scopes);
const rightPiType = (y => new PiTypeExpr(y, new UniverseExpr(0), new IdExpr(y)))(new Name("y")).check(scopes);
testDefEq("alpha-equivalent dependent function types are equal", () => [leftPiType, rightPiType, scopes, true] as const);

const piTypeA = new PiTypeExpr(new Name("x"), new UniverseExpr(0), new UniverseExpr(0)).check(scopes);
const piTypeB = new PiTypeExpr(new Name("y"), new UniverseExpr(1), new UniverseExpr(0)).check(scopes);
const piTypeC = new PiTypeExpr(new Name("z"), new UniverseExpr(0), new UniverseExpr(1)).check(scopes);
testDefEq("dependent function types with different domains are unequal", () => [piTypeA, piTypeB, scopes, false] as const);
testDefEq("dependent function types with different codomains are unequal", () => [piTypeA, piTypeC, scopes, false] as const);

const identityApplication = (x => new CallExpr(
    new PiExpr(x, new UniverseExpr(1), new IdExpr(x)),
    new UniverseExpr(0)
))(new Name("x")).check(scopes);
testDefEq("identity applied to an argument equals that argument", () => [identityApplication, new Universe(0), scopes, true] as const);

const functionType = new PiTypeExpr(new Name("x"), new UniverseExpr(0), new UniverseExpr(0)).check(scopes);
const neutralFunction = bindNew(scopes, new Name("f"), functionType);
const neutralA = bindNew(neutralFunction.scopes, new Name("A"), new Universe(0));
const neutralB = bindNew(neutralA.scopes, new Name("B"), new Universe(0));
const applicationA = new Call(neutralFunction.variable, neutralA.variable);
const applicationACopy = new Call(neutralFunction.variable, neutralA.variable);
const applicationB = new Call(neutralFunction.variable, neutralB.variable);
testDefEq("neutral applications with equal functions and arguments are equal", () => [applicationA, applicationACopy, neutralB.scopes, true] as const);
testDefEq("neutral applications with different arguments are unequal", () => [applicationA, applicationB, neutralB.scopes, false] as const);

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
testDefEq("closures capturing the same environment are equal", () => [identityAtType0, identityAtType0Again, scopes, true] as const);
testDefEq("closures capturing different parameter types are unequal", () => [identityAtType0, identityAtFunctionType, scopes, false] as const);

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
testDefEq("nested dependent function types are alpha-equivalent", () => [nestedType1, nestedType2, scopes, true] as const);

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
testDefEq("nested functions preserve alpha-equivalence", () => [nestedFunction1, nestedFunction2, scopes, true] as const);
testDefEq("nested functions distinguish different captured binders", () => [nestedFunction2, nestedFunction3, scopes, false] as const);

const capturedFunction = nestedFunction1.evaluateIn(scopes);

// specialization!
it("capturing a function preserves the values supplied to its nested closures", () => {
    expect(capturedFunction).toBeInstanceOf(ClosedPi);
    const functionAfterA = (capturedFunction as ClosedPi).closure().apply(new Universe());
    expect(functionAfterA).toBeInstanceOf(ClosedPi);
    const nestedClosure = functionAfterA as ClosedPi;
    const neutralX1 = bindNew(scopes, new Name("x1"), new Universe());
    const neutralX2 = bindNew(neutralX1.scopes, new Name("x2"), new Universe());
    const closureX1 = nestedClosure.closure().apply(neutralX1.variable);
    const closureX1Again = nestedClosure.closure().apply(neutralX1.variable);
    const closureX2 = nestedClosure.closure().apply(neutralX2.variable);
    expect(closureX1.isDefEq(closureX1Again, neutralX2.scopes)).toBe(true);
    expect(closureX1Again.isDefEq(closureX2, neutralX2.scopes)).toBe(false);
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
testDefEq("application arguments are beta-reduced before comparison", () => [fDoubleIdentityA, fA, neutralB2.scopes, true] as const);
testDefEq("beta-reduced arguments still distinguish different variables", () => [fDoubleIdentityA, fB, neutralB2.scopes, false] as const);

// utility function to ensure that re-applying `whnf` doesn't do anything special
function testWhnfIdempotence(description: string, term: Term, testScopes: Scopes) {
    const once = term.whnf(testScopes), twice = once.whnf(testScopes);
    test(description, () => (once.constructor == twice.constructor && once.isDefEq(twice, testScopes) && twice.isDefEq(once, testScopes)));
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
    test("ClosedPi evaluation preserves object identity", () => (evaluatedFunction.evaluate() == evaluatedFunction));
    test("ClosedPi preserves its original captured environment", () => (evaluatedFunction.myScopes.vc == originalVC));
    // applying the function should still return C, not D.
    const functionResult = evaluatedFunction.closure().apply(replacementD.variable);
    test("ClosedPi applications use the original captured environment", () => (functionResult instanceof Variable && functionResult.name.id == capturedC.variable.name.id));
});

const functionTypeTerm = (y => new PiTypeExpr(y, new UniverseExpr(0), new IdExpr(capturedC.variable.name)))(new Name("y")).check(replacementD.scopes);
const evaluatedFunctionType = functionTypeTerm.evaluate(originalVC);
describe("function evaluates to a ClosedPi (part 2)", () => {
    expect(evaluatedFunctionType).toBeInstanceOf(ClosedPiType);
    test("ClosedPiType evaluation preserves object identity", () => (evaluatedFunctionType.evaluate() == evaluatedFunctionType));
    test("ClosedPiType preserves its original captured environment", () => (evaluatedFunctionType.myScopes.vc == originalVC));
    const probe = new Variable(new Name("probe"), new Universe(0));
    const codomain = evaluatedFunctionType.outType.apply(probe);
    test("ClosedPiType codomain uses the original captured environment", () => (codomain instanceof Variable && codomain.name.id == capturedC.variable.name.id));
});

describe("ordinary term evaluation preserves fixed points", () => {
    const functionName = new Name("stableNeutralFunction");
    const argumentName = new Name("stableNeutralArgument");
    const neutralFunction = new Variable(functionName, new Universe(0));
    const neutralArgument = new Variable(argumentName, new Universe(0));
    const neutralCall = new Call(neutralFunction, neutralArgument);
    test("neutral Call.evaluate preserves identity", () => (neutralCall.evaluate(new ValueContext()) == neutralCall));
    test("neutral Call.evaluateIn preserves identity", () => (neutralCall.evaluateIn(scopes) == neutralCall));
    test("neutral Call.whnf preserves identity", () => (neutralCall.whnf(scopes) == neutralCall));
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
    test("Call.evaluateIn retains the full captured scope", () => (scopeCapturingCall.evaluateIn(capturedScopes) == capturedValue));
    const fieldBinder = new Name("stableCallField");
    const constructor: ConstructorDefinition = {
        name: new Name("stableCallConstructor"),
        fields: [{binder: fieldBinder, type: _ => new Universe(0)}]
    };
    const definition = new InductiveDefinition(
        new Name("StableCallContainer"), 0, [], [], [constructor]
    );
    const value = new Inductive(definition, constructor, [], [neutralCall], []);
    test("Inductive.evaluate reaches a fixed point through ordinary Call.evaluate", () => (value.evaluate(scopes.vc) == value));
    test("Inductive.evaluateIn reaches a fixed point through ordinary Call.evaluateIn", () => (value.evaluateIn(scopes) == value));
    test("Inductive.whnf stabilizes when a field contains a neutral call", () => (value.whnf(scopes) == value));
    const betaBinder = new Name("ordinaryEvaluationBetaBinder");
    const identityFunction = new Pi(betaBinder, new Universe(0), new Variable(betaBinder, new Universe(0)));
    const betaRedex = new Call(identityFunction, new Universe(0));
    const betaReducedValue = new Inductive(definition, constructor, [], [betaRedex], []).evaluate(scopes.vc);
    test("Inductive.evaluate uses regular Call.evaluate for beta-redex fields", () => (betaReducedValue instanceof Inductive && betaReducedValue.fields[0] instanceof Universe));
});
