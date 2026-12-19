import { ConstructorDefinition, Inductive, InductiveDefinition, InductiveTypeValue, scopedValue } from "../inductive/inductive.js";
import { CallExpr, IdExpr } from "../kernel/expression.js";
import { Call, emptyScopes, Name, Pi, PiType, Scopes, Universe, Variable } from "../kernel/term.js";
import { installBool } from "../prelude/bool.js";
import { installNat, natDefinition, natType, zero, zeroCons } from "../prelude/nat.js";
import { installOption } from "../prelude/option.js";
import { expectThrows, test } from "./helpers.js";

const scopes = emptyScopes();
const boolInfo = installBool(scopes);
const natInfo = installNat(boolInfo.scopes);
const optionInfo = installOption(natInfo.scopes);
const optionScopes = optionInfo.scopes;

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

