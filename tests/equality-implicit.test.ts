import { describe, expect, it } from "vitest";
import { applyMany, Call, Constant, emptyScopes, Name, Pi, PiType, Variable } from "../kernel/term.js";
import { CallExpr, IdExpr, PiExpr, UniverseExpr } from "../kernel/expression.js";
import { installEq, eqDefinition, eqType, refl, reflConstructor } from "../prelude/eq.js";
import { installNat, natDefinition, natType, successor, succCons, zero } from "../prelude/nat.js";
import { congrName, installEqTheorems, symmName, transName } from "../library/eq.js";

function installEquality() {
    const nat = installNat(emptyScopes());
    const eq = installEq(nat.scopes);
    const theorems = installEqTheorems(eq.scopes);
    return {nat, eq, theorems, scopes: theorems.scopes};
}

describe("implicit equality parameters", () => {
    it("marks constructor and theorem type parameters as implicit, but keeps Eq explicit", () => {
        const {scopes} = installEquality();
        const reflType = scopes.vc.get(reflConstructor.name.id)!.type(scopes).whnf(scopes);
        const symmType = scopes.vc.get(symmName.id)!.type(scopes).whnf(scopes);
        const transType = scopes.vc.get(transName.id)!.type(scopes).whnf(scopes);
        const eqFamilyType = scopes.vc.get(eqDefinition.name.id)!.type(scopes).whnf(scopes);
        expect(reflType).toBeInstanceOf(PiType);
        expect(symmType).toBeInstanceOf(PiType);
        expect(transType).toBeInstanceOf(PiType);
        expect(eqFamilyType).toBeInstanceOf(PiType);
        expect((reflType as PiType).implicit).toBe(true);
        expect((symmType as PiType).implicit).toBe(true);
        expect((transType as PiType).implicit).toBe(true);
        expect((eqFamilyType as PiType).implicit).toBe(false);
    });

    it("infers refl's type parameter from its value", () => {
        const {scopes} = installEquality();
        const xName = new Name("implicit_refl_x");
        const x = new Variable(xName, natType);
        const localScopes = x.addTo(scopes);
        const proof = CallExpr.all(new IdExpr(reflConstructor.name), new IdExpr(xName)).check(localScopes);
        expect(proof.type(localScopes).isDefEq(eqType(natType, x, x), localScopes)).toBe(true);
    });

    it("instantiates refl's inferred type parameter through an enclosing closure", () => {
        const {scopes} = installEquality();
        const aName = new Name("implicit_refl_A");
        const xName = new Name("implicit_refl_value");
        const genericRefl = PiExpr.all([
            [aName, new UniverseExpr()],
            [xName, new IdExpr(aName)]
        ], CallExpr.all(new IdExpr(reflConstructor.name), new IdExpr(xName))).evaluateIn(scopes);
        const proof = new Call(new Call(genericRefl, natType), zero);
        expect(proof.type(scopes).isDefEq(eqType(natType, zero, zero), scopes)).toBe(true);
        expect(proof.whnf(scopes).isDefEq(refl(natType, zero), scopes)).toBe(true);
    });

    it("omits the type parameter when applying symm and trans", () => {
        const {scopes} = installEquality();
        const xName = new Name("implicit_eq_x");
        const x = new Variable(xName, natType);
        const localScopes = x.addTo(scopes);
        const xExpr = new IdExpr(xName);
        const reflExpr = CallExpr.all(new IdExpr(reflConstructor.name), xExpr);
        const symmetry = CallExpr.all(new IdExpr(symmName), xExpr, xExpr, reflExpr).check(localScopes);
        expect(symmetry.type(localScopes).isDefEq(eqType(natType, x, x), localScopes)).toBe(true);
        const transitivity = CallExpr.all(
            new IdExpr(transName), xExpr, xExpr, xExpr, reflExpr, reflExpr
        ).check(localScopes);
        expect(transitivity.type(localScopes).isDefEq(eqType(natType, x, x), localScopes)).toBe(true);
    });

    it("infers both type parameters of congr from the function type", () => {
        const {scopes} = installEquality();
        const xName = new Name("implicit_congr_x");
        const x = new Variable(xName, natType);
        const localScopes = x.addTo(scopes);
        const argumentName = new Name("implicit_congr_argument");
        const succFunction = new PiExpr(
            argumentName,
            new IdExpr(natDefinition.name),
            new CallExpr(new IdExpr(succCons.name), new IdExpr(argumentName))
        );
        const xExpr = new IdExpr(xName);
        const proof = CallExpr.all(new IdExpr(reflConstructor.name), xExpr);
        const result = CallExpr.all(new IdExpr(congrName), succFunction, xExpr, xExpr, proof).check(localScopes);
        expect(result.type(localScopes).isDefEq(
            eqType(natType, successor(x), successor(x)), localScopes
        )).toBe(true);
    });

    it("still treats implicit arguments as real arguments in raw Term applications", () => {
        const {scopes} = installEquality();
        const symm = scopes.vc.get(symmName.id)!;
        const trans = scopes.vc.get(transName.id)!;
        const proof = refl(natType, zero);
        const directSymmetry = applyMany(symm, [natType, zero, zero, proof]);
        const directTransitivity = applyMany(trans, [natType, zero, zero, zero, proof, proof]);
        expect(directSymmetry.type(scopes).isDefEq(eqType(natType, zero, zero), scopes)).toBe(true);
        expect(directTransitivity.type(scopes).isDefEq(eqType(natType, zero, zero), scopes)).toBe(true);
    });
});

describe("equality congruence", () => {
    it("installs congruence as an ordinary J-derived function", () => {
        const {scopes, theorems} = installEquality();
        const congr = scopes.vc.get(congrName.id)!;
        expect(congr).toBeInstanceOf(Constant);
        expect(congr.toString()).toBe("Eq.congr");
        expect(scopes.vc.getDefinition(congrName.id)).toBe(theorems.congrTerm);
        expect(theorems.congrTerm.type(scopes).isDefEq(theorems.congrType, scopes)).toBe(true);
    });

    it("maps reflexivity through successor", () => {
        const {scopes} = installEquality();
        const congr = scopes.vc.get(congrName.id)!;
        const xName = new Name("congr_test_x");
        const x = new Variable(xName, natType);
        const succArg = new Name("congr_test_succ_arg");
        const succValue = new Variable(succArg, natType);
        const succFunction = new Pi(succArg, natType, successor(succValue));
        const proof = refl(natType, x);
        const result = applyMany(congr, [natType, natType, succFunction, x, x, proof]);
        const localScopes = x.addTo(scopes);
        expect(result.type(localScopes).isDefEq(
            eqType(natType, successor(x), successor(x)), localScopes
        )).toBe(true);
        expect(result.whnf(localScopes).isDefEq(
            refl(natType, successor(x)), localScopes
        )).toBe(true);
    });
});
