import { describe, expect, it } from "vitest";
import { applyMany, Call, emptyScopes, Name, Pi, PiType, Variable } from "../kernel/term.js";
import { Inductive } from "../inductive/inductive.js";
import { eqDefinition, installEq, eqType, refl, reflConstructor } from "../prelude/eq.js";
import { installNat, addName, natDefinition, natType, successor, succCons, zero } from "../prelude/nat.js";
import { addZeroRightName, installNatTheorems } from "../library/nat.js";
import { congrName, installEqTheorems, symmName, transName } from "../library/eq.js";
import { installAll } from "../kernel/install.js";
import { CallExpr, IdExpr, PiExpr, UniverseExpr } from "../kernel/expression.js";

const prelude = installAll(emptyScopes(), {
    nat: installNat,
    eq: installEq,
    eqTheorems: installEqTheorems,
    natTheorems: installNatTheorems
});
const scopes = prelude.scopes;

const one = successor(zero), two = successor(one), three = successor(two);
const add = scopes.vc.get(addName.id)!;
const congr = scopes.vc.get(congrName.id)!;
const symm = scopes.vc.get(symmName.id)!;
const trans = scopes.vc.get(transName.id)!;
const addZeroRight = scopes.vc.get(addZeroRightName.id)!;

describe("natural-number addition", () => {
    it("installs addition as a curried Nat -> Nat -> Nat function", () => {
        expect(prelude.nat.addTerm.type(scopes).isDefEq(prelude.nat.addType, scopes)).toBe(true);
        expect(applyMany(add, [zero, two]).type(scopes).isDefEq(natType, scopes)).toBe(true);
    });

    it("computes addition by recursion on the first argument", () => {
        expect(applyMany(add, [zero, two]).normalize(scopes).isDefEq(two, scopes)).toBe(true);
        expect(applyMany(add, [one, two]).normalize(scopes).isDefEq(three, scopes)).toBe(true);
        expect(applyMany(add, [two, one]).normalize(scopes).isDefEq(three, scopes)).toBe(true);
    });
});

describe("implicit equality parameters", () => {
    it("marks constructor and theorem type parameters as implicit, but keeps Eq explicit", () => {
        const reflType = scopes.vc.get(reflConstructor.name.id)!.type(scopes).whnf(scopes);
        const symmType = symm.type(scopes).whnf(scopes);
        const transType = trans.type(scopes).whnf(scopes);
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
        const xName = new Name("implicit_refl_x");
        const x = new Variable(xName, natType);
        const localScopes = x.addTo(scopes);
        const proof = CallExpr.all(
            new IdExpr(reflConstructor.name),
            new IdExpr(xName)
        ).check(localScopes);
        expect(proof.type(localScopes).isDefEq(eqType(natType, x, x), localScopes)).toBe(true);
    });

    it("instantiates refl's inferred type parameter through an enclosing closure", () => {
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
        const xName = new Name("implicit_eq_x");
        const x = new Variable(xName, natType);
        const localScopes = x.addTo(scopes);
        const xExpr = new IdExpr(xName);
        const reflExpr = CallExpr.all(new IdExpr(reflConstructor.name), xExpr);

        const symmetry = CallExpr.all(
            new IdExpr(symmName), xExpr, xExpr, reflExpr
        ).check(localScopes);
        expect(symmetry.type(localScopes).isDefEq(eqType(natType, x, x), localScopes)).toBe(true);

        const transitivity = CallExpr.all(
            new IdExpr(transName), xExpr, xExpr, xExpr, reflExpr, reflExpr
        ).check(localScopes);
        expect(transitivity.type(localScopes).isDefEq(eqType(natType, x, x), localScopes)).toBe(true);
    });

    it("infers both type parameters of congr from the function type", () => {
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
        const result = CallExpr.all(
            new IdExpr(congrName), succFunction, xExpr, xExpr, proof
        ).check(localScopes);
        expect(result.type(localScopes).isDefEq(
            eqType(natType, successor(x), successor(x)), localScopes
        )).toBe(true);
    });

    it("still treats implicit arguments as real arguments in raw Term applications", () => {
        const x = zero;
        const proof = refl(natType, x);
        const directSymmetry = applyMany(symm, [natType, x, x, proof]);
        const directTransitivity = applyMany(trans, [natType, x, x, x, proof, proof]);
        expect(directSymmetry.type(scopes).isDefEq(eqType(natType, x, x), scopes)).toBe(true);
        expect(directTransitivity.type(scopes).isDefEq(eqType(natType, x, x), scopes)).toBe(true);
    });
});

describe("equality congruence", () => {
    it("installs congruence as an ordinary J-derived function", () => {
        expect(scopes.vc.get(congrName.id)).toBe(congr);
        expect(prelude.eqTheorems.congrTerm.type(scopes).isDefEq(prelude.eqTheorems.congrType, scopes)).toBe(true);
    });

    it("maps reflexivity through successor", () => {
        const x = new Name("congr_test_x");
        const xValue = new Variable(x, natType);
        const succArg = new Name("congr_test_succ_arg");
        const succValue = new Variable(succArg, natType);
        const succFunction = new Pi(succArg, natType, successor(succValue));
        const proof = refl(natType, xValue);
        const result = applyMany(congr, [natType, natType, succFunction, xValue, xValue, proof]);
        const localScopes = xValue.addTo(scopes);
        expect(result.type(localScopes).isDefEq(
            eqType(natType, successor(xValue), successor(xValue)), localScopes
        )).toBe(true);
        expect(result.whnf(localScopes).isDefEq(
            refl(natType, successor(xValue)), localScopes
        )).toBe(true);
    });
});

describe("right identity for addition", () => {
    it("has the expected dependent equality type", () => {
        for(const n of [zero, one, two]) {
            const proof = new Call(addZeroRight, n);
            const expected = eqType(natType, new Call(new Call(add, n), zero), n);
            expect(proof.type(scopes).isDefEq(expected, scopes)).toBe(true);
        }
    });

    it("reduces to reflexivity for closed natural numbers", () => {
        for(const n of [zero, one, two]) {
            const proof = new Call(addZeroRight, n).whnf(scopes);
            expect(proof).toBeInstanceOf(Inductive);
            expect(proof.type(scopes).isDefEq(
                eqType(natType, new Call(new Call(add, n), zero), n), scopes
            )).toBe(true);
        }
    });

    it("type-checks for a neutral natural number", () => {
        const n = new Variable(new Name("addZeroRight_neutral"), natType);
        const localScopes = n.addTo(scopes);
        const proof = new Call(addZeroRight, n);
        expect(proof.type(localScopes).isDefEq(
            eqType(natType, new Call(new Call(add, n), zero), n), localScopes
        )).toBe(true);
    });
});
