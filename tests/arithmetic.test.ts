import { describe, expect, it } from "vitest";
import { applyMany, Call, MetaContext, Name, Pi, Scopes, TypeContext, ValueContext, Variable } from "../kernel/term.js";
import { Inductive } from "../inductive/inductive.js";
import { installEq, eqType, refl } from "../prelude/eq.js";
import { installNat, addName, natType, successor, zero } from "../prelude/nat.js";
import { addZeroRightName, installNatTheorems } from "../library/nat.js";
import { congrName, installEqTheorems } from "../library/eq.js";

const emptyScopes: Scopes = {tc: new TypeContext(), vc: new ValueContext(), mc: new MetaContext()};
const natInfo = installNat(emptyScopes), eqInfo = installEq(natInfo.scopes);
const eqTheorems = installEqTheorems(eqInfo.scopes), natTheorems = installNatTheorems(eqTheorems.scopes);
const scopes = natTheorems.scopes;

const one = successor(zero);
const two = successor(one);
const three = successor(two);
const add = scopes.vc.get(addName.id)!;
const congr = scopes.vc.get(congrName.id)!;
const addZeroRight = scopes.vc.get(addZeroRightName.id)!;

describe("natural-number addition", () => {
    it("installs addition as a curried Nat -> Nat -> Nat function", () => {
        expect(natInfo.addTerm.type(natInfo.scopes).isDefEq(natInfo.addType, natInfo.scopes)).toBe(true);
        expect(applyMany(add, [zero, two]).type(scopes).isDefEq(natType, scopes)).toBe(true);
    });

    it("computes addition by recursion on the first argument", () => {
        expect(applyMany(add, [zero, two]).normalize(scopes).isDefEq(two, scopes)).toBe(true);
        expect(applyMany(add, [one, two]).normalize(scopes).isDefEq(three, scopes)).toBe(true);
        expect(applyMany(add, [two, one]).normalize(scopes).isDefEq(three, scopes)).toBe(true);
    });
});

describe("equality congruence", () => {
    it("installs congruence as an ordinary J-derived function", () => {
        expect(scopes.vc.get(congrName.id)).toBe(congr);
        expect(eqTheorems.congrTerm.type(scopes).isDefEq(eqTheorems.congrType, scopes)).toBe(true);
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
