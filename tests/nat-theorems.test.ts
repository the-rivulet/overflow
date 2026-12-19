import { describe, expect, it } from "vitest";
import { Inductive } from "../inductive/inductive.js";
import { Call, emptyScopes, Name, Variable } from "../kernel/term.js";
import { installEqTheorems } from "../library/eq.js";
import { addZeroRightName, installNatTheorems } from "../library/nat.js";
import { eqType, installEq } from "../prelude/eq.js";
import { addName, installNat, natType, successor, zero } from "../prelude/nat.js";

function installNatArithmeticTheorems() {
    const nat = installNat(emptyScopes());
    const eq = installEq(nat.scopes);
    const eqTheorems = installEqTheorems(eq.scopes);
    const natTheorems = installNatTheorems(eqTheorems.scopes);
    return {
        scopes: natTheorems.scopes,
        add: nat.scopes.vc.get(addName.id)!,
        addZeroRight: natTheorems.scopes.vc.get(addZeroRightName.id)!
    };
}

describe("right identity for addition", () => {
    it("has the expected dependent equality type", () => {
        const {scopes, add, addZeroRight} = installNatArithmeticTheorems();
        const one = successor(zero), two = successor(one);
        for(const n of [zero, one, two]) {
            const expected = eqType(natType, new Call(new Call(add, n), zero), n);
            expect(new Call(addZeroRight, n).type(scopes).isDefEq(expected, scopes)).toBe(true);
        }
    });

    it("reduces to reflexivity for closed natural numbers", () => {
        const {scopes, add, addZeroRight} = installNatArithmeticTheorems();
        const one = successor(zero), two = successor(one);
        for(const n of [zero, one, two]) {
            const proof = new Call(addZeroRight, n).whnf(scopes);
            expect(proof).toBeInstanceOf(Inductive);
            expect(proof.type(scopes).isDefEq(
                eqType(natType, new Call(new Call(add, n), zero), n), scopes
            )).toBe(true);
        }
    });

    it("type-checks for a neutral natural number", () => {
        const {scopes, add, addZeroRight} = installNatArithmeticTheorems();
        const n = new Variable(new Name("addZeroRight_neutral"), natType);
        const localScopes = n.addTo(scopes);
        const proof = new Call(addZeroRight, n);
        expect(proof.type(localScopes).isDefEq(
            eqType(natType, new Call(new Call(add, n), zero), n), localScopes
        )).toBe(true);
    });
});
