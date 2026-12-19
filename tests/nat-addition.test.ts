import { describe, expect, it } from "vitest";
import { applyMany, emptyScopes } from "../kernel/term.js";
import { installNat, addName, natType, successor, zero } from "../prelude/nat.js";

function installAddition() {
    const nat = installNat(emptyScopes());
    const add = nat.scopes.vc.get(addName.id)!;
    const one = successor(zero);
    const two = successor(one);
    const three = successor(two);
    return {nat, add, one, two, three};
}

describe("natural-number addition", () => {
    it("installs addition as a curried Nat -> Nat -> Nat function", () => {
        const {nat, add, two} = installAddition();
        expect(nat.addTerm.type(nat.scopes).isDefEq(nat.addType, nat.scopes)).toBe(true);
        expect(applyMany(add, [zero, two]).type(nat.scopes).isDefEq(natType, nat.scopes)).toBe(true);
    });

    it("computes addition by recursion on the first argument", () => {
        const {nat, add, one, two, three} = installAddition();
        expect(applyMany(add, [zero, two]).normalize(nat.scopes).isDefEq(two, nat.scopes)).toBe(true);
        expect(applyMany(add, [one, two]).normalize(nat.scopes).isDefEq(three, nat.scopes)).toBe(true);
        expect(applyMany(add, [two, one]).normalize(nat.scopes).isDefEq(three, nat.scopes)).toBe(true);
    });
});
