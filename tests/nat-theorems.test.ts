import { describe, expect, it } from "vitest";
import { Inductive } from "../inductive/inductive.js";
import { Call, emptyScopes, Name, Term, Variable } from "../kernel/term.js";
import { installEqTheorems } from "../library/eq.js";
import { addAssocName, addCommName, addSuccRightName, addZeroRightName, installNatTheorems} from "../library/nat.js";
import { eqType, installEq } from "../prelude/eq.js";
import { addName, installNat, natType, successor, zero } from "../prelude/nat.js";

function apply(fn: Term, ...args: Term[]): Term {
    return args.reduce((current, argument) => new Call(current, argument), fn);
}

function installNatArithmeticTheorems() {
    const nat = installNat(emptyScopes());
    const eq = installEq(nat.scopes);
    const eqTheorems = installEqTheorems(eq.scopes);
    const natTheorems = installNatTheorems(eqTheorems.scopes, eqTheorems.names);
    return {
        scopes: natTheorems.scopes,
        add: nat.scopes.vc.get(addName.id)!,
        addZeroRight: natTheorems.scopes.vc.get(addZeroRightName.id)!,
        addSuccRight: natTheorems.scopes.vc.get(addSuccRightName.id)!,
        addComm: natTheorems.scopes.vc.get(addCommName.id)!,
        addAssoc: natTheorems.scopes.vc.get(addAssocName.id)!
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

describe("right successor for addition", () => {
    it("has the expected type and computes for closed natural numbers", () => {
        const {scopes, add, addSuccRight} = installNatArithmeticTheorems();
        const values = [zero, successor(zero), successor(successor(zero))];
        for(const n of values) for(const m of values) {
            const expected = eqType(
                natType,
                new Call(new Call(add, n), successor(m)),
                successor(new Call(new Call(add, n), m))
            );
            const proof = apply(addSuccRight, n, m);
            expect(proof.type(scopes).isDefEq(expected, scopes)).toBe(true);
            expect(proof.whnf(scopes)).toBeInstanceOf(Inductive);
        }
    });

    it("type-checks for neutral arguments", () => {
        const {scopes, add, addSuccRight} = installNatArithmeticTheorems();
        const n = new Variable(new Name("addSuccRight_n"), natType);
        const m = new Variable(new Name("addSuccRight_m"), natType);
        const localScopes = m.addTo(n.addTo(scopes));
        const expected = eqType(
            natType,
            new Call(new Call(add, n), successor(m)),
            successor(new Call(new Call(add, n), m))
        );
        expect(apply(addSuccRight, n, m).type(localScopes).isDefEq(expected, localScopes)).toBe(true);
    });
});

describe("commutativity of addition", () => {
    it("has the expected type and computes for closed natural numbers", () => {
        const {scopes, add, addComm} = installNatArithmeticTheorems();
        const values = [zero, successor(zero), successor(successor(zero))];
        for(const n of values) for(const m of values) {
            const expected = eqType(
                natType,
                new Call(new Call(add, n), m),
                new Call(new Call(add, m), n)
            );
            const proof = apply(addComm, n, m);
            expect(proof.type(scopes).isDefEq(expected, scopes)).toBe(true);
            expect(proof.whnf(scopes)).toBeInstanceOf(Inductive);
        }
    });

    it("type-checks for neutral arguments", () => {
        const {scopes, add, addComm} = installNatArithmeticTheorems();
        const n = new Variable(new Name("addComm_n"), natType);
        const m = new Variable(new Name("addComm_m"), natType);
        const localScopes = m.addTo(n.addTo(scopes));
        const expected = eqType(
            natType,
            new Call(new Call(add, n), m),
            new Call(new Call(add, m), n)
        );
        expect(apply(addComm, n, m).type(localScopes).isDefEq(expected, localScopes)).toBe(true);
    });
});

describe("associativity of addition", () => {
    it("has the expected type and computes for closed natural numbers", () => {
        const {scopes, add, addAssoc} = installNatArithmeticTheorems();
        const values = [zero, successor(zero), successor(successor(zero))];
        for(const n of values) for(const m of values) for(const k of values) {
            const expected = eqType(
                natType,
                new Call(new Call(add, new Call(new Call(add, n), m)), k),
                new Call(new Call(add, n), new Call(new Call(add, m), k))
            );
            const proof = apply(addAssoc, n, m, k);
            expect(proof.type(scopes).isDefEq(expected, scopes)).toBe(true);
            expect(proof.whnf(scopes)).toBeInstanceOf(Inductive);
        }
    });

    it("type-checks for neutral arguments", () => {
        const {scopes, add, addAssoc} = installNatArithmeticTheorems();
        const n = new Variable(new Name("addAssoc_n"), natType);
        const m = new Variable(new Name("addAssoc_m"), natType);
        const k = new Variable(new Name("addAssoc_k"), natType);
        const localScopes = k.addTo(m.addTo(n.addTo(scopes)));
        const expected = eqType(
            natType,
            new Call(new Call(add, new Call(new Call(add, n), m)), k),
            new Call(new Call(add, n), new Call(new Call(add, m), k))
        );
        expect(apply(addAssoc, n, m, k).type(localScopes).isDefEq(expected, localScopes)).toBe(true);
    });
});