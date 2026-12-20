import { describe, expect, it } from "vitest";
import { Call, emptyScopes } from "../kernel/term.js";
import { Inductive } from "../inductive/inductive.js";
import { Elaborator } from "../parser/elaborator.js";
import { Parser } from "../parser/parser.js";
import { installPrelude } from "../prelude/install.js";
import { eqType } from "../prelude/eq.js";
import { natType, successor, zero } from "../prelude/nat.js";

const source = `
def plusZero := fn (v : Nat) => Nat.add v Nat.zero
def motive := fn (x : Nat) => Eq Nat (plusZero x) x
def caseZ := Eq.refl Nat.zero
def succFunction := fn (s : Nat) => Nat.succ s
def caseS := fn (p : Nat) (ih : Eq Nat (plusZero p) p) => Eq.congr succFunction (plusZero p) p ih

def succZeroRight := fn (n : Nat) => rec n : motive {
    Nat.zero => caseZ;
    Nat.succ => caseS
}
`;

describe("source-level recursors", () => {
    it("elaborates the Nat.succZeroRight proof using rec syntax", () => {
        const prelude = installPrelude(emptyScopes());
        const elaborator = new Elaborator(prelude.scopes, {
            globals: prelude.globals,
            operators: prelude.operators
        });
        const module = new Parser(source).parseFile();
        const result = elaborator.elaborateModule(module);
        const theorem = result.definitions.get("succZeroRight");

        expect(theorem).toBeDefined();
        expect(theorem!.value.type(result.scopes).toString()).toBe(
            "(n : Nat) → Eq Nat (plusZero n) n"
        );
        const one = successor(zero);
        const plusZero = result.definitions.get("plusZero")!.value;
        const proof = new Call(theorem!.value, one);
        const expectedType = eqType(natType, new Call(plusZero, one), one);

        expect(proof.type(result.scopes).isDefEq(expectedType, result.scopes)).toBe(true);
        const reducedProof = proof.whnf(result.scopes);
        expect(reducedProof).toBeInstanceOf(Inductive);
        expect(reducedProof.type(result.scopes).isDefEq(expectedType, result.scopes)).toBe(true);
    });

    it("rejects duplicate constructor branches", () => {
        const prelude = installPrelude(emptyScopes());
        const elaborator = new Elaborator(prelude.scopes, {
            globals: prelude.globals,
            operators: prelude.operators
        });
        const duplicate = `
            def bad := fn (n : Nat) => rec n : (fn (_ : Nat) => Nat) {
                Nat.zero => Nat.zero;
                Nat.zero => Nat.zero;
                Nat.succ => fn p ih => Nat.zero
            }
        `;
        expect(() => elaborator.elaborateModule(new Parser(duplicate).parseFile())).toThrow(/Duplicate recursor case/);
    });
});
