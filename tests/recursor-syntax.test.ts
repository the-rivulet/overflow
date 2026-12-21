import { describe, expect, it } from "vitest";
import { Call, emptyScopes, PiType } from "../kernel/term.js";
import { Inductive, InductiveClass } from "../inductive/inductive.js";
import { Elaborator } from "../parser/elaborator.js";
import { Parser } from "../parser/parser.js";
import { installPrelude } from "../prelude/install.js";
import { eqType } from "../prelude/eq.js";
import { addName, natType, successor, zero } from "../prelude/nat.js";

const source = `
def plusZero := fn (v : Nat) => Nat.add v Nat.zero
def motive := fn (x : Nat) => Eq Nat (plusZero x) x
def caseZ := Eq.refl Nat.zero
def succFunction := fn (s : Nat) => Nat.succ s
def caseS := fn p ih => Eq.congr succFunction (plusZero p) p ih

def succZeroRight := fn (n : Nat) => rec n : motive {
    Nat.zero => caseZ;
    Nat.succ => caseS
}`;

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

    it("infers an unannotated recursor scrutinee type from its cases", () => {
        const prelude = installPrelude(emptyScopes());
        const elaborator = new Elaborator(prelude.scopes, {
            globals: prelude.globals,
            operators: prelude.operators
        });
        const result = elaborator.elaborateModule(new Parser(`
            def motive := fn (n : Nat) => Nat
            def pred := fn x => rec x : motive {
                Nat.zero => Nat.zero;
                Nat.succ => fn predecessor ih => predecessor
            }
        `).parseFile());
        const pred = result.definitions.get("pred")!;
        const functionType = pred.type.whnf(result.scopes);
        expect(functionType).toBeInstanceOf(PiType);
        if(functionType instanceof PiType) {
            const scrutineeType = functionType.inType.whnf(result.scopes);
            expect(scrutineeType).toBeInstanceOf(InductiveClass);
            if(scrutineeType instanceof InductiveClass) {
                expect(scrutineeType.definition.name.name).toBe("Nat");
            }
        }
        expect(result.holes).toHaveLength(0);
    });

    it("uses a dependent motive to infer parameters of an unknown scrutinee", () => {
        const prelude = installPrelude(emptyScopes());
        const elaborator = new Elaborator(prelude.scopes, {
            globals: prelude.globals,
            operators: prelude.operators
        });
        const result = elaborator.elaborateModule(new Parser(`
            def listMotive := fn (xs : List Nat) => Bool
            def allTrue := fn xs => rec xs : listMotive {
                List.nil => Bool.true;
                List.cons => fn head tail ih => Bool.false
            }
        `).parseFile());
        const allTrue = result.definitions.get("allTrue")!;
        const functionType = allTrue.type.whnf(result.scopes);
        expect(functionType).toBeInstanceOf(PiType);
        if(functionType instanceof PiType) {
            const listType = functionType.inType.whnf(result.scopes);
            expect(listType).toBeInstanceOf(InductiveClass);
            if(listType instanceof InductiveClass) {
                expect(listType.definition.name.name).toBe("List");
                expect(listType.parameters[0]!.whnf(result.scopes).toString()).toBe("Nat");
            }
        }
        const vecResult = elaborator.elaborateModule(new Parser(`
            def vecMotive := fn (n : Nat) => fn (values : Vec Nat n) => Bool
            def allTrueVec := fn xs => rec xs : vecMotive {
                Vec.nil => Bool.true;
                Vec.cons => fn length head tail ih => Bool.false
            }
        `).parseFile());
        const allTrueVec = vecResult.definitions.get("allTrueVec")!;
        const vecFunctionType = allTrueVec.type.whnf(vecResult.scopes);
        expect(vecFunctionType).toBeInstanceOf(PiType);
        if(vecFunctionType instanceof PiType) {
            const vecType = vecFunctionType.inType.whnf(vecResult.scopes);
            expect(vecType).toBeInstanceOf(InductiveClass);
            if(vecType instanceof InductiveClass) {
                expect(vecType.definition.name.name).toBe("Vec");
                expect(vecType.parameters[0]!.whnf(vecResult.scopes).toString()).toBe("Nat");
            }
        }
    });

    it("infers an unannotated dependent induction hypothesis for addition associativity", () => {
        const prelude = installPrelude(emptyScopes());
        const elaborator = new Elaborator(prelude.scopes, {
            globals: prelude.globals,
            operators: prelude.operators
        });
        const result = elaborator.elaborateModule(new Parser(`
            def addAssocAuto := fn (a : Nat) (b : Nat) (c : Nat) =>
                rec a : fn (a : Nat) => Eq Nat ((a + b) + c) (a + (b + c)) {
                    Nat.zero => Eq.refl (b + c);
                    Nat.succ => fn predecessor ih =>
                        Eq.congr Nat.succ
                            ((predecessor + b) + c)
                            (predecessor + (b + c))
                            ih
                }
        `).parseFile());

        const theorem = result.definitions.get("addAssocAuto");
        expect(theorem).toBeDefined();
        expect(result.holes).toHaveLength(0);
        const {value} = theorem!;
        const n = successor(zero);
        const m = successor(n);
        const k = successor(m);
        const proof = new Call(new Call(new Call(value, n), m), k);
        const add = prelude.scopes.vc.get(addName.id)!;
        const expected = eqType(
            natType,
            new Call(new Call(add, new Call(new Call(add, n), m)), k),
            new Call(new Call(add, n), new Call(new Call(add, m), k))
        );
        expect(proof.type(result.scopes).isDefEq(expected, result.scopes)).toBe(true);
    });

    it("infers dependent induction-hypothesis types for unannotated branch lambdas", () => {
        const prelude = installPrelude(emptyScopes());
        const elaborator = new Elaborator(prelude.scopes, {
            globals: prelude.globals,
            operators: prelude.operators
        });
        const generalizedCommutativity = `
            def addSuccRightMotive := fn n => (m : Nat) ->
                Eq Nat (n + Nat.succ m) (Nat.succ (n + m))
            def addSuccRight
                : (n : Nat) -> (m : Nat) -> Eq Nat (n + Nat.succ m) (Nat.succ (n + m))
                := fn (n : Nat) => rec n : addSuccRightMotive {
                Nat.zero => fn m => Eq.refl (Nat.succ m);
                Nat.succ => fn p ih m =>
                    Eq.congr Nat.succ (p + Nat.succ m) (Nat.succ (p + m)) (ih m)
            }
            def addCommutMotive := fn n => (m : Nat) ->
                Eq Nat (n + m) (m + n)
            def addCommut
                : (n : Nat) -> (m : Nat) -> Eq Nat (n + m) (m + n)
                := fn (n : Nat) => rec n : addCommutMotive {
                Nat.zero => fn m =>
                    Eq.symm (m + Nat.zero) m (Nat.addZeroRight m);
                Nat.succ => fn p ih m => Eq.trans
                    (Nat.succ (p + m))
                    (Nat.succ (m + p))
                    (m + Nat.succ p)
                    (Eq.congr Nat.succ (p + m) (m + p) (ih m))
                    (Eq.symm (m + Nat.succ p) (Nat.succ (m + p)) (addSuccRight m p))
            }
        `;
        const result = elaborator.elaborateModule(new Parser(generalizedCommutativity).parseFile());
        expect(result.definitions.has("addSuccRight")).toBe(true);
        expect(result.definitions.has("addCommut")).toBe(true);
        expect(result.holes).toHaveLength(0);
        for(const name of ["addSuccRight", "addCommut"]) {
            const declaration = result.definitions.get(name)!;
            expect(declaration.value.type(result.scopes).isDefEq(declaration.type, result.scopes)).toBe(true);
        }
        const declarations = [...result.definitions.values()].flatMap(definition => [
            definition.type,
            definition.value
        ]);
        expect(result.scopes.mc.findUnsolvedMetavariables(declarations)).toHaveLength(0);
    });

    it("solves the inferred holes in a partially written commutativity proof", () => {
        const prelude = installPrelude(emptyScopes());
        const elaborator = new Elaborator(prelude.scopes, {
            globals: prelude.globals,
            operators: prelude.operators
        });
        const partialCommutativity = `
            def addSuccRightMotive := fn n => (m : Nat) ->
                Eq? (n + Nat.succ m) (Nat.succ (n + m))
            def addSuccRight := fn (n : Nat) => rec n : addSuccRightMotive {
                Nat.zero => fn m => Eq.refl?;
                Nat.succ => fn p ih m => Eq.congr Nat.succ?? (ih?)
            }
            def addCommutMotive := fn n => (m : Nat) -> Eq? (n + m) (m + n)
            def addCommut := fn (n : Nat) => rec n : addCommutMotive {
                Nat.zero => fn m => Eq.symm?? (Nat.addZeroRight?);
                Nat.succ => fn p ih m => Eq.trans???
                    (Eq.congr Nat.succ?? (ih?))
                    (Eq.symm?? (addSuccRight??))
            }
        `;
        const result = elaborator.elaborateModule(new Parser(partialCommutativity).parseFile());
        expect(result.definitions.has("addSuccRight")).toBe(true);
        expect(result.definitions.has("addCommut")).toBe(true);
        expect(result.holes.length).toBeGreaterThan(0);

        const declarations = [...result.definitions.values()].flatMap(definition => [
            definition.type,
            definition.value
        ]);
        const allGoals = [...declarations, ...result.holes.map(hole => hole.metavariable)];
        expect(result.scopes.mc.findUnsolvedMetavariables(allGoals)).toHaveLength(0);
    });

    it("compares dependent function codomains without capturing variables from recursive applications", () => {
        const prelude = installPrelude(emptyScopes());
        const elaborator = new Elaborator(prelude.scopes, {
            globals: prelude.globals,
            operators: prelude.operators
        });
        const reflexiveMotive = `
            def reflexiveMotive := fn (x : Nat) => (y : Nat) ->
                Eq Nat (Nat.zero + y) (Nat.zero + y)
            def byRecursor := fn (n : Nat) => rec n : reflexiveMotive {
                Nat.zero => Eq.refl;
                Nat.succ => ?
            }
        `;
        const result = elaborator.elaborateModule(new Parser(reflexiveMotive).parseFile());
        expect(result.definitions.has("byRecursor")).toBe(true);
        expect(result.holes).toHaveLength(1);
    });

    it("accepts a non-reflexive zero case proved using Nat.addZeroRight", () => {
        const prelude = installPrelude(emptyScopes());
        const elaborator = new Elaborator(prelude.scopes, {
            globals: prelude.globals,
            operators: prelude.operators
        });
        const commutativity = `
            def motive := fn (x : Nat) => (y : Nat) -> Eq Nat (x + y) (y + x)
            def addCommut := fn (n : Nat) => rec n : motive {
                Nat.zero => fn (y : Nat) => Eq.symm (y + Nat.zero) y (Nat.addZeroRight y);
                Nat.succ => ?
            }
        `;
        const result = elaborator.elaborateModule(new Parser(commutativity).parseFile());
        expect(result.definitions.has("addCommut")).toBe(true);
        expect(result.holes).toHaveLength(1);
    });

    it("reports a real case type mismatch instead of overflowing while comparing dependent functions", () => {
        const prelude = installPrelude(emptyScopes());
        const elaborator = new Elaborator(prelude.scopes, {
            globals: prelude.globals,
            operators: prelude.operators
        });
        const invalidCase = `
            def commutativityMotive := fn (x : Nat) => (y : Nat) ->
                Eq Nat (x + y) (y + x)
            def invalidCommutativity := fn (n : Nat) => rec n : commutativityMotive {
                Nat.zero => Eq.refl;
                Nat.succ => ?
            }
        `;
        expect(() => elaborator.elaborateModule(new Parser(invalidCase).parseFile()))
            .toThrow(/Expected an expression of type/);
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
