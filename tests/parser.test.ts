import { describe, expect, it } from "vitest";
import { Parser, CallS, PiTypeS, PiS, InductiveS, ModuleS } from "../parser/parser.js";

describe("Parser", () => {
    it("parses left-associative application", () => {
        const result = new Parser("f x y").parseExpr();
        expect(result).toBeInstanceOf(CallS);
        if(!(result instanceof CallS)) return;
        expect(result.func).toBeInstanceOf(CallS);
    });

    it("parses right-associative function arrows", () => {
        const result = new Parser("A -> B -> C").parseExpr();
        expect(result).toBeInstanceOf(PiTypeS);
        if(!(result instanceof PiTypeS)) return;
        expect(result.codomain).toBeInstanceOf(PiTypeS);
    });

    it("parses dependent function types", () => {
        const result = new Parser("(n : Nat) -> Vec Nat n").parseExpr();
        expect(result).toBeInstanceOf(PiTypeS);
        if(!(result instanceof PiTypeS)) return;
        expect(result.binder?.name).toBe("n");
    });

    it("preserves implicit binders", () => {
        const result = new Parser("{A : Type} -> A -> A").parseExpr();
        expect(result).toBeInstanceOf(PiTypeS);
        if(!(result instanceof PiTypeS)) return;
        expect(result.implicit).toBe(true);
    });

    it("parses multiple lambda binders", () => {
        const result = new Parser("fn x y => x").parseExpr();
        expect(result).toBeInstanceOf(PiS);
        if(!(result instanceof PiS)) return;
        expect(result.body).toBeInstanceOf(PiS);
    });

    it("parses multiple definitions", () => {
        const result = new Parser(`
            def first := Type
            def second := first
        `).parseFile();
        expect(result.decls).toHaveLength(2);
    });

    it("rejects incomplete lambdas", () => {
        expect(() => new Parser("fn x =>").parseExpr()).toThrow(Error);
    });

    it("parses a non-parameterized inductive type", () => {
        const module = new Parser(`
            inductive Nat : Type :=
                | zero : Nat
                | succ (predecessor : Nat) : Nat
        `).parseFile();
        expect(module).toBeInstanceOf(ModuleS);
        expect(module.decls).toHaveLength(1);
        const nat = module.decls[0] as InductiveS;
        expect(nat.name).toBe("Nat");
        expect(nat.parameters).toHaveLength(0);
        expect(nat.constructors).toHaveLength(2);
        expect(nat.constructors[0]!.name).toBe("zero");
        expect(nat.constructors[0]!.fields).toHaveLength(0);
        expect(nat.constructors[1]!.name).toBe("succ");
        expect(nat.constructors[1]!.fields[0]!.name).toBe("predecessor");
    });

    it("parses parameterized inductive types", () => {
        const module = new Parser(`
            inductive List (A : Type) : Type :=
                | nil : List A
                | cons (head : A) (tail : List A) : List A
        `).parseFile();
        const list = module.decls[0] as InductiveS;
        expect(list.parameters).toHaveLength(1);
        expect(list.parameters[0]!.name).toBe("A");
        expect(list.constructors).toHaveLength(2);
        const cons = list.constructors[1]!;
        expect(cons.fields.map(field => field.name)).toEqual(["head", "tail"]);
    });

    it("parses indexed inductive types", () => {
        const module = new Parser(`
            inductive Vec (A : Type) : (n : Nat) -> Type :=
                | nil : Vec A zero
                | cons (n : Nat) (head : A) (tail : Vec A n) : Vec A (Nat.succ n)
        `).parseFile();
        const vec = module.decls[0] as InductiveS;
        expect(vec.parameters).toHaveLength(1);
        expect(vec.familyType).toBeInstanceOf(PiTypeS);
        const familyType = vec.familyType as PiTypeS;
        expect(familyType.binder?.name).toBe("n");
        expect(vec.constructors).toHaveLength(2);
        expect(vec.constructors[1]!.fields).toHaveLength(3);
    });

    it("supports implicit parameters and fields", () => {
        const module = new Parser(`
            inductive Box {A : Type} : Type :=
                | box {value : A} : Box A
        `).parseFile();
        const box = module.decls[0] as InductiveS;
        expect(box.parameters[0]!.implicit).toBe(true);
        expect(box.constructors[0]!.fields[0]!.implicit).toBe(true);
    });

    it("supports constructors without explicit result types", () => {
        const module = new Parser(`
            inductive Nat : Type :=
                | zero
                | succ (predecessor : Nat)
        `).parseFile();
        const nat = module.decls[0] as InductiveS;
        expect(nat.constructors.every(constructor => constructor.result == undefined)).toBe(true);
    });

    it("rejects inductive declarations without constructors", () => {
        expect(() => new Parser(`
            inductive Empty : Type :=
        `).parseFile()).toThrow();
    });

    it("allows ordinary and inductive declarations in the same module", () => {
        const module = new Parser(`
            def one : Nat := succ zero
            inductive Nat : Type :=
                | zero
                | succ (predecessor : Nat)
        `).parseFile();
        expect(module.decls).toHaveLength(2);
        expect(module.decls[0]!.constructor.name).toBe("DefinitionS");
        expect(module.decls[1]!.constructor.name).toBe("InductiveS");
    });
});