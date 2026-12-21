import { describe, expect, it } from "vitest";
import { Call, emptyScopes, PiType } from "../kernel/term.js";
import { Inductive, InductiveClass } from "../inductive/inductive.js";
import { Elaborator } from "../parser/elaborator.js";
import { MatchS, Parser } from "../parser/parser.js";
import { installPrelude } from "../prelude/install.js";
import { successor, zero } from "../prelude/nat.js";
import { boolDefinition, falseCons, trueCons } from "../prelude/bool.js";

function elaborate(source: string) {
    const prelude = installPrelude(emptyScopes());
    const elaborator = new Elaborator(prelude.scopes, {
        globals: prelude.globals,
        operators: prelude.operators
    });
    return elaborator.elaborateModule(new Parser(source).parseFile());
}

describe("pattern matching", () => {
    it("parses constructor patterns with field binders", () => {
        const parsed = new Parser(`
            match value {
                Nat.zero => Nat.zero;
                Nat.succ predecessor => predecessor
            }
        `).parseExpr();
        expect(parsed).toBeInstanceOf(MatchS);
        if(!(parsed instanceof MatchS)) return;
        expect(parsed.cases).toHaveLength(2);
        expect(parsed.cases[1]!.pattern.constructorName).toBe("Nat.succ");
        expect(parsed.cases[1]!.pattern.binders.map(binder => binder.name)).toEqual(["predecessor"]);
    });

    it("elaborates Nat matching and evaluates the selected branch", () => {
        const result = elaborate(`
            def pred : (n : Nat) -> Nat := fn n => match n {
                Nat.zero => Nat.zero;
                Nat.succ predecessor => predecessor
            }
        `);
        const pred = result.definitions.get("pred")!;
        const reduced = new Call(pred.value, successor(zero)).whnf(result.scopes);
        expect(reduced.isDefEq(zero, result.scopes)).toBe(true);
        expect(pred.type.toString()).toBe("(n : Nat) → Nat");
        expect(result.annotations.find(annotation => annotation.name === "predecessor")?.type.toString()).toBe("Nat");
        expect(result.holes).toHaveLength(0);
    });

    it("infers an unannotated scrutinee type from its constructor patterns", () => {
        const result = elaborate(`
            def pred := fn x => match x {
                Nat.zero => Nat.zero;
                Nat.succ predecessor => predecessor
            }
        `);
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

    it("infers parameterized and indexed scrutinee families from patterns", () => {
        const listResult = elaborate(`
            def headOrZero := fn values => match values {
                List.nil => Nat.zero;
                List.cons head tail => head
            }
        `);
        const listFunctionType = listResult.definitions.get("headOrZero")!.type.whnf(listResult.scopes);
        expect(listFunctionType).toBeInstanceOf(PiType);
        if(listFunctionType instanceof PiType) {
            const listType = listFunctionType.inType.whnf(listResult.scopes);
            expect(listType).toBeInstanceOf(InductiveClass);
            if(listType instanceof InductiveClass) {
                expect(listType.definition.name.name).toBe("List");
                expect(listType.parameters[0]!.whnf(listResult.scopes).toString()).toBe("Nat");
            }
        }

        // A parameter that is not constrained by the branch results remains
        // unknown, but must not be mistaken for a possible recursive field.
        const listBoolResult = elaborate(`
            def allTrue := fn values => match values {
                List.nil => Bool.true;
                List.cons head tail => Bool.false
            }
        `);
        const listBoolType = listBoolResult.definitions.get("allTrue")!.type.whnf(listBoolResult.scopes);
        expect(listBoolType).toBeInstanceOf(PiType);
        if(listBoolType instanceof PiType) {
            const domain = listBoolType.inType.whnf(listBoolResult.scopes);
            expect(domain).toBeInstanceOf(InductiveClass);
            if(domain instanceof InductiveClass) expect(domain.definition.name.name).toBe("List");
        }

        const vecResult = elaborate(`
            def headOrZero := fn values => match values {
                Vec.nil => Nat.zero;
                Vec.cons length head tail => head
            }
        `);
        const vecFunctionType = vecResult.definitions.get("headOrZero")!.type.whnf(vecResult.scopes);
        expect(vecFunctionType).toBeInstanceOf(PiType);
        if(vecFunctionType instanceof PiType) {
            const vecType = vecFunctionType.inType.whnf(vecResult.scopes);
            expect(vecType).toBeInstanceOf(InductiveClass);
            if(vecType instanceof InductiveClass) expect(vecType.definition.name.name).toBe("Vec");
        }
    });

    it("infers the result type from the first branch when no expected type is available", () => {
        const result = elaborate(`
            def pred := fn (n : Nat) => match n {
                Nat.zero => Nat.zero;
                Nat.succ predecessor => predecessor
            }
        `);
        expect(result.definitions.has("pred")).toBe(true);
        expect(result.holes).toHaveLength(0);
    });

    it("supports indexed inductive families with a constant result motive", () => {
        const result = elaborate(`
            def firstOrZero : (n : Nat) -> Vec Nat n -> Nat := fn n values => match values {
                Vec.nil => Nat.zero;
                Vec.cons length head tail => head
            }
        `);
        expect(result.definitions.has("firstOrZero")).toBe(true);
    });

    it("supports parameterized constructors and ignores induction hypotheses", () => {
        const result = elaborate(`
            def headOrZero : List Nat -> Nat := fn values => match values {
                List.nil => Nat.zero;
                List.cons head tail => head
            }
        `);
        expect(result.definitions.has("headOrZero")).toBe(true);
        expect(result.holes).toHaveLength(0);
    });

    it("supports expected result types when checking a match", () => {
        const result = elaborate(`
            def flip : (value : Bool) -> Bool := fn value => match value {
                Bool.true => Bool.false;
                Bool.false => Bool.true
            }
        `);
        const flip = result.definitions.get("flip")!;
        const trueValue = new Inductive(boolDefinition, trueCons, [], [], []);
        const falseValue = new Inductive(boolDefinition, falseCons, [], [], []);
        const reduced = new Call(flip.value, trueValue).whnf(result.scopes);
        expect(reduced.isDefEq(falseValue, result.scopes)).toBe(true);
        expect(flip.type.toString()).toBe("(value : Bool) → Bool");
    });

    it("records branch holes against the expected result type", () => {
        const result = elaborate(`
            def partial : (n : Nat) -> Nat := fn n => match n {
                Nat.zero => ?;
                Nat.succ predecessor => predecessor
            }
        `);
        expect(result.holes).toHaveLength(1);
    });

    it("rejects missing, duplicate, foreign, and incorrectly applied constructor patterns", () => {
        expect(() => elaborate(`
            def missing : Nat -> Nat := fn n => match n {
                Nat.zero => Nat.zero
            }
        `)).toThrow(/Missing match case "Nat.succ"/);

        expect(() => elaborate(`
            def duplicate : Nat -> Nat := fn n => match n {
                Nat.zero => Nat.zero;
                Nat.zero => Nat.zero;
                Nat.succ p => p
            }
        `)).toThrow(/Duplicate match case/);

        expect(() => elaborate(`
            def foreign : Nat -> Nat := fn n => match n {
                Bool.true => Nat.zero;
                Nat.zero => Nat.zero;
                Nat.succ p => p
            }
        `)).toThrow(/does not belong to Nat/);

        expect(() => elaborate(`
            def wrongArity : Nat -> Nat := fn n => match n {
                Nat.zero p => Nat.zero;
                Nat.succ p => p
            }
        `)).toThrow(/expects 0 field bindings, got 1/);
    });
});
