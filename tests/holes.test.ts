import { describe, expect, it } from "vitest";
import { emptyScopes, Metavariable, PiType, Universe } from "../kernel/term.js";
import { Elaborator } from "../parser/elaborator.js";
import { DefinitionS, HoleS, Parser } from "../parser/parser.js";
import { installPrelude } from "../prelude/install.js";
import { natType } from "../prelude/nat.js";

describe("holes", () => {
    it("parses a hole expression and preserves its source span", () => {
        const syntax = new Parser("def todo : Nat := ?").parseFile();
        const definition = syntax.decls[0]!;
        expect(definition).toBeInstanceOf(DefinitionS);
        if(!(definition instanceof DefinitionS)) throw new Error("Expected a definition");
        expect(definition.value).toBeInstanceOf(HoleS);
        expect(definition.value.span.start.column).toBe(19);
        expect(definition.value.span.end.column).toBe(20);
    });

    it("uses the expected type and lets later declarations elaborate", () => {
        const source = `
            def identity : Nat -> Nat := fn n => n
            def unfinished : Nat := identity ?
            def unfinishedFunction : (n : Nat) -> Nat := fn n => ?
            def after : Nat := Nat.succ Nat.zero
        `;
        const prelude = installPrelude(emptyScopes());
        const elaborator = new Elaborator(prelude.scopes, {
            globals: prelude.globals,
            operators: prelude.operators
        });
        const result = elaborator.elaborateModule(new Parser(source).parseFile());

        const holes = result.holes;
        expect(holes).toHaveLength(2);
        expect(holes.every(hole => hole.metavariable.expectedType.isDefEq(natType, result.scopes))).toBe(true);
        expect(holes.every(hole => hole.metavariable instanceof Metavariable)).toBe(true);
        expect(holes[0]!.span.start.progress).toBeLessThan(holes[1]!.span.start.progress);
        // Holes are tracked separately, not as specially tagged annotations.
        expect(holes.every(hole => result.annotations.every(annotation =>
            annotation.span.start.progress != hole.span.start.progress ||
            annotation.span.end.progress != hole.span.end.progress
        ))).toBe(true);
        expect(result.definitions.has("after")).toBe(true);

        const unfinished = result.definitions.get("unfinished")!;
        expect(unfinished.value.type(result.scopes).isDefEq(natType, result.scopes)).toBe(true);
    });

    it("gives recursor branch holes their dependent expected types", () => {
        const source = `
            def motive := fn (n : Nat) => Nat
            def partial : (n : Nat) -> Nat := fn n => rec n : motive {
                Nat.zero => ?;
                Nat.succ => fn p ih => ?
            }
        `;
        const prelude = installPrelude(emptyScopes());
        const elaborator = new Elaborator(prelude.scopes, {
            globals: prelude.globals,
            operators: prelude.operators
        });
        const result = elaborator.elaborateModule(new Parser(source).parseFile());
        const holes = result.holes;
        expect(holes).toHaveLength(2);
        expect(holes.every(hole => hole.metavariable.expectedType.isDefEq(natType, result.scopes))).toBe(true);
    });

    it("lets later constraints determine an initially unknown hole type", () => {
        const prelude = installPrelude(emptyScopes());
        const elaborator = new Elaborator(prelude.scopes, {
            globals: prelude.globals,
            operators: prelude.operators
        });
        const result = elaborator.elaborateModule(
            new Parser("def todo := ?; def use : Nat := todo").parseFile()
        );
        const hole = result.holes[0]!;
        expect(hole.metavariable.expectedType.isDefEq(natType, result.scopes)).toBe(true);
        expect(result.scopes.mc.formatTerm(hole.metavariable.expectedType)).toBe("Nat");
    });


    it("allows holes in type annotations to be refined by later constraints", () => {
        const source = `
            def identityOnUnknown := fn (x : ?) => x
            def identityUse : Nat := identityOnUnknown Nat.zero
            def declaredUnknownType : ? := Nat.zero
            def declaredTypeUse : Nat := declaredUnknownType
            def letUnknownType : Nat := let x : ? := Nat.zero; x
        `;
        const prelude = installPrelude(emptyScopes());
        const elaborator = new Elaborator(prelude.scopes, {
            globals: prelude.globals,
            operators: prelude.operators
        });
        const result = elaborator.elaborateModule(new Parser(source).parseFile());

        expect(result.definitions.has("identityUse")).toBe(true);
        expect(result.definitions.has("declaredTypeUse")).toBe(true);
        expect(result.definitions.has("letUnknownType")).toBe(true);
        expect(result.holes).toHaveLength(3);
        expect(result.holes.every(hole => hole.metavariable.expectedType instanceof Universe)).toBe(true);
        expect(result.scopes.mc.formatTerm(result.definitions.get("identityOnUnknown")!.type))
            .toContain("Nat");
        expect(result.definitions.get("declaredUnknownType")!.type.isDefEq(natType, result.scopes)).toBe(true);
    });

    it("solves the dependent result metavariable of an unknown function hole", () => {
        const source = `
            def applyUnknown : Nat -> Nat := fn x => ? x
            def useUnknown : Nat := applyUnknown Nat.zero
        `;
        const prelude = installPrelude(emptyScopes());
        const elaborator = new Elaborator(prelude.scopes, {
            globals: prelude.globals,
            operators: prelude.operators
        });
        const result = elaborator.elaborateModule(new Parser(source).parseFile());

        expect(result.definitions.has("useUnknown")).toBe(true);
        expect(result.holes).toHaveLength(1);
        const placeholderType = result.holes[0]!.metavariable.expectedType;
        expect(placeholderType.whnf(result.scopes)).toBeInstanceOf(PiType);
        expect(result.scopes.mc.formatTerm(result.definitions.get("applyUnknown")!.type))
            .toContain("Nat");
    });


    it("allows an inferred hole to be used as a function", () => {
        const source = `
            def unknownFunction := ?
            def useUnknownFunction : Nat := unknownFunction Nat.zero
            def directApplication : Nat := ? Nat.zero
            def unknownFunctionType : ? := fn (x : Nat) => Nat.zero
            def useUnknownFunctionType : Nat := unknownFunctionType Nat.zero
        `;
        const prelude = installPrelude(emptyScopes());
        const elaborator = new Elaborator(prelude.scopes, {
            globals: prelude.globals,
            operators: prelude.operators
        });
        const result = elaborator.elaborateModule(new Parser(source).parseFile());

        expect(result.definitions.has("useUnknownFunction")).toBe(true);
        expect(result.definitions.has("directApplication")).toBe(true);
        expect(result.definitions.has("useUnknownFunctionType")).toBe(true);
        expect(result.holes).toHaveLength(3);
    });

    it("captures the local context of each goal", () => {
        const prelude = installPrelude(emptyScopes());
        const elaborator = new Elaborator(prelude.scopes, {
            globals: prelude.globals,
            operators: prelude.operators
        });
        const result = elaborator.elaborateModule(new Parser(
            "def partial : (n : Nat) -> Nat := fn n => ?"
        ).parseFile());
        expect(result.holes).toHaveLength(1);
        expect(result.holes[0]!.context.map(entry => entry.name)).toContain("n");
        expect(result.holes[0]!.context.find(entry => entry.name === "n")!.type.isDefEq(natType, result.scopes)).toBe(true);
    });

    it("can infer a placeholder type when no expected type is available", () => {
        const prelude = installPrelude(emptyScopes());
        const elaborator = new Elaborator(prelude.scopes, {
            globals: prelude.globals,
            operators: prelude.operators
        });
        const result = elaborator.elaborateModule(new Parser("def todo := ?; def after : Nat := Nat.zero").parseFile());
        const todo = result.definitions.get("todo")!;
        expect(todo.value).toBeInstanceOf(Metavariable);
        expect(result.holes[0]!.metavariable).toBe(todo.value);
        expect(result.definitions.has("after")).toBe(true);
        expect(result.scopes.mc.formatTerm(todo.type)).toMatch(/^\?m\d+$/);
    });
});
