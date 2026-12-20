import { describe, expect, it } from "vitest";
import { emptyScopes } from "../kernel/term.js";
import { Elaborator } from "../parser/elaborator.js";
import { Parser } from "../parser/parser.js";

describe("source annotations", () => {
    const source = `def id : (A : Type) -> A -> A := fn (A : Type) (x : A) => x`;
    const module = new Elaborator(emptyScopes()).elaborateModule(
        new Parser(source).parseFile()
    );

    it("records the inferred type of a local variable occurrence", () => {
        const annotation = module.annotations.find(({span, type}) =>
            source.slice(span.start.progress, span.end.progress) == "x" &&
            type.toString() == "A"
        );
        expect(annotation).toBeDefined();
    });

    it("records annotations for nested expressions", () => {
        const annotations = module.annotations.map(({span}) =>
            source.slice(span.start.progress, span.end.progress)
        );
        expect(annotations).toContain("A -> A");
        expect(annotations).toContain("fn (A : Type) (x : A) => x");
    });

    it("keeps annotations ordered by source position", () => {
        const positions = module.annotations.map(({span}) => span.start.progress);
        expect(positions).toEqual([...positions].sort((a, b) => a - b));
    });
});
