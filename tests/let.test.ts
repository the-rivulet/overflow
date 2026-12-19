import { describe, expect, it } from "vitest";
import { CallExpr, IdExpr, LetExpr, PiExpr, PiTypeExpr, UniverseExpr, Expression } from "../kernel/expression.js";
import { Call, Let, emptyScopes, Metavariable, Name, PiType, Scopes, Term, Variable } from "../kernel/term.js";
import { addName, installNat, natDefinition, natType, successor, zero, zeroCons, succCons } from "../prelude/nat.js";
import { boolDefinition, installBool } from "../prelude/bool.js";

function makeScopes(): Scopes {
    const nat = installNat(emptyScopes());
    const bool = installBool(nat.scopes);
    return bool.scopes;
}
function zeroExpr() { return new IdExpr(zeroCons.name); }
function successorExpr(value: Expression) { return new CallExpr(new IdExpr(succCons.name), value); }
function addExpr(left: Expression, right: Expression) { return CallExpr.all(new IdExpr(addName), left, right); }
function checkNat(expression: Expression, scopes: Scopes): Term {
    const term = expression.check(scopes);
    expect(term.type(scopes).isDefEq(natType, scopes)).toBe(true);
    return term;
}

describe("let expressions", () => {
    it("infers the type of a basic let-binding", () => {
        const scopes = makeScopes();
        const x = new Name("x");
        const expression = new LetExpr(x, zeroExpr(), new IdExpr(x));
        const term = checkNat(expression, scopes);
        expect(term).toBeInstanceOf(Let);
        expect(term.whnf(scopes).isDefEq(zero, scopes)).toBe(true);
    });

    it("checks a let-binding with an explicit type annotation", () => {
        const scopes = makeScopes();
        const x = new Name("x");
        const expression = new LetExpr(x, new IdExpr(natDefinition.name), zeroExpr(), new IdExpr(x));
        const term = checkNat(expression, scopes);
        expect(term).toBeInstanceOf(Let);
        expect(term.whnf(scopes).isDefEq(zero, scopes)).toBe(true);
    });

    it("allows let-bound variables to be used in function applications", () => {
        const scopes = makeScopes();
        const x = new Name("x");
        const expression = new LetExpr(x, zeroExpr(), addExpr(new IdExpr(x), new IdExpr(x)));
        const term = checkNat(expression, scopes);
        expect(term.whnf(scopes).isDefEq(zero, scopes)).toBe(true);
    });

    it("supports nested let-bindings", () => {
        const scopes = makeScopes();
        const x = new Name("x"), y = new Name("y");
        const expression = new LetExpr(x, zeroExpr(), new LetExpr(
            y, successorExpr(new IdExpr(x)), addExpr(new IdExpr(x), new IdExpr(y))
        ));
        const term = checkNat(expression, scopes);
        expect(term.whnf(scopes).isDefEq(successor(zero), scopes)).toBe(true);
    });

    it("rejects a value that does not match its annotation", () => {
        const scopes = makeScopes();
        const x = new Name("x");
        const expression = new LetExpr(
            x, new IdExpr(boolDefinition.name),
            zeroExpr(),
            new IdExpr(x),
        );
        expect(() => expression.check(scopes)).toThrow();
    });

    it("supports let-bindings inside lambdas", () => {
        const scopes = makeScopes();
        const x = new Name("x"), y = new Name("y");
        const expectedY = new Name("expectedY");
        const expectedType = new PiTypeExpr(
            expectedY,
            new IdExpr(natDefinition.name),
            new IdExpr(natDefinition.name)
        ).check(scopes);
        const expression = new PiExpr(
            y,
            new IdExpr(natDefinition.name),
            new LetExpr(x, zeroExpr(), addExpr(new IdExpr(x), new IdExpr(y)))
        );
        const functionTerm = expression.verify(scopes, expectedType);
        const argument = successor(zero);
        const result = new Call(functionTerm, argument).whnf(scopes);
        expect(result.isDefEq(argument, scopes)).toBe(true);
    });

    it("supports let-bindings inside dependent function types", () => {
        const scopes = makeScopes();
        const A = new Name("A"), B = new Name("B");
        // (A : Type) -> let B : Type := A; B
        const expression = new PiTypeExpr(
            A, new UniverseExpr(0), new LetExpr(
                B, new UniverseExpr(0),
                new IdExpr(A),
                new IdExpr(B)
            )
        );
        const type = expression.check(scopes);
        expect(type).toBeInstanceOf(PiType);
        if(!(type instanceof PiType)) return;
        const resultAtNat = type.outType.apply(natType);
        expect(resultAtNat.isDefEq(natType, scopes)).toBe(true);
    });

    it("keeps a let-binding around while a local metavariable is unsolved", () => {
        const scopes = makeScopes();
        const x = new Name("x"), neutralX = new Variable(x, natType);
        const localScopes = neutralX.addTo(scopes);
        const meta = Metavariable.fresh(natType, localScopes);
        const term = new Let(x, natType, zero, meta);
        expect(term.whnf(scopes)).toBeInstanceOf(Let);
    });

    it("substitutes the let-bound value after a local metavariable is solved", () => {
        const scopes = makeScopes();
        const x = new Name("x"), neutralX = new Variable(x, natType);
        const localScopes = neutralX.addTo(scopes);
        const meta = Metavariable.fresh(natType, localScopes);
        const term = new Let(x, natType, zero, meta);
        expect(scopes.mc.assign(meta, neutralX)).toBe(true);
        expect(term.whnf(scopes).isDefEq(zero, scopes)).toBe(true);
    });
});