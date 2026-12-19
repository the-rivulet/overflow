import { ConstructorDefinition, Inductive, InductiveDefinition, InductiveTypeValue, scopedValue } from "../inductive/inductive.js";
import { InductiveRec } from "../inductive/recursor.js";
import { applyMany, Call, MetaContext, Name, Pi, PiType, Scopes, Term, TypeClosure, TypeContext, Universe, ValueContext, Variable } from "../kernel/term.js";

const eqTypeParameter = new Name("A");
const eqLeftParameter = new Name("x");
const eqRightIndex = new Name("y");
/** refl : (A : Type 0) -> (x : A) -> Eq A x x  */
export const reflConstructor: ConstructorDefinition = {
    name: new Name("refl"),
    fields: [],
    resultIndices: scopes => [scopedValue(scopes, eqLeftParameter)]
};
export const eqDefinition = new InductiveDefinition(
    new Name("Eq"), 0,
    [
        {binder: eqTypeParameter, type: _ => new Universe(0)},
        {binder: eqLeftParameter, type: scopes => scopedValue(scopes, eqTypeParameter)}
    ],
    [{binder: eqRightIndex, type: scopes => scopedValue(scopes, eqTypeParameter)}],
    [reflConstructor]
);

/** this and the below assume that all arguments are appropriately typed */
export function eqType(type: Term, left: Term, right: Term) {
    return new InductiveTypeValue(eqDefinition, [type, left], [right]);
}
export function refl(type: Term, value: Term): Inductive {
    return new Inductive(eqDefinition, reflConstructor, [type, value], [], [value]);
}

export const installEq = (scopes: Scopes) => eqDefinition.install(scopes);