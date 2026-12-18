import { ConstructorDefinition, Inductive, InductiveDefinition, InductiveTypeValue, scopedValue } from "../inductive/inductive.js";
import { Name, Scopes, Term, Universe } from "../kernel/term.js";

const pairFirstParameter = new Name("A");
const pairSecondParameter = new Name("B");
export const pairCons: ConstructorDefinition = {
    name: new Name("pair"),
    fields: [
        {binder: new Name("first"), type: scopes => scopedValue(scopes, pairFirstParameter)},
        {binder: new Name("second"), type: scopes => scopedValue(scopes, pairSecondParameter)}
    ]
};

export const pairDefinition = new InductiveDefinition(
    new Name("Pair"), 0,
    [
        {binder: pairFirstParameter, type: _ => new Universe(0)},
        {binder: pairSecondParameter, type: _ => new Universe(0)}
    ],
    [],
    [pairCons]
);
export const installPair = (scopes: Scopes) => pairDefinition.install(scopes);

export function pairType(firstType: Term, secondType: Term): InductiveTypeValue {
    return new InductiveTypeValue(pairDefinition, [firstType, secondType], []);
}
export function pair(firstType: Term, secondType: Term, first: Term, second: Term) {
    return new Inductive(pairDefinition, pairCons, [firstType, secondType], [first, second], []);
}
