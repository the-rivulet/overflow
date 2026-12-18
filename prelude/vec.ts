import { ConstructorDefinition, InductiveDefinition, InductiveTypeValue, scopedValue } from "../inductive/inductive.js";
import { Name, Scopes, Universe } from "../kernel/term.js";
import { natType, successor, zero } from "./nat.js";

// final boss: index parameters
const vecParameterName = new Name("A");
const vecIndexName = new Name("length");
const vecConsLengthName = new Name("n");
export const nilCons: ConstructorDefinition = {
    name: new Name("nil"),
    fields: [],
    resultIndices: _ => [zero]
};
export const headCons: ConstructorDefinition = {
    name: new Name("cons"),
    fields: [
        {binder: vecConsLengthName, type: _ => natType},
        {binder: new Name("head"), type: innerScopes => scopedValue(innerScopes, vecParameterName)},
        {binder: new Name("tail"), type: innerScopes => new InductiveTypeValue(
            vecDefinition,
            [scopedValue(innerScopes, vecParameterName)],
            [scopedValue(innerScopes, vecConsLengthName)]
        )}
    ],
    resultIndices: innerScopes => [successor(scopedValue(innerScopes, vecConsLengthName))]
};
export const vecDefinition = new InductiveDefinition(
    new Name("Vec"),
    0,
    [{binder: vecParameterName, type: _ => new Universe(0)}],
    [{binder: vecIndexName, type: _ => natType}],
    [nilCons, headCons]
);

/** this should probably ensure that `Nat` is in scope already... */
export const installVec = (scopes: Scopes) => vecDefinition.install(scopes);