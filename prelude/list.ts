import { ConstructorDefinition, Inductive, InductiveDefinition, InductiveTypeValue, scopedValue } from "../inductive/inductive.js";
import { Name, Scopes, Term, Universe } from "../kernel/term.js";

const listElementParameter = new Name("A");
/** empty list */
export const listNilCons: ConstructorDefinition = {name: new Name("nil"), fields: []};
/** non-empty list */
export const listConsCons: ConstructorDefinition = {
    name: new Name("cons"),
    fields: [
        {binder: new Name("head"), type: scopes => scopedValue(scopes, listElementParameter)},
        {binder: new Name("tail"), type: scopes => new InductiveTypeValue(
            listDefinition, [scopedValue(scopes, listElementParameter)], []
        )}
    ]
};

export const listDefinition = new InductiveDefinition(
    new Name("List"), 0,
    [{binder: listElementParameter, type: _ => new Universe(0)}],
    [],
    [listNilCons, listConsCons]
);
export const installList = (scopes: Scopes) => listDefinition.install(scopes);

/** this and the below functions assume that the inputs are already well-typed */
export function listType(elementType: Term): InductiveTypeValue {
    return new InductiveTypeValue(listDefinition, [elementType], []);
}
export function listNil(elementType: Term): Inductive {
    return new Inductive(listDefinition, listNilCons, [elementType], [], []);
}
export function listCons(elementType: Term, head: Term, tail: Term): Inductive {
    return new Inductive(listDefinition, listConsCons, [elementType], [head, tail], []);
}

