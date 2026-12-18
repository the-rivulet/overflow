import { ConstructorDefinition, Inductive, InductiveDefinition, InductiveTypeValue, scopedValue } from "../inductive/inductive.js";
import { Name, Scopes, Term, Universe } from "../kernel/term.js";

const optionElementParameter = new Name("A");
export const noneCons: ConstructorDefinition = {name: new Name("none"), fields: []};
export const someCons: ConstructorDefinition = {name: new Name("some"), fields: [{
        binder: new Name("value"),
        type: scopes => scopedValue(scopes, optionElementParameter)
    }]
};
export const optionDefinition = new InductiveDefinition(
    new Name("Option"), 0,
    [{binder: optionElementParameter, type: _ => new Universe(0)}],
    [],
    [noneCons, someCons]
);
export const installOption = (scopes: Scopes) => optionDefinition.install(scopes);

/** this and the below functions assume that the inputs are already well-typed */
export function optionType(elementType: Term): InductiveTypeValue {
    return new InductiveTypeValue(optionDefinition, [elementType], []);
}
export function none(elementType: Term): Inductive {
    return new Inductive(optionDefinition, noneCons, [elementType], [], []);
}
export function some(elementType: Term, value: Term): Inductive {
    return new Inductive(optionDefinition, someCons, [elementType], [value], []);
}