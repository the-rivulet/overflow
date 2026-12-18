import { ConstructorDefinition, Inductive, InductiveDefinition, InductiveTypeValue } from "../inductive/inductive.js";
import { Name, Scopes, Term } from "../kernel/term.js";

export const zeroCons: ConstructorDefinition = {name: new Name("zero"), fields: []};
export const succCons: ConstructorDefinition = {name: new Name("succ"), fields: [{
    binder: new Name("predecessor"),
    type: _ => new InductiveTypeValue(natDefinition, [], [])
}]};
export const natDefinition = new InductiveDefinition(
    new Name("Nat"), 0,
    [], // `Nat` doesn't take any type parameters
    [], // nor does it have any index data
    [zeroCons, succCons]
);
export const natType = new InductiveTypeValue(natDefinition, [], []);
export const installNat = (scopes: Scopes) => natDefinition.install(scopes);

// construct 0 directly
export const zero = new Inductive(
    natDefinition,
    zeroCons,
    [], // no type parameters
    [], // no fields
    [] // no resulting index data
);
// helper to construct a successor directly. doing `new ConstructorValue` is technically a bit unsafe but it works
export function successor(predecessor: Term) {
    return new Inductive(natDefinition, succCons, [], [predecessor], []);
}