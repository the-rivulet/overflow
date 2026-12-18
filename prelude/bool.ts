import { ConstructorDefinition, InductiveDefinition, InductiveTypeValue } from "../inductive/inductive.js";
import { Name, Scopes } from "../kernel/term.js";

export const falseCons: ConstructorDefinition = {name: new Name("false"), fields: []};
export const trueCons: ConstructorDefinition = {name: new Name("true"), fields: []};
export const boolDefinition = new InductiveDefinition(
    new Name("Bool"), 0,
    [], // `Bool` doesn't take any (type) parameters
    [], // nor does it have any index data
    [falseCons, trueCons]
);
export const boolType = new InductiveTypeValue(boolDefinition, [], []);
// add it to the scope
export const installBool = (scopes: Scopes) => boolDefinition.install(scopes);