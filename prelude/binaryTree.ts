import { ConstructorDefinition, InductiveDefinition, InductiveClass } from "../inductive/inductive.js";
import { Name, Scopes } from "../kernel/term.js";

// oh no, binary trees
export const treeLeafCons: ConstructorDefinition = {name: new Name("leaf"), fields: []};
export const treeNodeCons: ConstructorDefinition = {
    name: new Name("node"),
    fields: [
        {binder: new Name("leftTree"), type: _ => new InductiveClass(treeDefinition, [], [])},
        {binder: new Name("rightTree"), type: _ => new InductiveClass(treeDefinition, [], [])}
    ]
};
export const treeDefinition = new InductiveDefinition(new Name("Tree"), 0, [], [], [treeLeafCons, treeNodeCons]);
export const installBinaryTree = (scopes: Scopes) => treeDefinition.install(scopes);