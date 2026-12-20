
import { installAll } from "../kernel/install.js";
import { Name, Scopes } from "../kernel/term.js";
import { boolDefinition, falseCons, installBool, trueCons } from "./bool.js";
import { eqDefinition, installEq, reflConstructor } from "./eq.js";
import { installList, listConsCons, listDefinition, listNilCons } from "./list.js";
import { addName, installNat, natDefinition, succCons, zeroCons } from "./nat.js";
import { installOption, noneCons, optionDefinition, someCons } from "./option.js";
import { installPair, pairCons, pairDefinition } from "./pair.js";
import { headCons, installVec, nilCons, vecDefinition } from "./vec.js";
import { installBinaryTree, treeDefinition, treeLeafCons, treeNodeCons} from "./binaryTree.js";
import { congrName, installEqTheorems, jName, symmName, transName } from "../library/eq.js";
import { addZeroRightName, installNatTheorems } from "../library/nat.js";

export function installPrelude(initialScopes: Scopes) {
    const installed = installAll(initialScopes, {
        bool: installBool,
        nat: installNat,
        option: installOption,
        vec: installVec,
        binaryTree: installBinaryTree,
        list: installList,
        pair: installPair,
        eq: installEq,
        eqTheorems: installEqTheorems,
        natTheorems: installNatTheorems
    });
    const globals = new Map<string, Name>([
        ["Bool", boolDefinition.name],
        ["Bool.false", falseCons.name],
        ["Bool.true", trueCons.name],

        ["Nat", natDefinition.name],
        ["Nat.zero", zeroCons.name],
        ["Nat.succ", succCons.name],
        ["Nat.add", addName],

        ["Option", optionDefinition.name],
        ["Option.none", noneCons.name],
        ["Option.some", someCons.name],

        ["Vec", vecDefinition.name],
        ["Vec.nil", nilCons.name],
        ["Vec.cons", headCons.name],

        ["Tree", treeDefinition.name],
        ["Tree.leaf", treeLeafCons.name],
        ["Tree.node", treeNodeCons.name],

        ["List", listDefinition.name],
        ["List.nil", listNilCons.name],
        ["List.cons", listConsCons.name],

        ["Pair", pairDefinition.name],
        ["Pair.pair", pairCons.name],

        ["Eq", eqDefinition.name],
        ["Eq.refl", reflConstructor.name],

        // theorems
        ["Eq.j", jName],
        ["Eq.symm", symmName],
        ["Eq.trans", transName],
        ["Eq.congr", congrName],

        ["Nat.addZeroRight", addZeroRightName]
    ]);
    return {...installed, globals, operators: new Map([["+", addName]])};
}
