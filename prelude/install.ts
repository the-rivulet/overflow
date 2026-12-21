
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
import { installEqTheorems } from "../library/eq.js";
import { addAssocName, addCommName, addSuccRightName, addZeroRightName, installNatTheorems } from "../library/nat.js";

function omitScopes<T extends {scopes: Scopes}>(result: T) {
    const {scopes: _scopes, ...exports} = result;
    return exports;
}

export function installPrelude(initialScopes: Scopes) {
    const base = installAll(initialScopes, {
        bool: installBool,
        nat: installNat,
        option: installOption,
        vec: installVec,
        binaryTree: installBinaryTree,
        list: installList,
        pair: installPair,
        eq: installEq
    });

    const eqTheorems = installEqTheorems(base.scopes);
    const natTheorems = installNatTheorems(eqTheorems.scopes, eqTheorems.names);
    const installed = {
        ...base,
        scopes: natTheorems.scopes,
        eqTheorems: omitScopes(eqTheorems),
        natTheorems: omitScopes(natTheorems)
    };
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
        ["Eq.j", eqTheorems.names.j],
        ["Eq.symm", eqTheorems.names.symm],
        ["Eq.trans", eqTheorems.names.trans],
        ["Eq.congr", eqTheorems.names.congr],

        ["Nat.addZeroRight", addZeroRightName],
        ["Nat.addSuccRight", addSuccRightName],
        ["Nat.addComm", addCommName],
        ["Nat.addAssoc", addAssocName]
    ]);
    return {...installed, globals, operators: new Map([["+", addName]])};
}
