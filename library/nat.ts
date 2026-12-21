import { Name, Scopes } from "../kernel/term.js";
import { eqDefinition, installEq, reflConstructor } from "../prelude/eq.js";
import { addName, installNat, natDefinition, succCons, zeroCons } from "../prelude/nat.js";
import { congrName, equalityLibrary, symmName, transName } from "./eq.js";
import type { EqualityTheoremNames } from "./eq.js";
import { SourceLibraryModule } from "./module.js";
import natTheoremSource from "./nat.ovf?raw";

export const addZeroRightName = new Name("Nat.addZeroRight");
export const addSuccRightName = new Name("Nat.addSuccRight");
export const addCommName = new Name("Nat.addComm");
export const addAssocName = new Name("Nat.addAssoc");

const natTheoremLibrary = new SourceLibraryModule({
    source: natTheoremSource,
    exports: {
        addZeroRight: {sourceName: "Nat.addZeroRight", name: addZeroRightName},
        addSuccRight: {sourceName: "Nat.addSuccRight", name: addSuccRightName},
        addComm: {sourceName: "Nat.addComm", name: addCommName},
        addAssoc: {sourceName: "Nat.addAssoc", name: addAssocName}
    },
    imports: (installedNames: EqualityTheoremNames) => [
        {module: equalityLibrary, export: "symm", name: installedNames.symm},
        {module: equalityLibrary, export: "trans", name: installedNames.trans},
        {module: equalityLibrary, export: "congr", name: installedNames.congr}
    ],
    bootstrap: {
        installers: {nat: installNat, eq: installEq},
        globals: {
            Nat: natDefinition.name,
            "Nat.zero": zeroCons.name,
            "Nat.succ": succCons.name,
            "Nat.add": addName,
            Eq: eqDefinition.name,
            "Eq.refl": reflConstructor.name
        },
        operators: {
            "+": addName
        }
    }
});

export function installNatTheorems(
    scopes: Scopes,
    installedNames: EqualityTheoremNames = {symm: symmName, trans: transName, congr: congrName}
) {
    const module = natTheoremLibrary.install(scopes, installedNames);
    const {addZeroRight, addSuccRight, addComm, addAssoc} = module.exports;
    return {
        scopes: module.scopes,
        addZeroRightTerm: addZeroRight.value,
        addZeroRightType: addZeroRight.type,
        addSuccRightTerm: addSuccRight.value,
        addSuccRightType: addSuccRight.type,
        addCommTerm: addComm.value,
        addCommType: addComm.type,
        addAssocTerm: addAssoc.value,
        addAssocType: addAssoc.type
    };
}
