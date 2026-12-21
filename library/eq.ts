import { Name, Scopes } from "../kernel/term.js";
import { eqDefinition, installEq, reflConstructor } from "../prelude/eq.js";
import { SourceLibraryModule } from "./module.js";
import equalitySource from "./eq.ovf?raw";

export const jName = new Name("Eq.j");
export const symmName = new Name("Eq.symm");
export const transName = new Name("Eq.trans");
export const congrName = new Name("Eq.congr");

export interface EqualityTheoremNames {
    symm: Name;
    trans: Name;
    congr: Name;
}

export const equalityLibrary = new SourceLibraryModule({
    source: equalitySource,
    exports: {
        j: {sourceName: "Eq.j", name: jName},
        symm: {sourceName: "Eq.symm", name: symmName},
        trans: {sourceName: "Eq.trans", name: transName},
        congr: {sourceName: "Eq.congr", name: congrName}
    },
    bootstrap: {
        installers: {eq: installEq},
        globals: {
            Eq: eqDefinition.name,
            "Eq.refl": reflConstructor.name
        }
    }
});

export function installEqTheorems(scopes: Scopes) {
    const module = equalityLibrary.install(scopes, undefined);
    const {j, symm, trans, congr} = module.exports;
    const names = {j: j.name, symm: symm.name, trans: trans.name, congr: congr.name};
    return {
        scopes: module.scopes,
        names,
        jTerm: j.value,
        jType: j.type,
        symmTerm: symm.value,
        symmType: symm.type,
        transTerm: trans.value,
        transType: trans.type,
        congrTerm: congr.value,
        congrType: congr.type
    };
}
