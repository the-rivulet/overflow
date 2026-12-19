import { InductiveRec } from "../inductive/recursor.js";
import { applyMany, Call, Name, Pi, Scopes, Term, Variable } from "../kernel/term.js";
import { eqType, refl } from "../prelude/eq.js";
import { addName, natDefinition, natType, successor, zero, zeroCons, succCons } from "../prelude/nat.js";
import { congrName } from "./eq.js";

/**
 * addZeroRight : (n : Nat) -> Eq Nat (Nat.add n zero) n
 *
 * Proved by Nat induction. The successor case maps the induction hypothesis
 * through `succ` using the J-derived congruence theorem.
 */
function buildAddZeroRight(scopes: Scopes): Term {
    const add = scopes.vc.get(addName.id), congr = scopes.vc.get(congrName.id);
    if(add == undefined) throw new Error("Nat.add must be installed before Nat.addZeroRight");
    else if(congr == undefined) throw new Error("Eq.congr must be installed before Nat.addZeroRight");

    const nName = new Name("addZeroRight_n"), n = new Variable(nName, natType);
    const motiveName = new Name("addZeroRight_motive_n");
    const motiveVariable = new Variable(motiveName, natType);
    const motive = new Pi(
        motiveName,
        natType,
        eqType(natType, new Call(new Call(add, motiveVariable), zero), motiveVariable)
    );

    const zeroCase = refl(natType, zero);
    const predecessorName = new Name("addZeroRight_succ_n");
    const predecessor = new Variable(predecessorName, natType);
    const ihName = new Name("addZeroRight_ih");
    const ih = new Variable(ihName, eqType(natType, new Call(new Call(add, predecessor), zero), predecessor));

    const succArgumentName = new Name("addZeroRight_succ_arg");
    const succArgument = new Variable(succArgumentName, natType);
    const succFunction = new Pi(succArgumentName, natType, successor(succArgument));
    const successorCase = new Pi(
        predecessorName,
        natType,
        new Pi(
            ihName,
            ih.type(scopes),
            applyMany(congr, [
                natType,
                natType,
                succFunction,
                new Call(new Call(add, predecessor), zero),
                predecessor,
                ih
            ])
        )
    );

    return new Pi(
        nName,
        natType,
        new InductiveRec(
            // Nat is recovered from the type of the scrutinee; its definition
            // is carried by the imported constructor definitions.
            natDefinition,
            [],
            motive,
            new Map<symbol, Term>([[zeroCons.name.id, zeroCase], [succCons.name.id, successorCase]]),
            n
        )
    );
}

export const addZeroRightName = new Name("Nat.addZeroRight");

/** Install the first propositional arithmetic theorem into a scope that already has Nat and Eq. */
export function installNatTheorems(scopes: Scopes) {
    if(scopes.tc.has(addZeroRightName.id)) {
        throw new Error(`Name ${addZeroRightName.name} is already defined`);
    }
    const addZeroRightTerm = buildAddZeroRight(scopes).evaluateIn(scopes);
    const addZeroRightType = addZeroRightTerm.type(scopes);
    return {
        scopes: {
            ...scopes,
            tc: scopes.tc.extend(addZeroRightName.id, addZeroRightType),
            vc: scopes.vc.extend(addZeroRightName.id, addZeroRightTerm)
        },
        addZeroRightTerm,
        addZeroRightType
    };
}
