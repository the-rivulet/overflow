import { InductiveRecExpr } from "../inductive/recursor.js";
import { CallExpr, Expression, IdExpr, PiExpr } from "../kernel/expression.js";
import { Name, Scopes } from "../kernel/term.js";
import { eqDefinition, reflConstructor } from "../prelude/eq.js";
import { addName, natDefinition, zeroCons, succCons } from "../prelude/nat.js";
import { congrName } from "./eq.js";

export function buildAddZeroRightExpression() {
    const nName = new Name("addZeroRight_n");
    const motiveName = new Name("addZeroRight_motive_n");
    const predecessorName = new Name("addZeroRight_succ_n");
    const ihName = new Name("addZeroRight_ih");
    const succArgumentName = new Name("addZeroRight_succ_arg");

    const Nat = new IdExpr(natDefinition.name), n = new IdExpr(nName), predecessor = new IdExpr(predecessorName);
    const zero = new IdExpr(zeroCons.name), succ = new IdExpr(succCons.name), add = new IdExpr(addName);
    const m = new IdExpr(motiveName), reflCons = new IdExpr(reflConstructor.name), ih = new IdExpr(ihName);
    const eqDef = new IdExpr(eqDefinition.name), succArg = new IdExpr(succArgumentName), congr = new IdExpr(congrName);

    const eq = (left: Expression, right: Expression) => CallExpr.all(eqDef, Nat, left, right);
    const addAt = (value: Expression) => CallExpr.all(add, value, zero);

    const motive = new PiExpr(motiveName, Nat, eq(addAt(m), m));
    const zeroCase = CallExpr.all(reflCons, Nat, zero);

    const ihType = eq(addAt(predecessor), predecessor);
    const succFunction = new PiExpr(succArgumentName, Nat, new CallExpr(succ, succArg));
    const successorCase = PiExpr.all([
        [predecessorName, Nat],
        [ihName, ihType]
    ], CallExpr.all(congr, Nat, Nat, succFunction, addAt(predecessor), predecessor, ih));

    const recursor = new InductiveRecExpr(natDefinition, motive, new Map([
        [zeroCons.name.id, zeroCase],
        [succCons.name.id, successorCase]
    ]), n);
    return new PiExpr(nName, Nat, recursor);
}

export const addZeroRightName = new Name("Nat.addZeroRight");

export function installNatTheorems(scopes: Scopes) {
    if(scopes.tc.has(addZeroRightName.id)) {
        throw new Error(`Name ${addZeroRightName.name} is already defined`);
    }
    const addZeroRightTerm = buildAddZeroRightExpression().evaluateIn(scopes);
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
