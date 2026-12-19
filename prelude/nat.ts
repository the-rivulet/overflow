import { ConstructorDefinition, Inductive, InductiveDefinition, InductiveTypeValue } from "../inductive/inductive.js";
import { Call, MetaContext, Name, Pi, PiType, Scopes, Term, TypeClosure, TypeContext, ValueContext, Variable } from "../kernel/term.js";
import { InductiveRec } from "../inductive/recursor.js";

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

function buildAddDefinition(): Term {
    const leftName = new Name("add_n"), n = new Variable(leftName, natType);
    const motiveIndex = new Name("add_motive_n"), motiveArgument = new Name("add_motive_m");
    const emptyScopes: Scopes = {tc: new TypeContext(), vc: new ValueContext(), mc: new MetaContext()};
    const resultFunctionType = new PiType(
        motiveArgument, natType,
        new TypeClosure(motiveArgument, natType, () => natType, emptyScopes, natType)
    );
    const motive = new Pi(motiveIndex, natType, resultFunctionType);

    const zeroArgument = new Name("add_zero_m"), zeroVariable = new Variable(zeroArgument, natType);
    const zeroCase = new Pi(zeroArgument, natType, zeroVariable);

    const predecessorName = new Name("add_succ_n"), predecessor = new Variable(predecessorName, natType);
    const ihName = new Name("add_succ_ih"), ihArgument = new Name("add_ih_m"), ihType = new PiType(
        ihArgument,
        natType,
        new TypeClosure(ihArgument, natType, () => natType, emptyScopes, natType)
    );
    const ih = new Variable(ihName, ihType);

    const successorArgument = new Name("add_succ_m"), successorVariable = new Variable(successorArgument, natType);
    const successorCase = new Pi(predecessorName, natType, new Pi(
        ihName, ihType, new Pi(
            successorArgument, natType, successor(new Call(ih, successorVariable))
        )
    ));

    const recursor = new InductiveRec(
        natDefinition, [], motive,
        new Map([[zeroCons.name.id, zeroCase], [succCons.name.id, successorCase]]), n
    );
    return new Pi(leftName, natType, recursor);
}


export const addName = new Name("Nat.add");
export const addDefinition = buildAddDefinition();

export function installNat(scopes: Scopes) {
    if(scopes.tc.has(addName.id)) {
        throw new Error(`Name ${addName.name} is already defined`);
    }
    const installed = natDefinition.install(scopes);
    const addTerm = addDefinition.evaluateIn(installed.scopes);
    const addType = addTerm.type(installed.scopes);
    return {
        ...installed,
        scopes: {
            ...installed.scopes,
            tc: installed.scopes.tc.extend(addName.id, addType),
            vc: installed.scopes.vc.extend(addName.id, addTerm)
        },
        addTerm,
        addType
    };
}

/** helper to construct 0 directly */
export const zero = new Inductive(
    natDefinition,
    zeroCons,
    [], // no type parameters
    [], // no fields
    [] // no resulting index data
);
/** helper to construct a successor directly.
doing `new ConstructorValue` is technically a bit unsafe but it works */
export function successor(predecessor: Term) {
    return new Inductive(natDefinition, succCons, [], [predecessor], []);
}