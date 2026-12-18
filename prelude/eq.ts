import { ConstructorDefinition, Inductive, InductiveDefinition, InductiveTypeValue, scopedValue } from "../inductive/inductive.js";
import { InductiveRec } from "../inductive/recursor.js";
import { Call, MetaContext, Name, Pi, PiType, Scopes, Term, TypeClosure, TypeContext, Universe, ValueContext, Variable } from "../kernel/term.js";

const eqTypeParameter = new Name("A");
const eqLeftParameter = new Name("x");
const eqRightIndex = new Name("y");
/** refl : (A : Type 0) -> (x : A) -> Eq A x x  */
export const reflConstructor: ConstructorDefinition = {
    name: new Name("refl"),
    fields: [],
    resultIndices: scopes => [scopedValue(scopes, eqLeftParameter)]
};
export const eqDefinition = new InductiveDefinition(
    new Name("Eq"), 0,
    [
        {binder: eqTypeParameter, type: _ => new Universe(0)},
        {binder: eqLeftParameter, type: scopes => scopedValue(scopes, eqTypeParameter)}
    ],
    [{binder: eqRightIndex, type: scopes => scopedValue(scopes, eqTypeParameter)}],
    [reflConstructor]
);

/** this and the below assume that all arguments are appropriately typed */
export function eqType(type: Term, left: Term, right: Term) {
    return new InductiveTypeValue(eqDefinition, [type, left], [right]);
}
export function refl(type: Term, value: Term): Inductive {
    return new Inductive(eqDefinition, reflConstructor, [type, value], [], [value]);
}

// helpers for constructing "J", an enigmatically named function
function dependentPiType(
    binder: Name,
    domain: Term,
    scopes: Scopes,
    codomain: (argument: Term, innerScopes: Scopes) => Term
) {
    const neutral = new Variable(binder, domain), neutralScopes = neutral.addTo(scopes);
    const body = codomain(neutral, neutralScopes);
    const outType = new TypeClosure(binder, domain, nextScopes => {
        const argument = nextScopes.vc.get(binder.id) ?? neutral;
        const argumentScopes: Scopes = {
            ...nextScopes,
            tc: nextScopes.tc.extend(binder.id, domain),
            vc: nextScopes.vc.extend(binder.id, argument)
        };
        return codomain(argument, argumentScopes);
    }, scopes, body);
    return new PiType(binder, domain, outType);
}
function buildJMotiveType(type: Term, left: Term, scopes: Scopes): Term {
    const rightBinder = new Name("J_motive_right"), proofBinder = new Name("J_motive_proof");
    return dependentPiType(rightBinder, type, scopes, (right, rightScopes) => {
        const actualType = type.evaluateIn(rightScopes), actualLeft = left.evaluateIn(rightScopes);
        return dependentPiType(
            proofBinder,
            eqType(actualType, actualLeft, right),
            rightScopes,
            () => new Universe(0)
        );
    });
}

/** the "J" combinator. let's break it down.
J :
    (A : Type 0) // the type of the objects to be equated
    -> (x : A) // the first object
    -> (P : // a function that 
        (y : A) // a potential second object
        -> Eq A x y // a potential x = y
        -> Type 0 // a proposition
    )
    -> P x (refl A x) // the proposition is true about x
    -> (y : A) // the second object
    -> (p : Eq A x y -> P y p) // x = y means that it's true about y too
*/
function buildJTerm(): Term {
    const emptyScopes: Scopes = {tc: new TypeContext(), vc: new ValueContext(), mc: new MetaContext()};

    const typeBinder = new Name("J_A");
    const type = new Variable(typeBinder, new Universe(0));
    const typeScopes = type.addTo(emptyScopes);

    const leftBinder = new Name("J_x");
    const left = new Variable(leftBinder, type);
    const leftScopes = left.addTo(typeScopes);

    const motiveBinder = new Name("J_P");
    const motiveType = buildJMotiveType(type, left, leftScopes);
    const motive = new Variable(motiveBinder, motiveType);
    const motiveScopes = motive.addTo(leftScopes);

    const reflexivity = refl(type, left);
    const baseCaseType = new Call(new Call(motive, left), reflexivity);
    const baseCaseBinder = new Name("J_d");
    const baseCase = new Variable(baseCaseBinder, baseCaseType);
    const baseCaseScopes = baseCase.addTo(motiveScopes);

    const rightBinder = new Name("J_y");
    const right = new Variable(rightBinder, type);
    const rightScopes = right.addTo(baseCaseScopes);

    const proofBinder = new Name("J_p");
    const proofType = eqType(type, left, right);
    const proof = new Variable(proofBinder, proofType);

    const motiveRightBinder = new Name("J_motive_y");
    const motiveRight = new Variable(motiveRightBinder, type);
    const motiveProofBinder = new Name("J_motive_p");
    const motiveProof = new Variable(
        motiveProofBinder,
        eqType(type, left, motiveRight)
    );
    const recursorMotive = new Pi(motiveRightBinder, type, new Pi(
        motiveProofBinder,
        eqType(type, left, motiveRight),
        new Call(new Call(motive, motiveRight), motiveProof)
    ));

    const recursor = new InductiveRec(
        eqDefinition,
        [type, left],
        recursorMotive,
        new Map([[reflConstructor.name.id, baseCase]]),
        proof
    );

    // still haven't figured out why it's called "J"
    return new Pi(typeBinder, new Universe(0), new Pi(
        leftBinder, type, new Pi(
            motiveBinder, motiveType, new Pi(
                baseCaseBinder, baseCaseType, new Pi(
                    rightBinder, type, new Pi(proofBinder, proofType, recursor)
                )
            )
        )
    ));
}

export const jName = new Name("J");
export const jDefinition = buildJTerm();

/** install equality and J together. provides `jTerm` and `jType` in addition to the regular `install` stuff */
export function installEq(scopes: Scopes) {
    if(scopes.tc.has(jName.id)) throw new Error(`The "J" name (${jName.name}) is already defined`);
    const installed = eqDefinition.install(scopes);
    const jTerm = jDefinition.evaluateIn(installed.scopes), jType = jTerm.type(installed.scopes);
    const jScopes: Scopes = {
        ...installed.scopes,
        tc: installed.scopes.tc.extend(jName.id, jType),
        vc: installed.scopes.vc.extend(jName.id, jTerm)
    };
    return {...installed, scopes: jScopes, jTerm, jType};
}