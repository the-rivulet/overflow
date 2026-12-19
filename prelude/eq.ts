import { ConstructorDefinition, Inductive, InductiveDefinition, InductiveTypeValue, scopedValue } from "../inductive/inductive.js";
import { InductiveRec } from "../inductive/recursor.js";
import { applyMany, Call, MetaContext, Name, Pi, PiType, Scopes, Term, TypeClosure, TypeContext, Universe, ValueContext, Variable } from "../kernel/term.js";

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

    const typeBinder = new Name("J_A"), type = new Variable(typeBinder, new Universe(0));
    const typeScopes = type.addTo(emptyScopes);

    const leftBinder = new Name("J_x"), left = new Variable(leftBinder, type);
    const leftScopes = left.addTo(typeScopes);

    const motiveBinder = new Name("J_P"), motiveType = buildJMotiveType(type, left, leftScopes);
    const motive = new Variable(motiveBinder, motiveType);

    const reflexivity = refl(type, left);
    const baseCaseType = new Call(new Call(motive, left), reflexivity), baseCaseBinder = new Name("J_d");
    const baseCase = new Variable(baseCaseBinder, baseCaseType);

    const rightBinder = new Name("J_y"), right = new Variable(rightBinder, type);

    const proofBinder = new Name("J_p");
    const proofType = eqType(type, left, right), proof = new Variable(proofBinder, proofType);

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

function buildSymmetryTerm(): Term {
    const typeBinder = new Name("sym_A"), type = new Variable(typeBinder, new Universe(0));
    const leftBinder = new Name("sym_x"), left = new Variable(leftBinder, type);
    const rightBinder = new Name("sym_y"), right = new Variable(rightBinder, type);
    const proofBinder = new Name("sym_p"), proof = new Variable(proofBinder, eqType(type, left, right));

    const motiveRightBinder = new Name("sym_motive_y");
    const motiveRight = new Variable(motiveRightBinder, type);
    const motiveProofBinder = new Name("sym_motive_p");
    const motive = new Pi(
        motiveRightBinder,
        type,
        new Pi(
            motiveProofBinder,
            eqType(type, left, motiveRight),
            eqType(type, motiveRight, left)
        )
    );

    const symmetry = applyMany(jDefinition, [type, left, motive, refl(type, left), right, proof]);
    return new Pi(typeBinder, new Universe(0), new Pi(
        leftBinder, type, new Pi(
            rightBinder, type, new Pi(proofBinder, eqType(type, left, right), symmetry)
        )
    ));
}

function buildTransitivityTerm(): Term {
    const typeBinder = new Name("trans_A"), type = new Variable(typeBinder, new Universe(0));
    const leftBinder = new Name("trans_x"), left = new Variable(leftBinder, type);
    const middleBinder = new Name("trans_y"), middle = new Variable(middleBinder, type);
    const rightBinder = new Name("trans_z"), right = new Variable(rightBinder, type);
    const firstProofBinder = new Name("trans_p"), firstProof = new Variable(firstProofBinder, eqType(type, left, middle));
    const secondProofBinder = new Name("trans_q"), secondProof = new Variable(secondProofBinder, eqType(type, middle, right));

    const motiveRightBinder = new Name("trans_motive_z");
    const motiveRight = new Variable(motiveRightBinder, type);
    const motiveProofBinder = new Name("trans_motive_q");
    const motive = new Pi(motiveRightBinder, type, new Pi(
        motiveProofBinder,
        eqType(type, middle, motiveRight),
        eqType(type, left, motiveRight)
    ));

    // Compose J with the first proof as its reflexivity case, eliminating
    // the second proof. The recursor captures that proof from this scope.
    const transitivity = applyMany(jDefinition, [type, middle, motive, firstProof, right, secondProof]);
    return new Pi(typeBinder, new Universe(0), new Pi(
        leftBinder, type, new Pi(
            middleBinder, type, new Pi(
                rightBinder, type, new Pi(
                    firstProofBinder, eqType(type, left, middle), new Pi(
                        secondProofBinder,
                        eqType(type, middle, right),
                        transitivity
                    )
                )
            )
        )
    ));
}

export const symmName = new Name("Eq.symm"), symDefinition = buildSymmetryTerm();
export const transName = new Name("Eq.trans"), transDefinition = buildTransitivityTerm();

/** install equality and J together. provides `jTerm` and `jType` in addition to the regular `install` stuff */
export function installEq(scopes: Scopes) {
    for(const name of [jName, symmName, transName]) {
        if(scopes.tc.has(name.id)) {
            throw new Error(`Name ${name.name} is already defined`);
        }
    }

    const installed = eqDefinition.install(scopes);
    const jTerm = jDefinition.evaluateIn(installed.scopes), jType = jTerm.type(installed.scopes);
    let currentScopes: Scopes = {
        ...installed.scopes,
        tc: installed.scopes.tc.extend(jName.id, jType),
        vc: installed.scopes.vc.extend(jName.id, jTerm)
    };

    const symmTerm = symDefinition.evaluateIn(currentScopes), symmType = symmTerm.type(currentScopes);
    currentScopes = {
        ...currentScopes,
        tc: currentScopes.tc.extend(symmName.id, symmType),
        vc: currentScopes.vc.extend(symmName.id, symmTerm)
    };

    const transTerm = transDefinition.evaluateIn(currentScopes), transType = transTerm.type(currentScopes);
    currentScopes = {
        ...currentScopes,
        tc: currentScopes.tc.extend(transName.id, transType),
        vc: currentScopes.vc.extend(transName.id, transTerm)
    };

    return {
        ...installed,
        scopes: currentScopes,
        jTerm,
        jType,
        symTerm: symmTerm,
        symType: symmType,
        transTerm,
        transType
    };
}