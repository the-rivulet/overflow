import { Call, emptyScopes, Name, Pi, PiType, Scopes, Term, TypeClosure, Universe, Variable } from "../kernel/term.js";
import { InductiveRec } from "../inductive/recursor.js";
import { eqDefinition, eqType, refl, reflConstructor } from "../prelude/eq.js";
import { CallExpr, Expression, IdExpr, PiExpr, PiTypeExpr, UniverseExpr } from "../kernel/expression.js";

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
    const typeBinder = new Name("J_A"), type = new Variable(typeBinder, new Universe(0));
    const typeScopes = type.addTo(emptyScopes());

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

// some equality theorems
const eq = (type: Expression, left: Expression, right: Expression) =>
    CallExpr.all(new IdExpr(eqDefinition.name), type, left, right);
const reflExpr = (type: Expression, value: Expression) =>
    CallExpr.all(new IdExpr(reflConstructor.name), type, value);

function buildSymmetryExpression() {
    const AName = new Name("sym_A"), xName = new Name("sym_x");
    const yName = new Name("sym_y"), pName = new Name("sym_p");
    const motiveYName = new Name("sym_motive_y"), motivePName = new Name("sym_motive_p");

    const A = new IdExpr(AName), x = new IdExpr(xName), y = new IdExpr(yName), p = new IdExpr(pName);

    const motive = PiExpr.all([
        [motiveYName, A],
        [motivePName, eq(A, x, new IdExpr(motiveYName))]
    ], eq(A, new IdExpr(motiveYName), x));

    return PiExpr.all([
        [AName, new UniverseExpr()],
        [xName, A],
        [yName, A],
        [pName, eq(A, x, y)]
    ], CallExpr.all(new IdExpr(jName), A, x, motive, reflExpr(A, x), y, p))
}

function buildTransitivityExpression() {
    const AName = new Name("trans_A"), xName = new Name("trans_x");
    const yName = new Name("trans_y"), zName = new Name("trans_z");
    const pName = new Name("trans_p"), qName = new Name("trans_q");
    const motiveZName = new Name("trans_motive_z"), motiveQName = new Name("trans_motive_q");

    const A = new IdExpr(AName), x = new IdExpr(xName), y = new IdExpr(yName);
    const z = new IdExpr(zName), p = new IdExpr(pName), q = new IdExpr(qName);

    const motive = PiExpr.all([
        [motiveZName, A],
        [motiveQName, eq(A, y, new IdExpr(motiveZName))]
    ], eq(A, x, new IdExpr(motiveZName)));

    return PiExpr.all([
        [AName, new UniverseExpr()],
        [xName, A],
        [yName, A],
        [zName, A],
        [pName, eq(A, x, y)],
        [qName, eq(A, y, z)]
    ], CallExpr.all(new IdExpr(jName), A, y, motive, p, z, q));
}

export function buildCongruenceExpression() {
    const typeAName = new Name("congr_A"), typeBName = new Name("congr_B");
    const functionName = new Name("congr_f"), leftName = new Name("congr_x");
    const rightName = new Name("congr_y"), proofName = new Name("congr_p");
    const functionArgumentName = new Name("congr_function_argument");
    const motiveRightName = new Name("congr_motive_y"), motiveProofName = new Name("congr_motive_p");

    const A = new IdExpr(typeAName), B = new IdExpr(typeBName), f = new IdExpr(functionName);
    const x = new IdExpr(leftName), y = new IdExpr(rightName), p = new IdExpr(proofName);

    const fx = new CallExpr(f, x);
    const functionType = new PiTypeExpr(functionArgumentName, A, B);
    const motive = PiExpr.all([
        [motiveRightName, A],
        [motiveProofName, eq(A, x, new IdExpr(motiveRightName))]
    ], eq(B, fx, new CallExpr(f, new IdExpr(motiveRightName))));

    return PiExpr.all([
        [typeAName, new UniverseExpr()],
        [typeBName, new UniverseExpr()],
        [functionName, functionType],
        [leftName, A],
        [rightName, A],
        [proofName, eq(A, x, y)]
    ], CallExpr.all(new IdExpr(jName), A, x, motive, reflExpr(B, fx), y, p));
}

export const symmName = new Name("Eq.symm"), symDefinition = buildSymmetryExpression();
export const transName = new Name("Eq.trans"), transDefinition = buildTransitivityExpression();
export const congrName = new Name("Eq.congr"), congrDefinition = buildCongruenceExpression();

/** expects this scope to already have eq installed */
export function installEqTheorems(scopes: Scopes) {
    for(const name of [jName, symmName, transName, congrName]) {
        if(scopes.tc.has(name.id)) {
            throw new Error(`Name ${name.name} is already defined`);
        }
    }

    const jTerm = jDefinition.evaluateIn(scopes), jType = jTerm.type(scopes);
    let currentScopes: Scopes = {
        ...scopes,
        tc: scopes.tc.extend(jName.id, jType),
        vc: scopes.vc.extend(jName.id, jTerm)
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
    const congrTerm = congrDefinition.evaluateIn(currentScopes), congrType = congrTerm.type(currentScopes);
    currentScopes = {
        ...currentScopes,
        tc: currentScopes.tc.extend(congrName.id, congrType),
        vc: currentScopes.vc.extend(congrName.id, congrTerm)
    };

    return {
        ...scopes,
        scopes: currentScopes,
        jTerm, jType,
        symmTerm, symmType,
        transTerm, transType,
        congrTerm, congrType
    };
}