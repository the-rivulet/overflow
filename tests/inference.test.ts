import { CallExpr, Expression, IdExpr, PiExpr, PiTypeExpr, UniverseExpr } from "../kernel/expression.js";
import { Call, emptyScopes, MetaContext, Metavariable, Name, PiType, Scopes, Term, Universe } from "../kernel/term.js";
import { bindNew, expectThrows, test } from "./helpers.js";

const scopes = emptyScopes();

// tests to infer types and decide whether they are fully constrained or underconstrained.
interface InferenceResult { term: Term; type: Term;}
function inferExpression(expression: Expression, scopes: Scopes): InferenceResult {
    const snapshot = scopes.mc.snapshot();
    try {
        const term = expression.check(scopes), type = term.type(scopes).whnf(scopes);
        const unresolved = scopes.mc.findUnsolvedMetavariables([term, type]);
        if(unresolved.length) {
            const details = unresolved.map(meta => `${meta.toString()} : ${meta.expectedType.toString()}`).join(", ");
            throw new Error(`some metavariables weren't solved in ${expression.toString()}: ${details}`);
        }
        return {term, type};
    } catch (error) {
        scopes.mc.restore(snapshot);
        throw error;
    }
}

// type inference tests
const inferenceScopes: Scopes = {...scopes, mc: new MetaContext()};

// create a simple type and a value of that type
const natName = new Name("Nat");
const zeroName = new Name("zero");
const natBinding = bindNew(inferenceScopes, natName, new Universe(0));
const zeroBinding = bindNew(natBinding.scopes, zeroName, natBinding.variable);
const inferredIdentity = (x => new PiExpr(x, new IdExpr(x)))(new Name("x"));
const identityAppliedToZero = new CallExpr(inferredIdentity, new IdExpr(zeroName));
const inferredApplication = inferExpression(identityAppliedToZero, zeroBinding.scopes);
test(
    "application infers an unannotated function parameter",
    () => (inferredApplication.type.isDefEq(natBinding.variable, zeroBinding.scopes))
);

expectThrows("standalone unannotated identity is underconstrained", () => {
    const y = new Name("y");
    inferExpression(new PiExpr(y, new IdExpr(y)), zeroBinding.scopes);
});

const expectedNatToNat = new PiTypeExpr(new Name("n"), new IdExpr(natName), new IdExpr(natName)).check(zeroBinding.scopes);
const checkedIdentity = (y => new PiExpr(y, new IdExpr(y)))(new Name("y")).verify(zeroBinding.scopes, expectedNatToNat);
test(
    "unannotated identity checks against Nat -> Nat",
    () => (checkedIdentity.type(zeroBinding.scopes).isDefEq(expectedNatToNat, zeroBinding.scopes))
);

expectThrows("lambda body must match its expected codomain", () => {
    new PiExpr(new Name("bad"), new IdExpr(natName)).verify(zeroBinding.scopes, expectedNatToNat);
});

// testing `Call` refining metavariables
const provisionalScopes: Scopes = {...scopes, mc: new MetaContext()};
const blah = bindNew(provisionalScopes, new Name("blah"), new Universe(0));
const unknownFunctionType = Metavariable.fresh(new Universe(1), blah.scopes);
const unknownFunction = bindNew(blah.scopes, new Name("f"), unknownFunctionType);
const apple = new CallExpr(
    new IdExpr(unknownFunction.variable.name),
    new IdExpr(blah.variable.name)
).check(unknownFunction.scopes);
test(
    "applying a function with an unknown type constrains its type",
    () => (unknownFunctionType.whnf(blah.scopes) instanceof PiType)
);
const inferredFunctionType = unknownFunctionType.whnf(blah.scopes);
test(
    "provisional function domain is inferred from its argument",
    () => (inferredFunctionType instanceof PiType &&
    inferredFunctionType.inType.whnf(blah.scopes).isDefEq(blah.variable.type(blah.scopes), blah.scopes))
);
test(
    "provisional codomain retains its dependence on the argument",
    () => (apple.type(blah.scopes) instanceof Call)
);

const rollbackScopes: Scopes = {...scopes, mc: new MetaContext()};
const unknownType = Metavariable.fresh(new Universe(1), rollbackScopes);
const toRollBack = bindNew(rollbackScopes, new Name("f"), unknownType);
const invalidArgument = new CallExpr(new IdExpr(toRollBack.variable.name), new UniverseExpr(2));
expectThrows(
    "invalid application rolls back provisional function type",
    () => invalidArgument.check(toRollBack.scopes)
);
test(
    "failed application leaves function type unsolved",
    () => (unknownType.whnf(toRollBack.scopes) == unknownType)
);

