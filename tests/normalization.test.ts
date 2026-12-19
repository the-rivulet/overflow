import { CallExpr, IdExpr, PiExpr, PiTypeExpr, UniverseExpr } from "../kernel/expression.js";
import { Call, ClosedPi, ClosedPiType, emptyScopes, Metavariable, Name, Pi, PiType, Scopes, Term, Universe, Variable } from "../kernel/term.js";
import { bindNew, test } from "./helpers.js";

const scopes = emptyScopes();

function isBetaNormal(term: Term, scopes: Scopes): boolean {
    if(term instanceof Universe) return true;
    else if(term instanceof Variable) {
        const head = term.whnf(scopes);
        if(head instanceof Variable && head.name.id == term.name.id) return true;
        else return isBetaNormal(head, scopes);
    } else if(term instanceof Call) {
        const func = term.func.whnf(scopes);
        if(func instanceof ClosedPi) return false;
        return isBetaNormal(term.func, scopes) && isBetaNormal(term.arg, scopes);
    } else if(term instanceof ClosedPiType) {
        const baseCtx = term.myScopes;
        const neutral = new Variable(term.binder, term.inType);
        const env = term.outType.getScopes(neutral, baseCtx), codomain = term.outType.compute(env);
        return isBetaNormal(term.inType, {...scopes, vc: baseCtx.vc}) && isBetaNormal(codomain, {...scopes, vc: env.vc});
    } else if(term instanceof PiType) {
        const baseCtx = term.outType.scopes;
        const neutral = new Variable(term.binder, term.inType);
        const env = term.outType.getScopes(neutral, baseCtx), codomain = term.outType.compute(env);
        return isBetaNormal(term.inType, {...scopes, vc: baseCtx.vc}) && isBetaNormal(codomain, {...scopes, vc: env.vc});
    } else if(term instanceof ClosedPi) {
        const baseCtx = term.myScopes.vc;
        const neutral = new Variable(term.binder, term.inType);
        const bodyCtx = baseCtx.extend(term.binder.id, neutral);
        return isBetaNormal(term.inType, {...scopes, vc: baseCtx}) && isBetaNormal(term.body, {...scopes, vc: bodyCtx});
    } else if(term instanceof Pi) {
        const neutral = new Variable(term.binder, term.inType);
        const bodyCtx = scopes.vc.extend(term.binder.id, neutral);
        return isBetaNormal(term.inType, scopes) && isBetaNormal(term.body, {...scopes, vc: bodyCtx});
    }
    return true;
}
function normalizeAndCheck(description: string, input: Term, expected: Term, testScopes: Scopes) {
    const result = input.normalize(testScopes);
    test(description, () => (isBetaNormal(result, testScopes) && result.isDefEq(expected, testScopes) && expected.isDefEq(result, testScopes)));
    return result;
}

const aSymbol = new Name("a");
const aBinding = bindNew(scopes, aSymbol, new Universe(0));
const aVariable = aBinding.variable;
const aScopes = aBinding.scopes;
const identity = (x => new PiExpr(x, new UniverseExpr(0), new IdExpr(x)))(new Name("x"));
const anotherIdentity = new CallExpr(identity, new IdExpr(aSymbol)).check(aScopes);
normalizeAndCheck("identity application normalizes to its argument", anotherIdentity, aVariable, aScopes);

const innerIdentity = (y => new CallExpr(
    new PiExpr(y, new UniverseExpr(0), new IdExpr(y)),
    new IdExpr(aSymbol)
))(new Name("y"));
const evenMoreIdentity = (z => new CallExpr(
    new PiExpr(z, new UniverseExpr(0), new IdExpr(z)),
    innerIdentity
))(new Name("z")).check(aScopes);
normalizeAndCheck("nested identity applications fully normalize", evenMoreIdentity, aVariable, aScopes);

const func = new Name("f");
const ft = new PiTypeExpr(new Name("input"), new UniverseExpr(0), new UniverseExpr(0)).check(scopes);
const fBinding = bindNew(scopes, func, ft);
const aForF = bindNew(fBinding.scopes, aSymbol, new Universe(0));
const validInnerRedex = (i => new CallExpr(
    new PiExpr(i, new UniverseExpr(0), new IdExpr(i)),
    new IdExpr(aSymbol)
))(new Name("i"));
const neutralApplication = new CallExpr(new IdExpr(func), validInnerRedex).check(aForF.scopes);
normalizeAndCheck("arguments of neutral applications are fully normalized", neutralApplication, new Call(fBinding.variable, aForF.variable), aForF.scopes);

const functionWithRedex = ((x, y) => new PiExpr(
    x,
    new UniverseExpr(0),
    new CallExpr(
        new PiExpr(y, new UniverseExpr(0), new IdExpr(y)),
        new IdExpr(x)
    )
))(new Name("x"), new Name("y")).check(scopes);
const expectedIdentity = (x => new PiExpr(
    x,
    new UniverseExpr(0),
    new IdExpr(x)
))(new Name("x")).check(scopes);
normalizeAndCheck("function bodies are normalized under binders", functionWithRedex, expectedIdentity, scopes);

const nx = new Name("x"), ny = new Name("y"), nz = new Name("z");
const nestedFunction = new PiExpr(
    nx, new UniverseExpr(0),
    new PiExpr(
        ny, new UniverseExpr(0),
        new CallExpr(
            new PiExpr(nz, new UniverseExpr(0), new IdExpr(nz)),
            new IdExpr(nx)
        )
    )
).check(scopes);
const ex = new Name("outer"), ey = new Name("inner");
const expectedNestedFunction = new PiExpr(ex, new UniverseExpr(0), new PiExpr(ey, new UniverseExpr(0), new IdExpr(ex))).check(scopes);
const normalizedNested = normalizeAndCheck("nested function bodies are fully normalized", nestedFunction, expectedNestedFunction, scopes);

const tx = new Name("x"), ty = new Name("y");
const dependentType = new PiTypeExpr(
    tx, new UniverseExpr(0),
    new CallExpr(
        new PiExpr(ty, new UniverseExpr(0), new IdExpr(ty)),
        new IdExpr(tx)
    )
).check(scopes);
const normalizedDependentType = dependentType.normalize(scopes);
test("dependent codomain normalizes when instantiated", () => {
    if(!(normalizedDependentType instanceof PiType)) return false;
    const probe = new Variable(new Name("probe"), new Universe(0));
    const codomain = normalizedDependentType.outType.apply(probe);
    return codomain instanceof Variable
        && codomain.name.id == probe.name.id
        && isBetaNormal(normalizedDependentType, scopes);
});

const domainA = new Name("A"), domainX = new Name("x");
const reducibleDomain = new CallExpr(
    new PiExpr(domainA, new UniverseExpr(1), new IdExpr(domainA)),
    new UniverseExpr(0)
);
const functionWithReducibleDomain = new PiExpr(domainX, reducibleDomain, new IdExpr(domainX)).check(scopes);
const normalizedDomainFunction = functionWithReducibleDomain.normalize(scopes);
test("function input types are normalized", () =>
    normalizedDomainFunction instanceof Pi &&
    normalizedDomainFunction.inType instanceof Universe &&
    normalizedDomainFunction.inType.level == 0 &&
    isBetaNormal(normalizedDomainFunction, scopes)
);
test("normalizing an already normalized term changes nothing", () => {
    if(!normalizedNested) return false;
    const once = normalizedNested.normalize(scopes);
    const twice = once.normalize(scopes);
    return isBetaNormal(once, scopes) &&
        isBetaNormal(twice, scopes) &&
        once.isDefEq(twice, scopes) &&
        twice.isDefEq(once, scopes);
});

const bBinding = bindNew(aScopes, new Name("b"), new Universe(0));
test("normalizing nested functions preserves captured arguments", () => {
    if(!normalizedNested) return false;
    const closedOuter = normalizedNested.evaluate(bBinding.scopes.vc);
    if(!(closedOuter instanceof ClosedPi)) return false;
    const inner = closedOuter.closure().apply(aVariable);
    if(!(inner instanceof ClosedPi)) return false;
    const result = inner.closure().apply(bBinding.variable);
    return result instanceof Variable && result.name.id == aVariable.name.id;
});