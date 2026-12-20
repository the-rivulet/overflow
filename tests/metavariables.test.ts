import { expect, it } from "vitest";
import { IdExpr, PiExpr, PiTypeExpr, UniverseExpr } from "../kernel/expression.js";
import { Call, Closure, emptyScopes, MetaContext, Metavariable, Name, Pi, Scopes, Universe, Variable } from "../kernel/term.js";
import { bindNew, test } from "./helpers.js";

const scopes = emptyScopes();

const identity = (x => new PiExpr(x, new UniverseExpr(0), new IdExpr(x)))(new Name("meta_identity_x"));
const mc = scopes.mc;
const metaA = new Metavariable(new Name("a"), new Universe(0), scopes.tc, scopes.vc);
const metaB = new Metavariable(new Name("b"), new Universe(0), scopes.tc, scopes.vc);
const mx = new Name("x"), my = new Name("y"), mz = new Name("z");
const argument = new Name("argument");
const xVariable = new Variable(mx, new Universe(0)), yVariable = new Variable(my, new Universe(0));

// environment: x -> y, y -> ?a, z -> ?b
const capturedVC = scopes.vc.extend(mx.id, yVariable).extend(my.id, metaA).extend(mz.id, metaB);
const source = xVariable;
const closure = new Closure(argument, env => source.evaluate(env), capturedVC, source);
test("closure includes dependencies from captured values", () => (closure.dependencies.has(metaA.name.id)));
test("closure follows transitive captured dependencies", () => (closure.dependencies.has(metaA.name.id)));
test("closure ignores unrelated environment values", () => (!closure.dependencies.has(metaB.name.id)));
test("resolved captured variables are no longer free", () => (closure.freeVariables.size == 0));

const neutralVC = scopes.vc.extend(mx.id, xVariable);
const neutralClosure = new Closure(argument, env => source.evaluate(env), neutralVC, source);
test("neutral captured variables remain free", () => (neutralClosure.freeVariables.has(mx.id)));

const closedFunction = new Pi(argument, new Universe(0), source).evaluate(capturedVC);
test("ClosedPi includes dependencies from captured values", () => (closedFunction.dependencies.has(metaA.name.id)));
test("ClosedPi excludes unrelated captured dependencies", () => (!closedFunction.dependencies.has(metaB.name.id)));

const goodTypeMeta = Metavariable.fresh(new Universe(1), scopes);
test("valid universe assignment succeeds", () => (mc.assign(goodTypeMeta, new Universe(0))));
test("assigned metavariable can be retrieved", () => (mc.get(goodTypeMeta.name.id) instanceof Universe));

const badTypeMeta = Metavariable.fresh(new Universe(0), scopes);
test("assignment with an incorrect type fails", () => (!mc.assign(badTypeMeta, new Universe(0))));

const directCycle = Metavariable.fresh(new Universe(1), scopes);
test("direct self-dependency is rejected", () => (!mc.assign(directCycle, directCycle)));

const first = Metavariable.fresh(new Universe(1), scopes), second = Metavariable.fresh(new Universe(1), scopes);
test("first metavariable can depend on second", () => (mc.assign(first, second)));
test("indirect dependency cycle is rejected", () => (!mc.assign(second, first)));
test("already assigned metavariable cannot be overwritten", () => (!mc.assign(first, new Universe(0))));

const metaBeforeX = Metavariable.fresh(new Universe(0), scopes);
const xVar = new Variable(new Name("x"), new Universe(0)), scopesWithX = xVar.addTo(scopes);
test("out-of-scope variable assignment is rejected", () => (!mc.assign(metaBeforeX, xVar)));
const metaAfterX = Metavariable.fresh(new Universe(0), scopesWithX);
test("in-scope variable assignment succeeds", () => (mc.assign(metaAfterX, xVar)));

const outerMeta = Metavariable.fresh(new Universe(1), scopes);
const innerMeta = Metavariable.fresh(new Universe(1), scopesWithX);
test("metavariable from a larger context is rejected", () => (!mc.assign(outerMeta, innerMeta)));

it("rolls back all assignments when a transaction fails", () => {
    const m = Metavariable.fresh(new Universe(1), scopes);
    const n = Metavariable.fresh(new Universe(1), scopes);
    const p = Metavariable.fresh(new Universe(1), scopes);
    const success = mc.transaction(() => {
        mc.assign(m, new Universe(0));
        mc.assign(n, m);
        return mc.assign(p, p);
    });
    expect(success).toBe(false);
    expect(mc.get(m.name.id)).toBeUndefined();
    expect(mc.get(n.name.id)).toBeUndefined();
    expect(mc.get(p.name.id)).toBeUndefined();
    expect(mc.dependsOn(n.name.id, m.name.id)).toBe(false);
});

it("preserves pre-existing assignments when a transaction fails", () => {
    const baseline = Metavariable.fresh(new Universe(1), scopes);
    const temporary = Metavariable.fresh(new Universe(1), scopes);
    expect(mc.assign(baseline, new Universe(0))).toBe(true);
    const baselineValue = mc.get(baseline.name.id);
    const result = mc.transaction(() => {
        mc.assign(temporary, baseline);
        return mc.assign(temporary, temporary);
    });
    expect(result).toBe(false);
    expect(mc.get(baseline.name.id)).toBe(baselineValue);
    expect(mc.get(temporary.name.id)).toBeUndefined();
});

it("commits successful transactions and their dependency edges", () => {
    const committedM = Metavariable.fresh(new Universe(1), scopes);
    const committedN = Metavariable.fresh(new Universe(1), scopes);
    const committed = mc.transaction(() => {
        if(!mc.assign(committedM, new Universe(0))) return false;
        return mc.assign(committedN, committedM);
    });
    expect(committed).toBe(true);
    expect(mc.get(committedM.name.id)).toBeInstanceOf(Universe);
    expect(mc.get(committedN.name.id)).toBe(committedM);
    expect(mc.dependsOn(committedN.name.id, committedM.name.id)).toBe(true);
});

it("rolls back a transaction when its callback throws", () => {
    const exceptional = Metavariable.fresh(new Universe(1), scopes);
    let caughtError = false;
    try {
        mc.transaction(() => {
            mc.assign(exceptional, new Universe(0));
            throw new Error("simulated failure");
        });
    } catch(error) {
        caughtError = error instanceof Error && error.message == "simulated failure";
    }
    expect(caughtError).toBe(true);
    expect(mc.get(exceptional.name.id)).toBeUndefined();
});

it("restores assignments and dependency edges from a snapshot", () => {
    const manualA = Metavariable.fresh(new Universe(1), scopes);
    const manualB = Metavariable.fresh(new Universe(1), scopes);
    const snapshot = mc.snapshot();
    mc.assign(manualA, new Universe(0));
    mc.assign(manualB, manualA);
    mc.restore(snapshot);
    expect(mc.get(manualA.name.id)).toBeUndefined();
    expect(mc.get(manualB.name.id)).toBeUndefined();
    expect(mc.dependsOn(manualB.name.id, manualA.name.id)).toBe(false);
});

// unification time!!
const scopesForUnification: Scopes = {...scopes, mc: new MetaContext()};

const testMeta = Metavariable.fresh(new Universe(1), scopesForUnification);
test("unification solves a metavariable", () => testMeta.tryUnify(new Universe(0), scopesForUnification));
test("solved metavariable resolves to its solution", () => {
    const result = testMeta.whnf(scopesForUnification);
    return result instanceof Universe && result.level == 0;
});

const reflexive = Metavariable.fresh(new Universe(1), scopesForUnification);
test("an unsolved metavariable unifies with itself", () => reflexive.tryUnify(reflexive, scopesForUnification));
test("reflexive unification leaves no assignment", () => scopesForUnification.mc.get(reflexive.name.id) == undefined);

const badType = Metavariable.fresh(new Universe(0), scopesForUnification);
test("unification rejects an incorrectly typed solution", () => !badType.tryUnify(new Universe(0), scopesForUnification));
test("failed type unification leaves no assignment", () => scopesForUnification.mc.get(badType.name.id) == undefined);

const cyclic = Metavariable.fresh(new Universe(1), scopesForUnification);
test("unification rejects a direct occurs-check cycle", () => !cyclic.tryUnify(
    new Call(new Universe(0), cyclic),
    scopesForUnification
));
test("direct occurs-check failure leaves no assignment", () => scopesForUnification.mc.get(cyclic.name.id) == undefined);

const fType2 = new PiTypeExpr(new Name("z"), new UniverseExpr(0), new UniverseExpr(0)).check(scopesForUnification);
const fBinding2 = bindNew(scopesForUnification, new Name("f"), fType2);
const aBinding2 = bindNew(fBinding2.scopes, new Name("a"), new Universe(0));
const m2 = Metavariable.fresh(new Universe(0), aBinding2.scopes);
const leftApplication = new Call(fBinding2.variable, m2);
const rightApplication = new Call(fBinding2.variable, aBinding2.variable);

test("unification solves metavariables inside applications", () => leftApplication.tryUnify(
    rightApplication,
    aBinding2.scopes
));
test("application metavariable resolves to its argument", () => m2.whnf(aBinding2.scopes).isDefEq(
    aBinding2.variable, aBinding2.scopes
));

const i = identity.check(scopes), identityType = i.type(scopes);
const f2 = Metavariable.fresh(identityType, scopes);
test("function metavariable can be assigned", () => (scopes.mc.assign(f2, i)));
const binding = bindNew(scopes, new Name("a"), new Universe(0));
const application = new Call(f2, binding.variable);
test(
    "application reduces through a solved function metavariable",
    () => (application.whnf(binding.scopes).isDefEq(binding.variable, binding.scopes))
);

it("treats solved metavariables as definitionally equal to their solutions", () => {
    const meta = Metavariable.fresh(new Universe(1), scopesForUnification);
    const solution = new Universe(0);
    expect(meta.tryUnify(solution, scopesForUnification)).toBe(true);
    expect(meta.isDefEq(solution, scopesForUnification)).toBe(true);
});
