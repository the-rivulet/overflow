import { InductiveRec } from "../inductive/recursor.js";
import { IdExpr } from "../kernel/expression.js";
import { applyMany, Call, Constant, emptyScopes, Name, Pi, PiType, Variable } from "../kernel/term.js";
import { natType, successor, zero } from "../prelude/nat.js";
import { eqDefinition, eqType, installEq, refl, reflConstructor } from "../prelude/eq.js";
import { installEqTheorems, jName, symmName, transName } from "../library/eq.js";
import { installAll } from "../kernel/install.js";
import { describe, expect, it } from "vitest";

describe("propositional equality and J", () => {
    const es = emptyScopes(), eq = installAll(es, {def: installEq, thm: installEqTheorems});
    const scopes = eq.scopes;

    it("defines equality with the left endpoint as a parameter and the right endpoint as an index", () => {
        expect(eqDefinition.parameters).toHaveLength(2);
        expect(eqDefinition.indices).toHaveLength(1);
        expect(eqDefinition.constructors).toEqual([reflConstructor]);
    });

    it("constructs reflexivity at Eq A x x", () => {
        const proof = refl(natType, zero);
        expect(proof.type(scopes).isDefEq(eqType(natType, zero, zero), scopes)).toBe(true);
    });

    it("installs refl with the expected constructor type", () => {
        const reflFunction = eq.def.constructorTerms.get(reflConstructor.name.id)!;
        const appliedRefl = new Call(new Call(reflFunction, natType), zero);
        expect(appliedRefl.type(scopes).isDefEq(eqType(natType, zero, zero), scopes)).toBe(true);
    });

    it("does not make reflexivity inhabit an equality between distinct endpoints", () => {
        const one = successor(zero), proof = refl(natType, zero);
        expect(proof.type(scopes).isDefEq(eqType(natType, zero, one), scopes)).toBe(false);
    });

    it("installs J as an ordinary term in the supplied scope", () => {
        const installedJ = scopes.vc.get(jName.id);
        expect(installedJ).toBeInstanceOf(Constant);
        expect(installedJ?.toString()).toBe("Eq.j");
        expect(scopes.vc.getDefinition(jName.id)).toBe(eq.thm.jTerm);
        expect(scopes.tc.get(jName.id)).toBe(eq.thm.jType);
    });

    it("J has a dependent function type", () => {
        expect(eq.thm.jType.toString()).toContain("P y proof");
        expect(eq.thm.jTerm.type(scopes).isDefEq(eq.thm.jType, scopes)).toBe(true);
    });

    it("J computes to its base case on reflexivity", () => {
        const motiveYName = new Name("J_constant_motive_y");
        const motiveY = new Variable(motiveYName, natType);
        const motiveProofName = new Name("J_constant_motive_proof");
        const motive = new Pi(motiveYName, natType, new Pi(
            motiveProofName, eqType(natType, zero, motiveY), natType
        ));
        const proof = refl(natType, zero);
        const application = applyMany(eq.thm.jTerm, [natType, zero, motive, zero, zero, proof]);
        expect(application.type(scopes).isDefEq(natType, scopes)).toBe(true);
        expect(application.whnf(scopes).isDefEq(zero, scopes)).toBe(true);
    });

    it("supports a motive that depends on the equality proof itself", () => {
        const motiveYName = new Name("J_proof_dependent_y");
        const motiveY = new Variable(motiveYName, natType);
        const motiveProofName = new Name("J_proof_dependent_proof");
        const motiveProofType = eqType(natType, zero, motiveY);
        const motiveProof = new Variable(motiveProofName, motiveProofType);
        const motive = new Pi(motiveYName, natType, new Pi(
            motiveProofName,
            motiveProofType,
            eqType(motiveProofType, motiveProof, motiveProof)
        ));

        const baseEqualityType = eqType(natType, zero, zero);
        const baseProof = refl(natType, zero);
        const baseCase = refl(baseEqualityType, baseProof);
        const result = applyMany(
            eq.thm.jTerm,
            [natType, zero, motive, baseCase, zero, baseProof]
        );
        const expectedType = eqType(baseEqualityType, baseProof, baseProof);
        expect(result.type(scopes).isDefEq(expectedType, scopes)).toBe(true);
        expect(result.whnf(scopes).isDefEq(baseCase, scopes)).toBe(true);
    });

    it("does not reduce J when its equality proof is neutral", () => {
        const rightName = new Name("J_neutral_right"), right = new Variable(rightName, natType);
        const rightScopes = right.addTo(scopes);
        const proofName = new Name("J_neutral_proof"), proof = new Variable(proofName, eqType(natType, zero, right));
        const proofScopes = proof.addTo(rightScopes);
        const motiveYName = new Name("J_neutral_motive_y");
        const motiveY = new Variable(motiveYName, natType);
        const motiveProofName = new Name("J_neutral_motive_proof");
        const motiveProofType = eqType(natType, zero, motiveY);
        const motiveProof = new Variable(motiveProofName, motiveProofType);
        const motive = new Pi(motiveYName, natType, new Pi(
            motiveProofName,
            motiveProofType,
            eqType(motiveProofType, motiveProof, motiveProof)
        ));
        const baseEqualityType = eqType(natType, zero, zero);
        const baseProof = refl(natType, zero);
        const baseCase = refl(baseEqualityType, baseProof);
        const application = applyMany(
            eq.thm.jTerm,
            [natType, zero, motive, baseCase, right, proof]
        );
        expect(application.type(proofScopes).isDefEq(
            eqType(eqType(natType, zero, right), proof, proof), proofScopes
        )).toBe(true);
        expect(application.whnf(proofScopes)).toBeInstanceOf(InductiveRec);
    });
    it("installs symmetry and transitivity correctly", () => {
        expect(scopes.vc.get(symmName.id)).toBeInstanceOf(Constant);
        expect(scopes.vc.getDefinition(symmName.id)).toBe(eq.thm.symmTerm);
        expect(scopes.tc.get(symmName.id)).toBe(eq.thm.symmType);
        expect(scopes.vc.get(transName.id)).toBeInstanceOf(Constant);
        expect(scopes.vc.getDefinition(transName.id)).toBe(eq.thm.transTerm);
        expect(scopes.tc.get(transName.id)).toBe(eq.thm.transType);
        expect(eq.thm.symmTerm.type(scopes).isDefEq(eq.thm.symmType, scopes)).toBe(true);
        expect(eq.thm.transTerm.type(scopes).isDefEq(eq.thm.transType, scopes)).toBe(true);
        const symmReferenceType = new IdExpr(symmName).check(scopes).type(scopes).whnf(scopes);
        const transReferenceType = new IdExpr(transName).check(scopes).type(scopes).whnf(scopes);
        expect(symmReferenceType).toBeInstanceOf(PiType);
        expect(transReferenceType).toBeInstanceOf(PiType);
        expect((symmReferenceType as PiType).implicit).toBe(true);
        expect((transReferenceType as PiType).implicit).toBe(true);
    });

    it("symmetry has the expected type and maps refl to refl", () => {
        const proof = refl(natType, zero);
        const result = applyMany(eq.thm.symmTerm, [natType, zero, zero, proof]);
        expect(result.type(scopes).isDefEq(eqType(natType, zero, zero), scopes)).toBe(true);
        expect(result.whnf(scopes).isDefEq(proof, scopes)).toBe(true);
    });

    it("symmetry remains stuck on a neutral equality proof", () => {
        const rightName = new Name("sym_neutral_right"), right = new Variable(rightName, natType);
        const rightScopes = right.addTo(scopes);
        const proofName = new Name("sym_neutral_proof"), proof = new Variable(proofName, eqType(natType, zero, right));
        const proofScopes = proof.addTo(rightScopes);
        const result = applyMany(eq.thm.symmTerm, [natType, zero, right, proof]);
        expect(result.type(proofScopes).isDefEq(eqType(natType, right, zero), proofScopes)).toBe(true);
        expect(result.whnf(proofScopes)).toBeInstanceOf(InductiveRec);
    });

    it("transitivity has the expected type and maps two refl proofs to refl", () => {
        const firstProof = refl(natType, zero), secondProof = refl(natType, zero);
        const result = applyMany(eq.thm.transTerm, [
            natType, zero, zero, zero, firstProof, secondProof
        ]);
        expect(result.type(scopes).isDefEq(eqType(natType, zero, zero), scopes)).toBe(true);
        expect(result.whnf(scopes).isDefEq(firstProof, scopes)).toBe(true);
    });

    it("transitivity remains stuck when the second equality proof is neutral", () => {
        const rightName = new Name("trans_neutral_right"), right = new Variable(rightName, natType), rightScopes = right.addTo(scopes);
        const firstProof = refl(natType, zero);
        const proofName = new Name("trans_neutral_proof");
        const secondProof = new Variable(proofName, eqType(natType, zero, right));
        const proofScopes = secondProof.addTo(rightScopes);
        const result = applyMany(eq.thm.transTerm, [
            natType, zero, zero, right, firstProof, secondProof
        ]);
        expect(result.type(proofScopes).isDefEq(eqType(natType, zero, right), proofScopes)).toBe(true);
        expect(result.whnf(proofScopes)).toBeInstanceOf(InductiveRec);
    });

    it("transitivity returns its first proof when the second proof is reflexivity", () => {
        const middleName = new Name("trans_refl_middle");
        const middle = new Variable(middleName, natType), middleScopes = middle.addTo(scopes);
        const firstProofName = new Name("trans_refl_first_proof");
        const firstProof = new Variable(firstProofName, eqType(natType, zero, middle));
        const firstProofScopes = firstProof.addTo(middleScopes);
        const secondProof = refl(natType, middle);
        const result = applyMany(eq.thm.transTerm, [
            natType, zero, middle, middle, firstProof, secondProof
        ]);
        expect(result.type(firstProofScopes).isDefEq(eqType(natType, zero, middle), firstProofScopes)).toBe(true);
        expect(result.whnf(firstProofScopes).isDefEq(firstProof, firstProofScopes)).toBe(true);
    });
});
