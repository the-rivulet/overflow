import { ConstructorDefinition, Inductive, InductiveDefinition, InductiveTypeValue, scopedValue } from "../inductive/inductive.js";
import { InductiveRec } from "../inductive/recursor.js";
import { Call, emptyScopes, Name, Pi, PiType, Scopes, Term, TypeClosure, Universe, Variable } from "../kernel/term.js";
import { installBinaryTree, treeDefinition } from "../prelude/binaryTree.js";
import { installBool } from "../prelude/bool.js";
import { installList, listCons, listConsCons, listDefinition, listNil, listNilCons, listType } from "../prelude/list.js";
import { installNat, natDefinition, natType, succCons, successor, zero } from "../prelude/nat.js";
import { installOption, optionDefinition } from "../prelude/option.js";
import { installPair, pair, pairCons, pairDefinition, pairType } from "../prelude/pair.js";
import { vecDefinition } from "../prelude/vec.js";
import { test } from "./helpers.js";

const scopes = emptyScopes();

const boolInfo = installBool(scopes);
const natInfo = installNat(boolInfo.scopes);
const optionInfo = installOption(natInfo.scopes);
const installedVec = vecDefinition.install(optionInfo.scopes);
const vecScopes = installedVec.scopes;
const treeInfo = installBinaryTree(vecScopes);
const preludeListInfo = installList(treeInfo.scopes);
const preludePairInfo = installPair(preludeListInfo.scopes);

// "positivity checking"
// weird name, but it's important!
function constantPiTypeForPositivity(binder: Name, domain: Term, codomain: Term, capturedScopes: Scopes) {
    return new PiType(binder, domain, new TypeClosure(binder, domain, _ => codomain, capturedScopes, codomain));
}
test("positivity checker accepts direct recursive Nat, Vec, and Tree fields", () => {
    natDefinition.validatePositivity(natInfo.scopes);
    vecDefinition.validatePositivity(vecScopes);
    treeDefinition.validatePositivity(treeInfo.scopes);
    return true;
});
let negativeDefinition!: InductiveDefinition;
negativeDefinition = new InductiveDefinition(
    new Name("Negative"), 0, [], [], [{
        name: new Name("negative"),
        fields: [{
            binder: new Name("handler"),
            type: fieldScopes => constantPiTypeForPositivity(
                new Name("negativeInput"),
                new InductiveTypeValue(negativeDefinition, [], []),
                natType,
                fieldScopes
            )
        }]
    }]
);
test("positivity checker rejects recursive occurrences in function domains", () => {
    try {
        negativeDefinition.install(treeInfo.scopes);
        return false;
    } catch(error) {
        return error instanceof Error && error.message.includes("negative position");
    }
});

let nestedPositiveDefinition!: InductiveDefinition;
nestedPositiveDefinition = new InductiveDefinition(
    new Name("NestedPositive"), 0, [], [], [{
        name: new Name("nestedPositive"),
        fields: [{
            binder: new Name("nested"),
            type: _ => new InductiveTypeValue(
                optionDefinition,
                [new InductiveTypeValue(nestedPositiveDefinition, [], [])],
                []
            )
        }]
    }]
);

const nonUniformParameter = new Name("UniformA");
let nonUniformDefinition!: InductiveDefinition;
nonUniformDefinition = new InductiveDefinition(
    new Name("NonUniform"), 0,
    [{binder: nonUniformParameter, type: _ => new Universe(0)}],
    [],
    [{
        name: new Name("nonUniform"),
        fields: [{
            binder: new Name("recursive"),
            type: _ => new InductiveTypeValue(nonUniformDefinition, [natType], [])
        }]
    }]
);
test("positivity checker rejects non-uniform recursive parameters", () => {
    try {
        nonUniformDefinition.install(treeInfo.scopes);
        return false;
    } catch(error) {
        return error instanceof Error && error.message.includes("Non-uniform recursive parameters");
    }
});

const functionFieldDefinition = new InductiveDefinition(
    new Name("FunctionField"), 0, [], [], [{
        name: new Name("functionField"),
        fields: [{
            binder: new Name("handler"),
            type: fieldScopes => constantPiTypeForPositivity(new Name("input"), natType, natType, fieldScopes)
        }]
    }]
);
test("positivity checker permits non-recursive function fields", () => {
    functionFieldDefinition.install(treeInfo.scopes);
    return true;
});

test("positivity checker accepts nested positive recursion and derives a nested IH", () => {
    const nestedPositiveInfo = nestedPositiveDefinition.install(treeInfo.scopes);
    const occurrences = nestedPositiveDefinition.analyzeRecursiveOccurrences(
        nestedPositiveDefinition.constructors[0]!, [],
        nestedPositiveInfo.scopes
    );
    return occurrences.length == 1 && occurrences[0]!.plan.kind == "nested";
});

// to test nested occurence checks, I'll use "Rose", which is basically a fancier "List"
// where instead of (A, List<A>) it can be (A, SomeContainer<Rose<A>>)
function buildNestedRoseFixture() {
    // Rose<A> = leaf : A -> Rose<A>
    //         | node : A -> List<Rose<A>> -> Rose<A>
    const roseParameter = new Name("RoseA");
    const roseLeafCons: ConstructorDefinition = {
        name: new Name("roseLeaf"),
        fields: [{
            binder: new Name("roseLeafLabel"),
            type: fieldScopes => scopedValue(fieldScopes, roseParameter)
        }]
    };
    const roseNodeCons: ConstructorDefinition = {
        name: new Name("roseNode"),
        fields: [
            {binder: new Name("roseNodeLabel"), type: fieldScopes => scopedValue(fieldScopes, roseParameter)},
            {binder: new Name("roseNodeChildren"), type: fieldScopes => new InductiveTypeValue(
                listDefinition,
                [new InductiveTypeValue(
                    roseDefinition,
                    [scopedValue(fieldScopes, roseParameter)],
                    []
                )],
                []
            )}
        ]
    };
    let roseDefinition!: InductiveDefinition;
    roseDefinition = new InductiveDefinition(
        new Name("Rose"), 0,
        [{binder: roseParameter, type: _ => new Universe(0)}],
        [],
        [roseLeafCons, roseNodeCons]
    );
    // vvv this install will only work if nested positivity checking works
    const roseInfo = roseDefinition.install(preludeListInfo.scopes);
    const roseType = new InductiveTypeValue(roseDefinition, [natType], []);
    const listRoseType = listType(roseType);
    // build some values
    const makeList = (items: Term[]) => {
        let result: Term = listNil(roseType);
        for(let i = items.length - 1; i >= 0; i--) {
            result = listCons(roseType, items[i]!, result);
        }
        return result;
    };
    const makeLeaf = () => new Inductive(roseDefinition, roseLeafCons, [natType], [zero], []);
    const makeNode = (children: Term[]): Term => new Inductive(
        roseDefinition, roseNodeCons, [natType], [zero, makeList(children)], []
    );
    const roseValue = makeNode([makeNode([makeLeaf()]), makeLeaf()]);

    // P : Rose Nat -> Type
    const motiveValueName = new Name("roseMotiveValue");
    const motiveInputName = new Name("roseMotiveInput");
    const natFunctionType = new PiType(motiveInputName, natType, new TypeClosure(
        motiveInputName, natType, _ => natType, roseInfo.scopes, natType
    ));
    const roseMotive = new Pi(
        motiveValueName,
        roseType,
        natFunctionType
    ).evaluateIn(roseInfo.scopes);
    // create the "lifting plan"...
    const parameterScopes = roseDefinition.scopesForParameters([natType], roseInfo.scopes);
    const labelVariable = new Variable(roseNodeCons.fields[0]!.binder, natType);
    const childrenVariable = new Variable(roseNodeCons.fields[1]!.binder, listRoseType);
    const nodeFieldScopes = childrenVariable.addTo(labelVariable.addTo(parameterScopes));
    const occurrences = roseDefinition.analyzeRecursiveOccurrences(
        roseNodeCons,
        [natType],
        roseInfo.scopes,
        [labelVariable, childrenVariable]
    );
    const nestedOccurrence = occurrences[0]!;
    if(nestedOccurrence.plan.kind != "nested") {
        throw new Error("Expected Rose.node children to have a nested occurrence plan");
    }
    const lifting = nestedOccurrence.plan.lifting;
    const allListDefinition = lifting.liftedDefinition;
    const nestedIHType = roseDefinition.occurrenceHypothesisType(
        nestedOccurrence.plan,
        roseMotive,
        childrenVariable,
        nodeFieldScopes
    );
    const predicateValueName = new Name("rosePredicateValue");
    const predicateValue = new Variable(predicateValueName, roseType);
    const rosePredicate = new Pi(
        predicateValueName,
        roseType,
        new Call(roseMotive, predicateValue)
    ).evaluateIn(roseInfo.scopes);

    // build the eliminator for `List`'s recursion family thing
    const valuesName = new Name("allRoseValues");
    const valuesVariable = new Variable(valuesName, listRoseType);
    const evidenceName = new Name("allRoseEvidence");
    const evidenceType = new InductiveTypeValue(
        allListDefinition, [roseType, rosePredicate], [valuesVariable]
    );
    const allListMotive = new Pi(
        valuesName,
        listRoseType,
        new Pi(evidenceName, evidenceType, natFunctionType)
    ).evaluateIn(roseInfo.scopes);

    const allListNilCons = lifting.liftedConstructors.get(listNilCons.name.id)!;
    const allListConsCons = lifting.liftedConstructors.get(listConsCons.name.id)!;
    const headName = new Name("allRoseHead"), headVariable = new Variable(headName, roseType);
    const tailName = new Name("allRoseTail"), tailVariable = new Variable(tailName, listRoseType);
    const headIHName = new Name("allRoseHeadIH");
    const headIHType = new Call(rosePredicate, headVariable);
    const headIHVariable = new Variable(headIHName, headIHType);
    const tailIHName = new Name("allRoseTailIH"), tailIHType = new InductiveTypeValue(
        allListDefinition, [roseType, rosePredicate], [tailVariable]
    );
    const tailRecursorIHName = new Name("allRoseTailRecursorIH");
    const tailRecursorIHVariable = new Variable(tailRecursorIHName, natFunctionType);
    const composeInputName = new Name("allRoseComposeInput");
    const composeInputVariable = new Variable(composeInputName, natType);
    const composeFunctions = new Pi(composeInputName, natType, new Call(
            headIHVariable, new Call(tailRecursorIHVariable, composeInputVariable)
    ));

    // all_cons has fields head, tail, headIH, tailIH, ...
    const allListConsCase = new Pi(headName, roseType, new Pi(
        tailName, listRoseType, new Pi(
            headIHName, headIHType, new Pi(
                tailIHName, tailIHType, new Pi(tailRecursorIHName, natFunctionType, composeFunctions)
            )
        )
    ));
    const allListNilInputName = new Name("allRoseNilInput");
    const allListNilInput = new Variable(allListNilInputName, natType);
    const allListNilCase = new Pi(allListNilInputName, natType, allListNilInput);
    // the Rose.node branch binds the AllList evidence
    const nodeIHName = new Name("roseNodeChildrenIH");
    const nodeIHVariable = new Variable(nodeIHName, nestedIHType);
    const nodeAllListRecursor = new InductiveRec(
        allListDefinition, [roseType, rosePredicate], allListMotive,
        new Map<symbol, Term>([
            [allListNilCons.name.id, allListNilCase],
            [allListConsCons.name.id, allListConsCase]
        ]), nodeIHVariable
    );
    const roseNodeCase = new Pi(
        roseNodeCons.fields[0]!.binder,
        natType,
        new Pi(
            roseNodeCons.fields[1]!.binder,
            listRoseType,
            new Pi(nodeIHName, nestedIHType, nodeAllListRecursor)
        )
    );
    const leafInputName = new Name("roseLeafInput");
    const leafInputVariable = new Variable(leafInputName, natType);
    const successorFunction = scopedValue(roseInfo.scopes, succCons.name);
    const roseLeafCase = new Pi(
        roseLeafCons.fields[0]!.binder, natType,
        new Pi(leafInputName, natType, new Call(successorFunction, leafInputVariable))
    );
    const roseRecursor = new InductiveRec(
        roseDefinition, [natType], roseMotive,
        new Map<symbol, Term>([
            [roseLeafCons.name.id, roseLeafCase],
            [roseNodeCons.name.id, roseNodeCase]
        ]), roseValue
    );
    return {
        listDefinition,
        roseDefinition,
        scopes: roseInfo.scopes,
        roseType,
        allListDefinition,
        natFunctionType,
        nestedIHType,
        nestedPlan: nestedOccurrence.plan,
        roseValue,
        roseRecursor
    };
}
// whew, that was a lot.

test("positivity checker accepts List<Rose<A>> and derives a nested lifting plan", () => {
    const fixture = buildNestedRoseFixture();
    return fixture.nestedPlan.kind == "nested" &&
        fixture.nestedPlan.familyType.definition == fixture.listDefinition &&
        fixture.nestedPlan.lifting.liftedDefinition == fixture.allListDefinition;
});
test("Rose.node receives an indexed AllList induction hypothesis", () => {
    const fixture = buildNestedRoseFixture();
    return fixture.nestedIHType instanceof InductiveTypeValue &&
        fixture.nestedIHType.definition == fixture.allListDefinition &&
        fixture.nestedIHType.indices.length == 1 &&
        fixture.roseRecursor.type(fixture.scopes).isDefEq(fixture.natFunctionType, fixture.scopes);
});
test("nested List/Rose induction hypotheses are constructed and consumed during reduction", () => {
    const fixture = buildNestedRoseFixture();
    const functionResult = fixture.roseRecursor.whnf(fixture.scopes);
    const result = new Call(functionResult, zero).whnf(fixture.scopes);
    return result.isDefEq(successor(successor(zero)), fixture.scopes);
});

/** ok, now for a different `Rose`. this one uses pairs instead of lists.
if `mode` is true, both parameters will be tracked as separate `Rose`s */
function buildNestedPairRoseFixture(mode: boolean) {
    const roseA = new Name(`NestedPairRoseA_${mode}`);
    const leafCons: ConstructorDefinition = {
        name: new Name(`nestedPairRoseLeaf_${mode}`),
        fields: [{
            binder: new Name(`nestedPairRoseLabel_${mode}`),
            type: s => scopedValue(s, roseA)
        }]
    };
    let roseDefinition!: InductiveDefinition; // recursion, oh no...
    const nodeCons: ConstructorDefinition = {
        name: new Name(`nestedPairRoseNode_${mode}`), fields: [{
            binder: new Name(`nestedPairRosePair_${mode}`), type: s => {
                const recursiveRose = new InductiveTypeValue(
                    roseDefinition, [scopedValue(s, roseA)], []
                );
                return pairType(recursiveRose, mode ? recursiveRose : scopedValue(s, roseA));
            }
        }]
    };
    roseDefinition = new InductiveDefinition(
        new Name(`NestedPairRose_${mode}`), 0,
        [{binder: roseA, type: _ => new Universe(0)}],
        [],
        [leafCons, nodeCons]
    );
    const roseInfo = roseDefinition.install(preludePairInfo.scopes);
    const roseType = new InductiveTypeValue(roseDefinition, [natType], []);
    const recursivePairType = pairType(roseType, mode ? roseType : natType);
    const occurrences = roseDefinition.analyzeRecursiveOccurrences(
        nodeCons,
        [natType],
        roseInfo.scopes,
        [new Variable(nodeCons.fields[0]!.binder, recursivePairType)]
    );
    const nestedPlan = occurrences[0]!.plan;
    if(nestedPlan.kind != "nested") throw new Error("Expected nested Pair occurrence in Rose.node");
    return {
        pairDefinition,
        pairCons,
        roseDefinition,
        leafCons,
        nodeCons,
        scopes: roseInfo.scopes,
        roseType,
        pairType: recursivePairType,
        nestedPlan
    };
}
// ok why are these things so long? I have got to find a more efficient way to do this induction

test("nested Pair<Rose, A> can track only the recursive parameter position", () => {
    const fixture = buildNestedPairRoseFixture(false);
    return fixture.nestedPlan.kind == "nested" &&
        fixture.nestedPlan.parameters.length == 1 &&
        fixture.nestedPlan.parameters[0]!.parameterIndex == 0 &&
        fixture.nestedPlan.lifting.trackedParameterIndices.length == 1 &&
        fixture.nestedPlan.lifting.trackedParameterIndices[0] == 0 &&
        fixture.nestedPlan.lifting.liftedDefinition.parameters.length == 3;
});
test("nested Pair<Rose, Rose> can track both parameter positions", () => {
    const fixture = buildNestedPairRoseFixture(true);
    const lifting = fixture.nestedPlan.lifting;
    const liftedPairConstructor = lifting.liftedConstructors.get(fixture.pairCons.name.id)!;
    return fixture.nestedPlan.kind == "nested" &&
        fixture.nestedPlan.parameters.length == 2 &&
        fixture.nestedPlan.parameters[0]!.parameterIndex == 0 &&
        fixture.nestedPlan.parameters[1]!.parameterIndex == 1 &&
        lifting.trackedParameterIndices.length == 2 &&
        lifting.trackedParameterIndices[0] == 0 &&
        lifting.trackedParameterIndices[1] == 1 &&
        lifting.liftedDefinition.parameters.length == 4 &&
        liftedPairConstructor.fields.length == 4;
});
test("nested Pair<Rose, Rose> constructs and consumes both induction hypotheses", () => {
    const fixture = buildNestedPairRoseFixture(true);
    const lifting = fixture.nestedPlan.lifting;
    const allPairDefinition = lifting.liftedDefinition;
    const allPairConstructor = lifting.liftedConstructors.get(fixture.pairCons.name.id)!;
    const functionTypeInputName = new Name("nestedPairFunctionTypeInput");
    const natFunctionType = new PiType(
        functionTypeInputName,
        natType,
        new TypeClosure(functionTypeInputName, natType, _ => natType, fixture.scopes, natType)
    );
    const roseMotiveValueName = new Name("nestedPairRoseMotiveValue");
    const roseMotive = new Pi(
        roseMotiveValueName,
        fixture.roseType,
        natFunctionType
    ).evaluateIn(fixture.scopes);
    const rosePredicateValueName = new Name("nestedPairRosePredicateValue");
    const rosePredicateValue = new Variable(rosePredicateValueName, fixture.roseType);
    const rosePredicate = new Pi(
        rosePredicateValueName,
        fixture.roseType,
        new Call(roseMotive, rosePredicateValue)
    ).evaluateIn(fixture.scopes);
    const allPairParameters = [fixture.roseType, fixture.roseType, rosePredicate, rosePredicate];
    const pairIndexName = new Name("nestedPairMotiveIndex");
    const pairIndex = new Variable(pairIndexName, fixture.pairType);
    const allPairEvidenceName = new Name("nestedPairMotiveEvidence");
    const allPairEvidenceType = new InductiveTypeValue(
        allPairDefinition,
        allPairParameters,
        [pairIndex]
    );
    const allPairMotive = new Pi(
        pairIndexName,
        fixture.pairType,
        new Pi(allPairEvidenceName, allPairEvidenceType, natFunctionType)
    ).evaluateIn(fixture.scopes);
    // extract the fields...
    const firstName = allPairConstructor.fields[0]!.binder;
    const secondName = allPairConstructor.fields[1]!.binder;
    const firstIHName = allPairConstructor.fields[2]!.binder;
    const secondIHName = allPairConstructor.fields[3]!.binder;
    const firstIH = new Variable(firstIHName, natFunctionType);
    const secondIH = new Variable(secondIHName, natFunctionType);
    const pairFunctionInputName = new Name("nestedPairFunctionInput");
    const input = new Variable(pairFunctionInputName, natType);
    const allPairCase = new Pi(firstName, fixture.roseType, new Pi(
            secondName, fixture.roseType, new Pi(
                firstIHName, natFunctionType, new Pi(
                    secondIHName, natFunctionType, new Pi(
                        pairFunctionInputName, natType,
                        new Call(firstIH, new Call(secondIH, input))
                    )
                )
            )
        )
    );
    const allPairRecursor = (evidence: Term) => new InductiveRec(
        allPairDefinition,
        allPairParameters,
        allPairMotive,
        new Map<symbol, Term>([[allPairConstructor.name.id, allPairCase]]),
        evidence
    );
    const nodeFieldName = fixture.nodeCons.fields[0]!.binder;
    const nodeField = new Variable(nodeFieldName, fixture.pairType);
    const nodeFieldScopes = nodeField.addTo(fixture.scopes);
    const nodeIHType = fixture.roseDefinition.occurrenceHypothesisType(
        fixture.nestedPlan,
        roseMotive,
        nodeField,
        nodeFieldScopes
    );
    const nodeIHName = new Name("nestedPairRoseNodeIH");
    const nodeIH = new Variable(nodeIHName, nodeIHType);
    const roseNodeCase = new Pi(
        nodeFieldName,
        fixture.pairType,
        new Pi(nodeIHName, nodeIHType, allPairRecursor(nodeIH))
    );
    const leafLabelName = fixture.leafCons.fields[0]!.binder;
    const leafInputName = new Name("nestedPairLeafInput");
    const leafInput = new Variable(leafInputName, natType);
    const succ = scopedValue(fixture.scopes, succCons.name);
    const roseLeafCase = new Pi(
        leafLabelName,
        natType,
        new Pi(leafInputName, natType, new Call(succ, leafInput))
    );
    
    const makeLeaf = () => new Inductive(
        fixture.roseDefinition,
        fixture.leafCons,
        [natType],
        [zero],
        []
    );
    const pairValue = pair(
        fixture.roseType, fixture.roseType, makeLeaf(), makeLeaf()
    );
    const roseValue = new Inductive(
        fixture.roseDefinition,
        fixture.nodeCons,
        [natType],
        [pairValue],
        []
    );
    const roseRecursor = new InductiveRec(
        fixture.roseDefinition,
        [natType],
        roseMotive,
        new Map<symbol, Term>([
            [fixture.leafCons.name.id, roseLeafCase],
            [fixture.nodeCons.name.id, roseNodeCase]
        ]),
        roseValue
    );
    const functionResult = roseRecursor.whnf(fixture.scopes);
    const applied = new Call(functionResult, zero).whnf(fixture.scopes);
    return applied.isDefEq(successor(successor(zero)), fixture.scopes);
});

test("combined lifting adds one recursive IH for a two-parameter recursive container", () => {
    const biListA = new Name("CombinedBiListA");
    const biListB = new Name("CombinedBiListB");
    const biListNil: ConstructorDefinition = {
        name: new Name("combinedBiListNil"),
        fields: []
    };
    let biListDefinition!: InductiveDefinition;
    const biListCons: ConstructorDefinition = {
        name: new Name("combinedBiListCons"),
        fields: [
            {binder: new Name("combinedBiListHeadA"), type: s => scopedValue(s, biListA)},
            {binder: new Name("combinedBiListHeadB"), type: s => scopedValue(s, biListB)},
            {
                binder: new Name("combinedBiListTail"), type: s => new InductiveTypeValue(
                    biListDefinition,
                    [scopedValue(s, biListA), scopedValue(s, biListB)],
                    []
                )
            }
        ]
    };
    biListDefinition = new InductiveDefinition(
        new Name("CombinedBiList"), 0,
        [{binder: biListA, type: _ => new Universe(0)}, {binder: biListB, type: _ => new Universe(0)}],
        [],
        [biListNil, biListCons]
    );
    const info = biListDefinition.install(treeInfo.scopes);
    const lifting = biListDefinition.deriveParameterLifting([0, 1], info.scopes);
    const liftedCons = lifting.liftedConstructors.get(biListCons.name.id)!;
    const plans = lifting.constructors.get(biListCons.name.id)!;
    return lifting.trackedParameterIndices.length == 2 &&
        plans[0]!.parameterOccurrences.length == 1 &&
        plans[1]!.parameterOccurrences.length == 1 &&
        plans[2]!.recursive &&
        liftedCons.fields.length == 6 &&
        liftedCons.fields[3]!.binder.name.includes("ih_1") &&
        liftedCons.fields[4]!.binder.name.includes("ih_2") &&
        liftedCons.fields[5]!.binder.name.includes("ih");
});
