import { InductiveRec, InductiveRecExpr } from "../inductive/recursor.js";
import { CallExpr, Expression, IdExpr, PiExpr } from "../kernel/expression.js";
import { emptyScopes, Name } from "../kernel/term.js";
import { installBinaryTree, treeDefinition, treeLeafCons, treeNodeCons } from "../prelude/binaryTree.js";
import { boolDefinition, falseCons, installBool, trueCons } from "../prelude/bool.js";
import { installList } from "../prelude/list.js";
import { installNat, natDefinition, natType, succCons, successor, zero, zeroCons } from "../prelude/nat.js";
import { installOption, noneCons, optionDefinition, someCons } from "../prelude/option.js";
import { installPair } from "../prelude/pair.js";
import { headCons, nilCons, vecDefinition } from "../prelude/vec.js";
import { expectThrows, test } from "./helpers.js";

const scopes = emptyScopes();
const boolInfo = installBool(scopes);
const natInfo = installNat(boolInfo.scopes);
const optionInfo = installOption(natInfo.scopes);
const optionScopes = optionInfo.scopes;
const installedVec = vecDefinition.install(optionScopes);
const vecScopes = installedVec.scopes;
const vecNilExpr = new CallExpr(new IdExpr(nilCons.name), new IdExpr(natDefinition.name));
const vecConsExpr = new CallExpr(
    new CallExpr(
        new CallExpr(
            new CallExpr(new IdExpr(headCons.name), new IdExpr(natDefinition.name)),
            new IdExpr(zeroCons.name)
        ),
        new IdExpr(zeroCons.name)
    ),
    vecNilExpr
);
const treeInfo = installBinaryTree(vecScopes);
const preludeListInfo = installList(treeInfo.scopes);

// oh no, binary trees
test("constructing a binary tree works", () => {
    const _ = new CallExpr(
        new CallExpr(new IdExpr(treeNodeCons.name), new IdExpr(treeLeafCons.name)),
        new CallExpr(
            new CallExpr(new IdExpr(treeNodeCons.name), new IdExpr(treeLeafCons.name)),
            new IdExpr(treeLeafCons.name)
        )
    ).check(treeInfo.scopes);
    return true;
});
test("recursive occurrence analyzer identifies both direct recursive fields", () =>
    treeDefinition.analyzeRecursiveOccurrences(treeNodeCons, [], treeInfo.scopes)
        .filter(occurrence => occurrence.plan.kind == "recursive")
        .map(occurrence => occurrence.index)
        .join(",") == "0,1"
);

// induction!
const natExprIHName = new Name("predecessorIH");
const natRecExpression = new InductiveRecExpr(
    natDefinition,
    new PiExpr(
        new Name("natExprValue"),
        new IdExpr(natDefinition.name),
        new IdExpr(natDefinition.name)
    ),
    new Map<symbol, Expression>([
        [zeroCons.name.id, new IdExpr(zeroCons.name)],
        [succCons.name.id, new PiExpr(
            new Name("predecessor"),
            new PiExpr(
                natExprIHName,
                new CallExpr(new IdExpr(succCons.name), new IdExpr(natExprIHName))
            )
        )]
    ]),
    new CallExpr(new IdExpr(succCons.name), new IdExpr(zeroCons.name))
);
const checkedNatRecExpression = natRecExpression.check(natInfo.scopes);

test("InductiveRecExpr checks Nat branches and infers their binder types", () =>
    checkedNatRecExpression instanceof InductiveRec &&
    checkedNatRecExpression.type(natInfo.scopes).isDefEq(natType, natInfo.scopes)
);
test("InductiveRecExpr reduces the checked Nat eliminator", () =>
    checkedNatRecExpression.whnf(natInfo.scopes).isDefEq(successor(zero), natInfo.scopes)
);

const checkedBoolRecExpression = new InductiveRecExpr(
    boolDefinition,
    new PiExpr(new Name("boolExprValue"), new IdExpr(boolDefinition.name), new IdExpr(natDefinition.name)),
    new Map<symbol, Expression>([
        [falseCons.name.id, new IdExpr(zeroCons.name)],
        [trueCons.name.id, new CallExpr(new IdExpr(succCons.name), new IdExpr(zeroCons.name))]
    ]),
    new IdExpr(trueCons.name)
).check(natInfo.scopes);
test("InductiveRecExpr handles non-recursive Bool constructors", () =>
    checkedBoolRecExpression.whnf(natInfo.scopes).isDefEq(successor(zero), natInfo.scopes)
);

const optionTypeExpression = new CallExpr(
    new IdExpr(optionDefinition.name), new IdExpr(natDefinition.name)
);
const checkedOptionRecExpression = new InductiveRecExpr(
    optionDefinition,
    new PiExpr(new Name("optionExprValue"), optionTypeExpression, new IdExpr(natDefinition.name)),
    new Map<symbol, Expression>([
        [noneCons.name.id, new IdExpr(zeroCons.name)],
        [someCons.name.id, new PiExpr(new Name("someValue"), new IdExpr(zeroCons.name))]
    ]),
    new CallExpr(
        new CallExpr(new IdExpr(someCons.name), new IdExpr(natDefinition.name)),
        new IdExpr(zeroCons.name)
    )
).check(optionScopes);
test("InductiveRecExpr infers parameters from a parameterized target", () =>
    checkedOptionRecExpression instanceof InductiveRec &&
    checkedOptionRecExpression.parameters.length == 1 &&
    checkedOptionRecExpression.parameters[0]!.isDefEq(natType, optionScopes)
);
test("InductiveRecExpr checks the Option branch telescope", () =>
    checkedOptionRecExpression.type(optionScopes).isDefEq(natType, optionScopes)
);

const leftIH = new Name("leftIH"), rightIH = new Name("rightIH");
const checkedTreeRecExpression = new InductiveRecExpr(
    treeDefinition,
    new PiExpr(new Name("treeExprValue"), new IdExpr(treeDefinition.name), new IdExpr(natDefinition.name)),
    new Map<symbol, Expression>([
        [treeLeafCons.name.id, new IdExpr(zeroCons.name)],
        [treeNodeCons.name.id, new PiExpr(new Name("left"), new PiExpr(
                new Name("right"), new PiExpr(
                    leftIH, new PiExpr(
                        rightIH,
                        new CallExpr(new IdExpr(succCons.name), new IdExpr(rightIH))
                    )
                )
            )
        )]
    ]),
    new CallExpr(
        new CallExpr(new IdExpr(treeNodeCons.name), new IdExpr(treeLeafCons.name)),
        new IdExpr(treeLeafCons.name)
    )
).check(treeInfo.scopes);
test("InductiveRecExpr derives branch types with multiple induction hypotheses", () =>
    checkedTreeRecExpression.type(treeInfo.scopes).isDefEq(natType, treeInfo.scopes)
);
test("InductiveRecExpr supplies both binary-tree induction hypotheses", () =>
    checkedTreeRecExpression.whnf(treeInfo.scopes).isDefEq(successor(zero), treeInfo.scopes)
);

const vecExprMotiveIndexName = new Name("vecExprLength");
const vecTypeAtExprLength = new CallExpr(
    new CallExpr(new IdExpr(vecDefinition.name), new IdExpr(natDefinition.name)),
    new IdExpr(vecExprMotiveIndexName)
);
const checkedVecRecExpression = new InductiveRecExpr(
    vecDefinition,
    new PiExpr(
        vecExprMotiveIndexName,
        new IdExpr(natDefinition.name),
        new PiExpr(new Name("vecExprValue"), vecTypeAtExprLength, new IdExpr(natDefinition.name))
    ),
    new Map<symbol, Expression>([
        [nilCons.name.id, new IdExpr(zeroCons.name)],
        [headCons.name.id, new PiExpr(
            new Name("length"), new PiExpr(
                new Name("head"), new PiExpr(
                    new Name("tail"), new PiExpr(new Name("tailIH"), new IdExpr(zeroCons.name))
                )
            )
        )]
    ]),
    vecConsExpr
).check(vecScopes);
test("InductiveRecExpr derives indexed Vec branch types from declarations", () =>
    checkedVecRecExpression.type(vecScopes).isDefEq(natType, vecScopes)
);
test("InductiveRecExpr reduces indexed Vec using its recursive tail", () =>
    checkedVecRecExpression.whnf(vecScopes).isDefEq(zero, vecScopes)
);

expectThrows("InductiveRecExpr rejects a missing branch", () => new InductiveRecExpr(
    natDefinition,
    new PiExpr(new Name("n"), new IdExpr(natDefinition.name), new IdExpr(natDefinition.name)),
    new Map<symbol, Expression>([[zeroCons.name.id, new IdExpr(zeroCons.name)]]),
    new IdExpr(zeroCons.name)
).check(natInfo.scopes));
expectThrows("InductiveRecExpr rejects a branch with the wrong type", () => new InductiveRecExpr(
    natDefinition,
    new PiExpr(new Name("n"), new IdExpr(natDefinition.name), new IdExpr(natDefinition.name)),
    new Map<symbol, Expression>([
        [zeroCons.name.id, new IdExpr(trueCons.name)],
        [succCons.name.id, new PiExpr(new Name("n"), new PiExpr(new Name("ih"), new IdExpr(zeroCons.name)))]
    ]),
    new IdExpr(zeroCons.name)
).check(natInfo.scopes));
expectThrows("InductiveRecExpr rejects an incorrect variable", () => new InductiveRecExpr(
    natDefinition,
    new PiExpr(new Name("n"), new IdExpr(natDefinition.name), new IdExpr(natDefinition.name)),
    new Map<symbol, Expression>([
        [zeroCons.name.id, new IdExpr(zeroCons.name)],
        [succCons.name.id, new PiExpr(new Name("n"), new PiExpr(new Name("ih"), new IdExpr(zeroCons.name)))]
    ]),
    new IdExpr(trueCons.name)
).check(natInfo.scopes));
