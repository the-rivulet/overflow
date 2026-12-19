import { expect, it } from "vitest";
import { Name, Scopes, Term, Variable } from "../kernel/term.js";

export function test(description: string, condition: () => boolean) {
    it(description, () => expect(condition()).toBe(true));
}

export function expectThrows(description: string, action: () => unknown) {
    it(description, () => expect(action).toThrow(Error));
}

export function testDefEq(
    description: string,
    makeCase: () => [Term, Term, Scopes, boolean]
) {
    it(description, () => {
        const [left, right, scopes, expected] = makeCase();
        expect(left.isDefEq(right, scopes)).toBe(expected);
        expect(right.isDefEq(left, scopes)).toBe(expected);
    });
}

export function bindNew(baseScopes: Scopes, name: Name, declaredType: Term) {
    const variable = new Variable(name, declaredType);
    return {variable, scopes: {
        ...baseScopes,
        tc: baseScopes.tc.extend(name.id, declaredType),
        vc: baseScopes.vc.extend(name.id, variable)
    }};
}
