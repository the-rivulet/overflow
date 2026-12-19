import { Scopes } from "./term.js";

export type Installer = (scopes: Scopes) => { scopes: Scopes };

type InstallerExports<I> = I extends (...args: never[]) => infer Result
    ? Result extends { scopes: Scopes } ? Omit<Result, "scopes"> : never
    : never;

export type InstallationResults<I extends Record<string, Installer>> =
    { scopes: Scopes; } & { [K in keyof I]: InstallerExports<I[K]>; };

/** install several functions at once */
export function installAll<const I extends Record<string, Installer>>(
    initialScopes: Scopes,
    installers: I
): InstallationResults<I> {
    let scopes = initialScopes;
    const results: Record<string, object> = {};
    for (const [name, installer] of Object.entries(installers) as [string, Installer][]) {
        const result = installer(scopes);
        scopes = result.scopes;
        const { scopes: _installedScopes, ...exports } = result;
        results[name] = exports;
    }
    return { scopes, ...results } as InstallationResults<I>;
}