import { InstalledSourceDefinition } from "../parser/elaborator.js";
import { installAll, Installer } from "../kernel/install.js";
import { emptyScopes, installConstant, Name, Scopes } from "../kernel/term.js";
import { CompiledLibraryModule, compileLibraryModule } from "./elaborate.js";

export interface LibraryExport {
    /** name used by the definition in the source file. */
    sourceName: string;
    /** stable kernel name to use for this definition. */
    name: Name;
}

type LibraryExportMap = Record<string, LibraryExport>;
export type InstalledLibraryExports<T extends LibraryExportMap> = {
    [K in keyof T]: InstalledSourceDefinition;
};

export interface LibraryBootstrap {
    installers: Record<string, Installer>;
    globals: Readonly<Record<string, Name>>;
    operators?: Readonly<Record<string, Name>>;
}
export interface LibraryImport {
    module: SourceLibraryModule<any, any>;
    export: string;
    sourceName?: string;
    name?: Name;
    dependencies?: unknown;
}
export interface SourceLibraryModuleOptions<TDependencies, TExports extends LibraryExportMap> {
    source: string;
    exports: TExports;
    bootstrap: LibraryBootstrap;
    imports?: (dependencies: TDependencies) => readonly LibraryImport[];
}

type CachedCompilation = {
    fingerprint: readonly unknown[];
    module: CompiledLibraryModule;
};
type ResolvedImport = {
    spec: LibraryImport;
    sourceName: string;
    name: Name;
    export: LibraryExport;
};
type InstalledModule<TExports extends LibraryExportMap> = {
    scopes: Scopes;
    exports: InstalledLibraryExports<TExports>;
};

export class SourceLibraryModule<TDependencies, TExports extends LibraryExportMap> {
    readonly compiled: CachedCompilation[] = [];

    constructor(public readonly options: SourceLibraryModuleOptions<TDependencies, TExports>) {
        const sourceNames = new Set<string>();
        for(const [exportKey, descriptor] of Object.entries(options.exports)) {
            if(sourceNames.has(descriptor.sourceName)) {
                throw new Error(`Library export "${exportKey}" repeats source definition "${descriptor.sourceName}"`);
            }
            sourceNames.add(descriptor.sourceName);
        }
    }
    install(scopes: Scopes, dependencies: TDependencies): InstalledModule<TExports> {
        return this.installInternal(scopes, dependencies, false);
    }
    installForImport(scopes: Scopes, dependencies: unknown): InstalledModule<TExports> {
        return this.installInternal(scopes, dependencies as TDependencies, true);
    }
    compilationFingerprint(dependencies: unknown, ancestors = new Set<SourceLibraryModule<any, any>>()): readonly unknown[] {
        const typedDependencies = dependencies as TDependencies;
        if(ancestors.has(this)) {
            throw new Error("Cyclic source-library imports are not supported");
        }
        const nextAncestors = new Set(ancestors);
        nextAncestors.add(this);

        const ownNames = Object.values(this.options.bootstrap.globals).map(name => name.id);
        const imports = this.resolveImports(typedDependencies).map(({spec, sourceName, name}) => [
            spec.module,
            spec.export,
            sourceName,
            name.id,
            spec.module.compilationFingerprint(spec.dependencies, nextAncestors)
        ]);
        return [this, ownNames, imports];
    }
    requiredInstalledNames(
        dependencies: unknown,
        ancestors = new Set<SourceLibraryModule<any, any>>()
    ): readonly Name[] {
        const typedDependencies = dependencies as TDependencies;
        if(ancestors.has(this)) {
            throw new Error("Cyclic source-library imports are not supported");
        }
        const nextAncestors = new Set(ancestors);
        nextAncestors.add(this);
        const names = Object.values(this.options.bootstrap.globals);
        for(const {spec, name} of this.resolveImports(typedDependencies)) {
            names.push(name);
            // A provider installation installs all of its declared exports, so the
            // corresponding target installation must have those names as well.
            names.push(...spec.module.exportedNames());
            names.push(...spec.module.requiredInstalledNames(spec.dependencies, nextAncestors));
        }
        return uniqueNames(names);
    }
    resolveImports(dependencies: TDependencies): ResolvedImport[] {
        const imports = this.options.imports?.(dependencies) ?? [];
        return imports.map(spec => {
            const descriptor = spec.module.exportDescriptor(spec.export);
            return {
                spec,
                sourceName: spec.sourceName ?? descriptor.sourceName,
                name: spec.name ?? descriptor.name,
                export: descriptor
            };
        });
    }
    exportedNames(): Name[] {
        return Object.values(this.options.exports).map(descriptor => descriptor.name);
    }
    exportDescriptor(exportKey: string): LibraryExport {
        const descriptor = this.options.exports[exportKey];
        if(descriptor == undefined) {
            throw new Error(`Source library does not export "${exportKey}"`);
        }
        return descriptor;
    }
    installInternal(
        scopes: Scopes,
        dependencies: TDependencies,
        reuseExistingExports: boolean
    ): InstalledModule<TExports> {
        const requiredNames = this.requiredInstalledNames(dependencies);
        for(const name of requiredNames) {
            if(!scopes.tc.has(name.id)) {
                throw new Error(`Cannot install library module: required dependency "${name.name}" is missing`);
            }
        }

        const exportEntries = Object.entries(this.options.exports);
        const existingExports = exportEntries.filter(([, descriptor]) => scopes.tc.has(descriptor.name.id));
        if(existingExports.length) {
            if(!reuseExistingExports || existingExports.length !== exportEntries.length) {
                const [exportKey, descriptor] = existingExports[0]!;
                throw new Error(`Name ${descriptor.name.name} for export "${exportKey}" is already defined`);
            }
            const exports = {} as InstalledLibraryExports<TExports>;
            for(const [exportKey, descriptor] of exportEntries) {
                const type = scopes.tc.get(descriptor.name.id);
                const value = scopes.vc.getDefinition(descriptor.name.id);
                if(type == undefined || value == undefined) {
                    throw new Error(`Imported export "${exportKey}" is missing its installed type or definition`);
                }
                (exports as Record<string, InstalledSourceDefinition>)[exportKey] = {
                    sourceName: descriptor.sourceName,
                    name: descriptor.name,
                    type,
                    value
                };
            }
            return {scopes, exports};
        }

        const fingerprint = this.compilationFingerprint(dependencies);
        let cached = this.compiled.find(entry => sameFingerprint(entry.fingerprint, fingerprint));
        if(cached == undefined) {
            const environment = installAll(emptyScopes(), this.options.bootstrap.installers);
            let compileScopes = environment.scopes;
            const globals = new Map(Object.entries(this.options.bootstrap.globals));
            const operators = new Map(Object.entries(this.options.bootstrap.operators ?? {}));
            const importedProviders: {
                module: SourceLibraryModule<any, any>;
                fingerprint: readonly unknown[];
                result: {scopes: Scopes; exports: Record<string, InstalledSourceDefinition>};
            }[] = [];

            for(const resolved of this.resolveImports(dependencies)) {
                const providerFingerprint = resolved.spec.module.compilationFingerprint(resolved.spec.dependencies);
                let provider = importedProviders.find(entry =>
                    entry.module == resolved.spec.module && sameFingerprint(entry.fingerprint, providerFingerprint)
                );
                if(provider == undefined) {
                    const result = resolved.spec.module.installForImport(compileScopes, resolved.spec.dependencies);
                    compileScopes = result.scopes;
                    provider = {
                        module: resolved.spec.module,
                        fingerprint: providerFingerprint,
                        result: result as {scopes: Scopes; exports: Record<string, InstalledSourceDefinition>}
                    };
                    importedProviders.push(provider);
                }
                const definition = provider.result.exports[resolved.spec.export];
                if(definition == undefined) {
                    throw new Error(`Imported library does not provide export "${resolved.spec.export}"`);
                }
                if(definition.name.id !== resolved.name.id) {
                    compileScopes = installConstant(
                        compileScopes,
                        resolved.name,
                        definition.type,
                        definition.value
                    ).scopes;
                }
                const existingGlobal = globals.get(resolved.sourceName);
                if(existingGlobal != undefined && existingGlobal.id !== resolved.name.id) {
                    throw new Error(`Imported source name "${resolved.sourceName}" is already mapped to another definition`);
                }
                globals.set(resolved.sourceName, resolved.name);
            }
            const definitionNames = new Map<string, Name>();
            for(const descriptor of Object.values(this.options.exports)) {
                definitionNames.set(descriptor.sourceName, descriptor.name);
            }
            const module = compileLibraryModule(
                this.options.source,
                compileScopes,
                {globals, operators, definitionNames}
            );
            for(const [exportKey, descriptor] of Object.entries(this.options.exports)) {
                const definition = module.definitions.get(descriptor.sourceName);
                if(definition == undefined) {
                    throw new Error(`Library module did not define export "${exportKey}" (${descriptor.sourceName})`);
                }
                if(definition.name.id !== descriptor.name.id) {
                    throw new Error(`Library export "${exportKey}" was compiled with an unexpected kernel name`);
                }
            }
            cached = {fingerprint, module};
            this.compiled.push(cached);
        }

        const installation = cached.module.install(scopes);
        const exports = {} as InstalledLibraryExports<TExports>;
        for(const [exportKey, descriptor] of Object.entries(this.options.exports)) {
            const definition = installation.definitions.get(descriptor.sourceName);
            if(definition == undefined) {
                throw new Error(`Compiled library did not install export "${exportKey}"`);
            }
            (exports as Record<string, InstalledSourceDefinition>)[exportKey] = definition;
        }

        return {scopes: installation.scopes, exports};
    }
}

function uniqueNames(names: readonly Name[]): Name[] {
    const seen = new Set<symbol>();
    return names.filter(name => {
        if(seen.has(name.id)) return false;
        seen.add(name.id);
        return true;
    });
}

function sameFingerprint(left: readonly unknown[], right: readonly unknown[]): boolean {
    return left.length == right.length && left.every((value, index) => {
        const other = right[index];
        if(Array.isArray(value) && Array.isArray(other)) return sameFingerprint(value, other);
        return Object.is(value, other);
    });
}
