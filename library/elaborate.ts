import { Elaborator, ElaboratorOptions, ElaboratedModule, InstalledSourceDefinition } from "../parser/elaborator.js";
import { Parser } from "../parser/parser.js";
import { installConstant, Scopes } from "../kernel/term.js";

/** A source module elaborated once and safe to install into multiple scopes. */
export class CompiledLibraryModule {
    constructor(
        public readonly source: string,
        public readonly definitions: ReadonlyMap<string, InstalledSourceDefinition>,
        private readonly compiledScopes: Scopes
    ) {}

    /** Install the compiled definitions without parsing or type-checking them again. */
    install(scopes: Scopes) {
        for(const definition of this.definitions.values()) {
            if(scopes.tc.has(definition.name.id)) {
                throw new Error(`Name ${definition.name.name} is already defined`);
            }
        }

        const roots = new Set<symbol>();
        for(const definition of this.definitions.values()) {
            for(const dependency of definition.type.dependencies) roots.add(dependency);
            for(const dependency of definition.value.dependencies) roots.add(dependency);
        }
        scopes.mc.importSolved(this.compiledScopes.mc, roots);

        let currentScopes = scopes;
        const installedDefinitions = new Map<string, InstalledSourceDefinition>();
        for(const [sourceName, definition] of this.definitions) {
            currentScopes = installConstant(
                currentScopes,
                definition.name,
                definition.type,
                definition.value
            ).scopes;
            installedDefinitions.set(sourceName, definition);
        }
        return {scopes: currentScopes, definitions: installedDefinitions};
    }
}

/** Parse and elaborate a library source module exactly once. The resulting module can
 * subsequently be installed into fresh scopes while preserving fresh MetaContexts. */
export function compileLibraryModule(
    source: string,
    scopes: Scopes,
    options: ElaboratorOptions = {}
): CompiledLibraryModule {
    const syntax = new Parser(source).parseFile();
    const elaborator = new Elaborator(scopes, options);
    const module: ElaboratedModule = elaborator.elaborateModule(syntax);
    const unresolvedHoles = module.holes.filter(hole =>
        module.scopes.mc.findUnsolvedMetavariables([hole.metavariable]).length > 0
    );
    if(unresolvedHoles.length) {
        throw new Error(`Library module contains ${unresolvedHoles.length} unresolved source hole(s)`);
    }
    if(module.inductives.size) {
        throw new Error("Compiled source-library modules currently support definitions, not inductive declarations");
    }
    return new CompiledLibraryModule(source, module.definitions, module.scopes);
}

export function requiredDefinition(module: ReturnType<CompiledLibraryModule["install"]>, sourceName: string) {
    const definition = module.definitions.get(sourceName);
    if(definition == undefined) {
        throw new Error(`Library module did not define "${sourceName}"`);
    }
    return definition;
}