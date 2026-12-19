import { ConstructorDefinition, InductiveDefinition } from "../inductive/inductive.js";
import { CallExpr, Expression, IdExpr, LetExpr, PiExpr, PiTypeExpr, UniverseExpr } from "../kernel/expression.js";
import { Name, Scopes, Term, Universe, Variable } from "../kernel/term.js";
import { Binder, CallS, ConstructorS, DefinitionS, GroupS, InductiveS, InfixS, LetS, ModuleS, NameS, PiS, PiTypeS, Span, Syntax, UniverseS } from "./parser.js";

type Names = ReadonlyMap<string, Name>;
/** install additional names and operations */
export interface ElaboratorOptions {
    globals?: Names;
    operators?: Names;
}

/** turns out it's more convenient not to write out the line and column everywhere */
export class ElaborationError extends Error {
    constructor(message: string, span?: Span) {
        super(span ? `${message} at ${span.start.line}:${span.start.column}` : message);
        this.name = "ElaborationError";
    }
}

export interface InstalledSourceDefinition {
    sourceName: string;
    name: Name;
    type: Term;
    value: Term;
}
export interface InstalledSourceInductive {
    sourceName: string;
    name: Name;
    definition: InductiveDefinition;
    type: Term;
    value: Term;
    constructors: ReadonlyMap<string, InstalledSourceDefinition>;
}
export interface ElaboratedModule {
    scopes: Scopes;
    definitions: ReadonlyMap<string, InstalledSourceDefinition>;
    inductives: ReadonlyMap<string, InstalledSourceInductive>;
}
export type InductiveFieldDefinition = {
    binder: Name;
    type: (scopes: Scopes) => Term;
    implicit?: boolean;
};

/** turns `Syntax` into `Expression`s! */
export class Elaborator {
    globals: Map<string, Name>;
    operators: Names;
    constructor(public currentScopes: Scopes, options: ElaboratorOptions = {}) {
        this.globals = new Map(options.globals);
        this.operators = options.operators ?? new Map();
    }
    /** a copy of the currently known global names */
    get globalNames(): Names{
        return new Map(this.globals);
    }
    /** register a new definition (it should hopefully be already installed) */
    registerGlobal(sourceName: string, name: Name) {
        if(this.globals.has(sourceName)) {
            throw new ElaborationError(`Global name "${sourceName}" is already registered`);
        } else if(!this.currentScopes.tc.has(name.id)) {
            throw new ElaborationError(`Cannot register "${sourceName}" as "${name.name}" which is not defined`);
        }
        this.globals.set(sourceName, name);
    }
    /** `elaborate` and install a module */
    elaborateModule(module: ModuleS): ElaboratedModule {
        const definitions = new Map<string, InstalledSourceDefinition>();
        const inductives = new Map<string, InstalledSourceInductive>();
        for(const declaration of module.decls) {
            if(declaration instanceof InductiveS) {
                const inductive = this.elaborateInductive(declaration);
                inductives.set(inductive.sourceName, inductive);
            } else {
                const definition = this.elaborateDefinition(declaration);
                definitions.set(definition.sourceName, definition);
            }
        }
        return {scopes: this.currentScopes, definitions, inductives};
    }
    elaborate(syntax: Syntax, locals: Names = new Map()): Expression {
        try {
            if(syntax instanceof NameS) {
                const name = locals.get(syntax.name) ?? this.globals.get(syntax.name);
                if(name == undefined) throw new ElaborationError(`Unknown name "${syntax.name}"`, syntax.span);
                return new IdExpr(name);
            } else if(syntax instanceof UniverseS) {
                return new UniverseExpr(syntax.level);
            } else if(syntax instanceof CallS) {
                return new CallExpr(
                    this.elaborate(syntax.func, locals),
                    this.elaborate(syntax.arg, locals)
                );
            } else if(syntax instanceof PiS) {
                return this.elaborateLambda(syntax.binder, syntax.body, locals);
            } else if(syntax instanceof PiTypeS) {
                return this.elaboratePiType(syntax, locals);
            } else if(syntax instanceof LetS) {
                return this.elaborateLet(syntax, locals);
            } else if(syntax instanceof InfixS) {
                return this.elaborateInfix(syntax, locals);
            } else if(syntax instanceof GroupS) {
                return this.elaborate(syntax.expr, locals);
            } else if(
                syntax instanceof DefinitionS ||
                syntax instanceof InductiveS ||
                syntax instanceof ModuleS
            ) {
                throw new ElaborationError("A declaration cannot be used as an expression", syntax.span);
            } else throw new ElaborationError(`Unsupported syntax node "${syntax.constructor.name}"`, syntax.span);
        } catch(error) {
            if(error instanceof ElaborationError) throw error;
            else throw new ElaborationError(
                error instanceof Error ? error.message : String(error),
                syntax.span
            );
        }
    }
    elaborateLambda(binder: Binder, body: Syntax, locals: Names) {
        const name = new Name(binder.name);
        const innerLocals = this.extendLocals(locals, binder.name, name);
        const bodyExpression = this.elaborate(body, innerLocals);
        if(binder.annotation != undefined) {
            const annotation = this.elaborate(binder.annotation, locals);
            return new PiExpr(name, annotation, bodyExpression, binder.implicit);
        } else return new PiExpr( name, bodyExpression, binder.implicit);
    }
    elaboratePiType(syntax: PiTypeS, locals: Names) {
        const domain = this.elaborate(syntax.domain, locals);
        const sourceBinder = syntax.binder;
        const name = new Name(sourceBinder?.name ?? "_arg");
        const innerLocals = sourceBinder == undefined
            ? locals
            : this.extendLocals(locals, sourceBinder.name, name);
        const codomain = this.elaborate(syntax.codomain, innerLocals);
        return new PiTypeExpr(name, domain, codomain, syntax.implicit);
    }
    elaborateLet(syntax: LetS, locals: Names) {
        const value = this.elaborate(syntax.value, locals);
        const annotation = syntax.annotation == undefined
            ? undefined
            : this.elaborate(syntax.annotation, locals);
        const name = new Name(syntax.binder);
        const innerLocals = this.extendLocals(locals, syntax.binder, name);
        const body = this.elaborate(syntax.then, innerLocals);
        return new LetExpr(name, annotation, value, body);
    }
    elaborateInfix(syntax: InfixS, locals: Names) {
        const configured = this.operators.get(syntax.operator);
        const operatorName = configured ?? this.globals.get(syntax.operator);
        if(operatorName == undefined) {
            throw new ElaborationError(
                `No global binding configured for operator "${syntax.operator}"`,
                syntax.span
            );
        }
        return CallExpr.all(
            new IdExpr(operatorName),
            this.elaborate(syntax.left, locals),
            this.elaborate(syntax.right, locals)
        );
    }
    elaborateInductive(declaration: InductiveS): InstalledSourceInductive {
        if(this.globals.has(declaration.name)) {
            throw new ElaborationError(
                `Global name "${declaration.name}" is already registered`,
                declaration.span
            );
        }
        const constructorSourceNames = new Set<string>();
        for (const constructor of declaration.constructors) {
            if(constructor.name == declaration.name) {
                throw new ElaborationError(
                    `Constructor "${constructor.name}" cannot have the same name as its inductive family`,
                    constructor.span
                );
            }
            if(constructorSourceNames.has(constructor.name)) {
                throw new ElaborationError(
                    `Duplicate constructor name "${constructor.name}" in "${declaration.name}"`,
                    constructor.span
                );
            }
            if(this.globals.has(constructor.name)) {
                throw new ElaborationError(
                    `Global name "${constructor.name}" is already registered`,
                    constructor.span
                );
            }
            constructorSourceNames.add(constructor.name);
        }
        const familyName = new Name(declaration.name);
        const parameterLocals = new Map<string, Name>();
        const parameters: InductiveFieldDefinition[] = declaration.parameters.map(binder => {
            if(binder.annotation == undefined) {
                throw new ElaborationError(
                    `Parameter "${binder.name}" of "${declaration.name}" requires a type annotation`,
                    binder.span
                );
            }
            const kernelName = new Name(binder.name);
            const annotation = binder.annotation;
            const capturedLocals = new Map(parameterLocals);
            const field: InductiveFieldDefinition = {
                binder: kernelName,
                type: scopes => this.checkSyntax(annotation, capturedLocals, scopes),
                implicit: binder.implicit
            };
            parameterLocals.set(binder.name, kernelName);
            return field;
        });
        const indexLocals = new Map(parameterLocals);
        const indices: InductiveFieldDefinition[] = [];
        let resultSortSyntax = this.unwrapGroups(declaration.familyType);
        while (resultSortSyntax instanceof PiTypeS) {
            const pi = resultSortSyntax;
            const sourceBinder = pi.binder;
            const kernelName = new Name(sourceBinder?.name ?? `_index${indices.length}`);
            const capturedLocals = new Map(indexLocals);
            indices.push({
                binder: kernelName,
                type: scopes => this.checkSyntax(pi.domain, capturedLocals, scopes),
                implicit: pi.implicit
            });
            if(sourceBinder != undefined) indexLocals.set(sourceBinder.name, kernelName);
            resultSortSyntax = this.unwrapGroups(pi.codomain);
        }
        const universeLevel = this.inferInductiveUniverse(
            declaration,
            [...parameters, ...indices],
            resultSortSyntax,
            indexLocals
        );
        // temporarily add a recursive binding
        const selfLocals = new Map(parameterLocals);
        selfLocals.set(declaration.name, familyName);
        let definition!: InductiveDefinition;
        let provisionalFamilyTerm!: Term;
        let provisionalFamilyType!: Term;
        const withSelfFamily = (scopes: Scopes): Scopes => {
            if(scopes.tc.has(familyName.id)) return scopes;
            return {
                ...scopes,
                tc: scopes.tc.extend(familyName.id, provisionalFamilyType),
                vc: scopes.vc.extend(familyName.id, provisionalFamilyTerm)
            };
        };
        const constructors: ConstructorDefinition[] = declaration.constructors.map(sourceConstructor => {
            const fieldLocals = new Map(selfLocals);
            const fields: InductiveFieldDefinition[] = sourceConstructor.fields.map(binder => {
                if(binder.annotation == undefined) {
                    throw new ElaborationError(
                        `Field "${binder.name}" of constructor "${sourceConstructor.name}" requires a type annotation`,
                        binder.span
                    );
                }
                const kernelName = new Name(binder.name);
                const annotation = binder.annotation;
                const capturedLocals = new Map(fieldLocals);
                const field: InductiveFieldDefinition = {
                    binder: kernelName,
                    type: scopes => this.checkSyntax(annotation, capturedLocals, withSelfFamily(scopes)),
                    implicit: binder.implicit
                };
                fieldLocals.set(binder.name, kernelName);
                return field;
            });
            const resultIndices = sourceConstructor.result == undefined
                ? undefined
                : this.makeConstructorResultIndexBuilder(
                    declaration,
                    sourceConstructor,
                    sourceConstructor.result,
                    parameters,
                    indices,
                    fieldLocals,
                    scopes => withSelfFamily(scopes)
                );
            if(indices.length && resultIndices == undefined) {
                throw new ElaborationError(
                    `Constructor "${sourceConstructor.name}" of indexed family "${declaration.name}" must declare its result type`,
                    sourceConstructor.span
                );
            }
            return {name: new Name(sourceConstructor.name), fields, resultIndices};
        });
        try {
            definition = new InductiveDefinition(
                familyName,
                universeLevel,
                parameters,
                indices,
                constructors
            );
            provisionalFamilyTerm = definition.familyTerm(this.currentScopes);
            provisionalFamilyType = provisionalFamilyTerm.type(this.currentScopes);
            const installed = definition.install(this.currentScopes);
            this.currentScopes = installed.scopes;
            this.globals.set(declaration.name, familyName);
            const installedConstructors = new Map<string, InstalledSourceDefinition>();
            for (let i = 0; i < declaration.constructors.length; i++) {
                const sourceConstructor = declaration.constructors[i]!;
                const kernelConstructor = constructors[i]!;
                const type = installed.constructorTypes.get(kernelConstructor.name.id);
                const value = installed.constructorTerms.get(kernelConstructor.name.id);
                if(type == undefined || value == undefined) {
                    throw new Error(`Kernel did not install constructor "${sourceConstructor.name}"`);
                }
                this.globals.set(sourceConstructor.name, kernelConstructor.name);
                installedConstructors.set(sourceConstructor.name, {
                    sourceName: sourceConstructor.name,
                    name: kernelConstructor.name,
                    type,
                    value
                });
            }
            return {
                sourceName: declaration.name,
                name: familyName,
                definition,
                type: installed.familyType,
                value: installed.familyTerm,
                constructors: installedConstructors
            };
        } catch(error) {
            if(error instanceof ElaborationError) throw error;
            else throw new ElaborationError(
                error instanceof Error ? error.message : String(error),
                declaration.span
            );
        }
    }
    /** decide what universe level an inductive type should have */
    inferInductiveUniverse(
        declaration: InductiveS,
        telescope: InductiveFieldDefinition[],
        resultSort: Syntax,
        locals: Names
    ) {
        try {
            let scopes = this.currentScopes;
            for(const entry of telescope) {
                const domain = entry.type(scopes).evaluateIn(scopes);
                const domainSort = domain.type(scopes).whnf(scopes);
                if(!(domainSort instanceof Universe)) {
                    throw new Error(`The domain of "${entry.binder.name}" in "${declaration.name}" is not a type`);
                }
                scopes = new Variable(entry.binder, domain).addTo(scopes);
            }
            const result = this.checkSyntax(resultSort, locals, scopes).evaluateIn(scopes).whnf(scopes);
            if(!(result instanceof Universe)) {
                throw new Error(`The family type of "${declaration.name}" must end in a universe, but it was "${result.toString()}"`);
            }
            return result.level;
        } catch (error) {
            if(error instanceof ElaborationError) throw error;
            throw new ElaborationError(
                error instanceof Error ? error.message : String(error),
                resultSort.span
            );
        }
    }
    makeConstructorResultIndexBuilder(
        declaration: InductiveS,
        constructor: ConstructorS,
        resultSyntax: Syntax,
        parameters: InductiveFieldDefinition[],
        indices: InductiveFieldDefinition[],
        locals: Names,
        prepareScopes: (scopes: Scopes) => Scopes
    ): (scopes: Scopes) => Term[] {
        const {head, args} = this.decomposeApplication(resultSyntax);
        if(!(head instanceof NameS) || head.name != declaration.name) {
            throw new ElaborationError(
                `Constructor "${constructor.name}" must return the family "${declaration.name}"`,
                resultSyntax.span
            );
        }
        const expectedArity = parameters.length + indices.length;
        if(args.length != expectedArity) {
            throw new ElaborationError(
                `Constructor "${constructor.name}" returns "${declaration.name}" with ${args.length} arguments; expected ${parameters.length} parameters and ${indices.length} indices (${expectedArity} total)`,
                resultSyntax.span
            );
        }
        const parameterArguments = args.slice(0, parameters.length);
        const indexArguments = args.slice(parameters.length);
        return scopes => {
            const resultScopes = prepareScopes(scopes);
            for(let i = 0; i < parameters.length; i++) {
                const parameter = parameters[i]!;
                const expected = resultScopes.vc.get(parameter.binder.id)!;
                const actual = this.checkSyntax(parameterArguments[i]!, locals, resultScopes).evaluateIn(resultScopes);
                if(!actual.isDefEq(expected, resultScopes)) {
                    throw new ElaborationError(`Constructor "${constructor.name}" must return "${declaration.name}" with its declared parameters in order; argument ${i + 1} does not match parameter "${parameter.binder.name}"`);
                }
            }
            return indexArguments.map(argument => this.checkSyntax(argument, locals, resultScopes));
        };
    }

    // utilities
    unwrapGroups(syntax: Syntax) {
        let result = syntax;
        while(result instanceof GroupS) result = result.expr;
        return result;
    }
    decomposeApplication(syntax: Syntax): {head: Syntax; args: Syntax[]} {
        const args: Syntax[] = [];
        let head = this.unwrapGroups(syntax);
        while(head instanceof CallS) {
            args.unshift(head.arg);
            head = this.unwrapGroups(head.func);
        }
        return {head, args};
    }
    checkSyntax(syntax: Syntax, locals: Names, scopes: Scopes) {
        try {
            return this.elaborate(syntax, locals).check(scopes);
        } catch (error) {
            if(error instanceof ElaborationError) throw error;
            throw new ElaborationError(
                error instanceof Error ? error.message : String(error),
                syntax.span
            );
        }
    }
    extendLocals(locals: Names, sourceName: string, name: Name): Map<string, Name> {
        const result = new Map(locals);
        result.set(sourceName, name);
        return result;
    }
    /** install definitions */
    elaborateDefinition(declaration: DefinitionS): InstalledSourceDefinition {
        if(this.globals.has(declaration.name)) {
            throw new ElaborationError(
                `Global name "${declaration.name}" is already registered`,
                declaration.span
            );
        }
        const name = new Name(declaration.name);
        const typeExpression = declaration.type == undefined
            ? undefined
            : this.elaborate(declaration.type, new Map());
        const valueExpression = this.elaborate(declaration.value);
        try {
            let type: Term, value: Term;
            if(typeExpression != undefined) {
                type = typeExpression.check(this.currentScopes).evaluateIn(this.currentScopes);
                if(!(type.type(this.currentScopes).whnf(this.currentScopes) instanceof Universe)) {
                    throw new Error(
                        `The declared type of "${declaration.name}" is not a type`
                    );
                }
                value = valueExpression.verify(this.currentScopes, type);
            } else {
                value = valueExpression.check(this.currentScopes);
                type = value.type(this.currentScopes);
            }
            value = value.evaluateIn(this.currentScopes);
            type = type.evaluateIn(this.currentScopes);
            // install it!
            this.currentScopes = {
                ...this.currentScopes,
                tc: this.currentScopes.tc.extend(name.id, type),
                vc: this.currentScopes.vc.extend(name.id, value)
            };
            this.globals.set(declaration.name, name);
            return {sourceName: declaration.name, name, type, value};
        } catch(error) {
            throw new ElaborationError(
                error instanceof Error ? error.message : String(error),
                declaration.span
            );
        }
    }
}