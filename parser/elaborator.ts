import { ConstructorDefinition, InductiveClass, InductiveDefinition, inferTypeFromConstructors } from "../inductive/inductive.js";
import { InductiveRecExpr } from "../inductive/recursor.js";
import { CallExpr, Expression, HoleExpr, IdExpr, LetExpr, PiExpr, PiTypeExpr, UniverseExpr } from "../kernel/expression.js";
import { Constant, installConstant, Let, Metavariable, Name, Pi, PiType, Scopes, Term, Universe, ValueContext, Variable } from "../kernel/term.js";
import { Binder, CallS, ConstructorS, DefinitionS, GroupS, InductiveS, InfixS, LetS, MatchS, ModuleS, NameS, PiS, PiTypeS, RecS, Span, Syntax, UniverseS, HoleS } from "./parser.js";

type Names = ReadonlyMap<string, Name>;
/** install additional names and operations */
export interface ElaboratorOptions {
    globals?: Names;
    operators?: Names;
    definitionNames?: Names;
}

/** turns out it's more convenient not to write out the line and column everywhere */
export class ElaborationError extends Error {
    constructor(message: string, public span: Span = {start: {progress: 0, line: 1, column: 1}, end: {progress: 0, line: 1, column: 1}}) {
        super(span ? `Elaboration failed: ${message} at ${span.start.line}:${span.start.column}` : message);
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
/** the inferred type of an expression and its original location */
export interface SourceAnnotation {
    span: Span;
    type: Term;
    name?: string;
}
export interface SourceHole {
    span: Span;
    /** the actual unknown term inserted into the elaborated program */
    metavariable: Metavariable;
    /** local variables available at this goal, in outer-to-inner order */
    context: { name: string; type: Term }[];
}
export interface ElaboratedModule {
    scopes: Scopes;
    definitions: ReadonlyMap<string, InstalledSourceDefinition>;
    inductives: ReadonlyMap<string, InstalledSourceInductive>;
    annotations: SourceAnnotation[];
    holes: SourceHole[];
}

/** wraps an ordinary expression, recording its inferred type when checked */
class SourceAnnotatedExpression extends Expression {
    constructor(
        public inner: Expression,
        public span: Span,
        public record: (annotation: SourceAnnotation) => void,
        public name?: string,
        public binderDeclaration?: { span: Span; name: string }
    ) { super(); }
    toString() { return this.inner.toString(); }
    recordAfterCheck(term: Term, scopes: Scopes) {
        this.record({span: this.span, type: term.type(scopes), name: this.name});
        if(this.binderDeclaration != undefined) {
            let binderType: Term | undefined;
            if(term instanceof Pi || term instanceof PiType) {
                binderType = term.inType.evaluateIn(scopes);
            } else if(term instanceof Let) {
                binderType = term.valueType.evaluateIn(scopes);
            }
            if(binderType != undefined) {
                this.record({
                    span: this.binderDeclaration.span,
                    type: binderType,
                    name: this.binderDeclaration.name
                });
            }
        }
    }
    check(scopes: Scopes): Term {
        const term = this.inner.check(scopes);
        this.recordAfterCheck(term, scopes);
        return term;
    }
    override verify(scopes: Scopes, expectedType: Term): Term {
        const term = this.inner.verify(scopes, expectedType);
        this.recordAfterCheck(term, scopes);
        return term;
    }
}

/** a hole. these are collected separately */
class SourceHoleExpression extends Expression {
    constructor(
        public inner: HoleExpr,
        public span: Span,
        public record: (hole: SourceHole) => void
    ) { super(); }

    toString() { return this.inner.toString(); }
    recordAfterCheck(term: Term) {
        if(!(term instanceof Metavariable)) {
            throw new Error("A source hole must elaborate to a metavariable");
        }
        const context = new Map<symbol, Variable>();
        const frames: ValueContext[] = [];
        for(let frame: ValueContext | undefined = term.localVC; frame != undefined; frame = frame.parent) {
            frames.push(frame);
        }
        for(const frame of frames.reverse()) {
            for(const [id, value] of frame.map) {
                if(value instanceof Variable && !(value instanceof Constant)) context.set(id, value);
                else context.delete(id);
            }
        }
        const entries: { name: string; type: Term }[] = [];
        for(const [id, variable] of context) {
            const type = term.localTC.get(id);
            if(type != undefined) entries.push({name: variable.name.name, type});
        }
        this.record({
            span: this.span,
            metavariable: term,
            context: entries
        });
    }
    check(scopes: Scopes): Term {
        const term = this.inner.check(scopes);
        this.recordAfterCheck(term);
        return term;
    }
    override checkType(scopes: Scopes): Term {
        const term = this.inner.checkType(scopes);
        this.recordAfterCheck(term);
        return term;
    }
    override verify(scopes: Scopes, expectedType: Term): Term {
        const term = this.inner.verify(scopes, expectedType);
        this.recordAfterCheck(term);
        return term;
    }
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
    definitionNames: Names;
    annotations = new Map<string, SourceAnnotation>();
    holes = new Map<string, SourceHole>();
    constructor(public currentScopes: Scopes, options: ElaboratorOptions = {}) {
        this.globals = new Map(options.globals);
        this.operators = options.operators ?? new Map();
        this.definitionNames = options.definitionNames ?? new Map();
    }
    get sourceAnnotations() {
        return [...this.annotations.values()].sort((a, b) => a.span.start.progress - b.span.start.progress || b.span.end.progress - a.span.end.progress);
    }
    recordAnnotation(annotation: SourceAnnotation) {
        const key = `${annotation.span.start.progress}:${annotation.span.end.progress}`;
        this.annotations.set(key, annotation);
    }
    get sourceHoles() {
        return [...this.holes.values()].sort((a, b) =>
            a.span.start.progress - b.span.start.progress ||
            b.span.end.progress - a.span.end.progress
        );
    }
    recordHole(hole: SourceHole) {
        const key = `${hole.span.start.progress}:${hole.span.end.progress}`;
        this.holes.set(key, hole);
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
        this.annotations.clear();
        this.holes.clear();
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
        return {
            scopes: this.currentScopes,
            definitions,
            inductives,
            annotations: this.sourceAnnotations,
            holes: this.sourceHoles
        };
    }
    elaborate(syntax: Syntax, locals: Names = new Map()): Expression {
        try {
            let expression: Expression;
            if(syntax instanceof HoleS) {
                // holes have their own source tracking and are deliberately
                // not wrapped in SourceAnnotatedExpression
                return new SourceHoleExpression(
                    new HoleExpr(),
                    syntax.span,
                    hole => this.recordHole(hole)
                );
            } else if(syntax instanceof NameS) {
                const name = locals.get(syntax.name) ?? this.globals.get(syntax.name);
                if(name == undefined) throw new ElaborationError(`Unknown name "${syntax.name}"`, syntax.span);
                expression = new IdExpr(name);
            } else if(syntax instanceof UniverseS) {
                expression = new UniverseExpr(syntax.level);
            } else if(syntax instanceof CallS) {
                expression = new CallExpr(
                    this.elaborate(syntax.func, locals),
                    this.elaborate(syntax.arg, locals)
                );
            } else if(syntax instanceof PiS) {
                expression = this.elaborateLambda(syntax.binder, syntax.body, locals);
            } else if(syntax instanceof PiTypeS) {
                expression = this.elaboratePiType(syntax, locals);
            } else if(syntax instanceof LetS) {
                expression = this.elaborateLet(syntax, locals);
            } else if(syntax instanceof RecS) {
                expression = this.elaborateRec(syntax, locals);
            } else if(syntax instanceof MatchS) {
                expression = new MatchExpression(this, syntax, locals);
            } else if(syntax instanceof InfixS) {
                expression = this.elaborateInfix(syntax, locals);
            } else if(syntax instanceof GroupS) {
                expression = this.elaborate(syntax.expr, locals);
            } else if(
                syntax instanceof DefinitionS ||
                syntax instanceof InductiveS ||
                syntax instanceof ModuleS
            ) {
                throw new ElaborationError("A declaration cannot be used as an expression", syntax.span);
            } else throw new ElaborationError(`Unsupported syntax node "${syntax.constructor.name}"`, syntax.span);
            // return and annotate it
            let binderDeclaration: { span: Span; name: string } | undefined;
            if(syntax instanceof PiS) {
                binderDeclaration = {span: syntax.binder.nameSpan, name: syntax.binder.name};
            } else if(syntax instanceof PiTypeS && syntax.binder != undefined) {
                binderDeclaration = {span: syntax.binder.nameSpan, name: syntax.binder.name};
            } else if(syntax instanceof LetS) {
                binderDeclaration = {span: syntax.binderSpan, name: syntax.binder};
            }
            return new SourceAnnotatedExpression(
                expression,
                syntax.span,
                annotation => this.recordAnnotation(annotation),
                syntax instanceof NameS ? syntax.name : undefined,
                binderDeclaration
            );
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
    elaborateRec(syntax: RecS, locals: Names) {
        const variable = this.elaborate(syntax.variable, locals);
        const motive = this.elaborate(syntax.motive, locals);
        const cases = new Map<symbol, Expression>();
        const caseNames = new Set<string>();
        for(const branch of syntax.cases) {
            if(caseNames.has(branch.constructorName)) {
                throw new ElaborationError(
                    `Duplicate recursor case "${branch.constructorName}"`,
                    branch.constructorSpan
                );
            }
            caseNames.add(branch.constructorName);
            const constructor = this.globals.get(branch.constructorName);
            if(constructor == undefined) {
                throw new ElaborationError(
                    `Unknown constructor "${branch.constructorName}" in recursor case`,
                    branch.constructorSpan
                );
            }
            cases.set(constructor.id, this.elaborate(branch.body, locals));
        }
        return new InductiveRecExpr(motive, cases, variable);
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
                type: scopes => this.checkTypeSyntax(annotation, capturedLocals, scopes),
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
                type: scopes => this.checkTypeSyntax(pi.domain, capturedLocals, scopes),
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
                    type: scopes => this.checkTypeSyntax(annotation, capturedLocals, withSelfFamily(scopes)),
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
                this.globals.set(
                    `${declaration.name}.${sourceConstructor.name}`,
                    kernelConstructor.name
                );
                installedConstructors.set(sourceConstructor.name, {
                    sourceName: sourceConstructor.name,
                    name: kernelConstructor.name,
                    type,
                    value
                });
                this.recordAnnotation({
                    span: sourceConstructor.nameSpan,
                    type,
                    name: `${declaration.name}.${sourceConstructor.name}`
                });
                this.recordTelescopeAnnotations(
                    type,
                    [
                        ...declaration.parameters.map(() => undefined),
                        ...sourceConstructor.fields.map(field => field.nameSpan)
                    ],
                    installed.scopes
                );
            }
            this.recordAnnotation({
                span: declaration.nameSpan,
                type: installed.familyType,
                name: declaration.name
            });
            this.recordTelescopeAnnotations(
                installed.familyType,
                [
                    ...declaration.parameters.map(parameter => parameter.nameSpan),
                    ...this.collectPiBinderSpans(declaration.familyType)
                ],
                installed.scopes
            );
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
                    throw new ElaborationError(
                        `Constructor "${constructor.name}" must return "${declaration.name}" with its declared parameters in order; argument ${i + 1} does not match parameter "${parameter.binder.name}"`,
                        parameterArguments[i]!.span
                    );
                }
            }
            return indexArguments.map(argument => this.checkSyntax(argument, locals, resultScopes));
        };
    }
    recordTelescopeAnnotations(
        type: Term,
        spans: readonly (Span | undefined)[],
        initialScopes: Scopes
    ) {
        let currentType = type;
        let scopes = initialScopes;
        for(const span of spans) {
            const reduced = currentType.whnf(scopes);
            if(!(reduced instanceof PiType)) return;
            if(span != undefined) {
                this.recordAnnotation({
                    span,
                    type: reduced.inType.evaluateIn(scopes),
                    name: reduced.binder.name
                });
            }
            const variable = new Variable(reduced.binder, reduced.inType);
            currentType = reduced.outType.apply(variable, scopes);
            scopes = variable.addTo(scopes);
        }
    }
    private collectPiBinderSpans(syntax: Syntax): (Span | undefined)[] {
        const spans: (Span | undefined)[] = [];
        let current = this.unwrapGroups(syntax);
        while(current instanceof PiTypeS) {
            spans.push(current.binder?.nameSpan);
            current = this.unwrapGroups(current.codomain);
        }
        return spans;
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
    checkTypeSyntax(syntax: Syntax, locals: Names, scopes: Scopes) {
        try {
            return this.elaborate(syntax, locals).checkType(scopes);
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
        const name = this.definitionNames.get(declaration.name) ?? new Name(declaration.name);
        const typeExpression = declaration.type == undefined
            ? undefined
            : this.elaborate(declaration.type, new Map());
        const valueExpression = this.elaborate(declaration.value);
        try {
            let type: Term, value: Term;
            if(typeExpression != undefined) {
                type = typeExpression.checkType(this.currentScopes).evaluateIn(this.currentScopes);
                value = valueExpression.verify(this.currentScopes, type);
            } else {
                value = valueExpression.check(this.currentScopes);
                type = value.type(this.currentScopes);
            }
            value = value.evaluateIn(this.currentScopes);
            type = type.evaluateIn(this.currentScopes);
            this.recordAnnotation({
                span: declaration.nameSpan,
                type,
                name: declaration.name
            });
            // install it!
            this.currentScopes = installConstant(this.currentScopes, name, type, value).scopes;
            this.globals.set(declaration.name, name);
            return {sourceName: declaration.name, name, type, value};
        } catch(error) {
            if(error instanceof ElaborationError) throw error;
            else throw new ElaborationError(
                error instanceof Error ? error.message : String(error),
                declaration.span
            );
        }
    }
}

/** An expression wrapper for ordinary, non-dependent constructor matching.
 * It elaborates to the existing inductive recursor; no new kernel term is introduced. */
class StaticTermExpression extends Expression {
    constructor(public term: Term, private description: string) { super(); }
    toString() { return this.description; }
    check(scopes: Scopes) { return this.term.evaluateIn(scopes); }
}

class MatchExpression extends Expression {
    constructor(public elaborator: Elaborator, public syntax: MatchS, public locals: Names) { super(); }
    toString() { return `match ${this.syntax.variable instanceof NameS ? this.syntax.variable.name : "..."} { ... }`; }
    check(scopes: Scopes) { return this.compile(scopes); }
    override verify(scopes: Scopes, expectedType: Term) { return this.compile(scopes, expectedType); }
    compile(scopes: Scopes, expectedType?: Term): Term {
        try {
            const variableExpression = this.elaborator.elaborate(this.syntax.variable, this.locals);
            const variable = variableExpression.check(scopes);
            let variableType = variable.type(scopes).whnf(scopes);
            const patternConstructors = this.syntax.cases.map(branch => {
                const constructorName = this.elaborator.globalNames.get(branch.pattern.constructorName);
                if(constructorName == undefined) {
                    throw new ElaborationError(
                        `Unknown constructor "${branch.pattern.constructorName}" in match pattern`,
                        branch.pattern.constructorSpan
                    );
                }
                return constructorName;
            });
            if(!(variableType instanceof InductiveClass)) {
                inferTypeFromConstructors(
                    patternConstructors.map(constructor => constructor.id),
                    variable.type(scopes),
                    scopes
                );
                variableType = variable.type(scopes).whnf(scopes);
            }
            if(!(variableType instanceof InductiveClass)) {
                throw new ElaborationError(
                    `Cannot match on ${variable.toString()} because its type (${variableType.toString()}) is not an inductive family`,
                    this.syntax.variable.span
                );
            }
            const definition = variableType.definition;
            const cases = new Map<symbol, Expression>();
            const seen = new Set<symbol>();
            let resultType = expectedType;
            let inferredFirstBody: Term | undefined;
            for(let branchIndex = 0; branchIndex < this.syntax.cases.length; branchIndex++) {
                const branch = this.syntax.cases[branchIndex]!;
                const pattern = branch.pattern;
                const constructorName = patternConstructors[branchIndex]!;
                const constructor = definition.constructors.find(item => item.name.id == constructorName.id);
                if(constructor == undefined) {
                    throw new ElaborationError(
                        `Constructor "${pattern.constructorName}" does not belong to ${definition.name.name}`,
                        pattern.constructorSpan
                    );
                }
                if(seen.has(constructor.name.id)) {
                    throw new ElaborationError(
                        `Duplicate match case "${pattern.constructorName}"`,
                        pattern.constructorSpan
                    );
                }
                seen.add(constructor.name.id);

                if(pattern.binders.length != constructor.fields.length) {
                    throw new ElaborationError(
                        `Pattern "${pattern.constructorName}" expects ${constructor.fields.length} field bindings, got ${pattern.binders.length}`,
                        pattern.span
                    );
                }

                let branchScopes = definition.scopesForParameters(variableType.parameters, scopes);
                const branchLocals = new Map(this.locals);
                const fieldIds = new Set<symbol>();
                const seenBinders = new Set<string>();
                for(let i = 0; i < constructor.fields.length; i++) {
                    const field = constructor.fields[i]!;
                    const sourceBinder = pattern.binders[i]!;
                    const fieldType = field.type(branchScopes).evaluateIn(branchScopes);
                    const fieldVariable = new Variable(field.binder, fieldType);
                    branchScopes = fieldVariable.addTo(branchScopes);
                    fieldIds.add(field.binder.id);

                    if(sourceBinder.name == "_") continue;
                    if(seenBinders.has(sourceBinder.name)) {
                        throw new ElaborationError(
                            `Pattern variable "${sourceBinder.name}" is bound more than once`,
                            sourceBinder.span
                        );
                    }
                    seenBinders.add(sourceBinder.name);
                    branchLocals.set(sourceBinder.name, field.binder);
                    this.elaborator.recordAnnotation({
                        span: sourceBinder.span,
                        type: fieldType,
                        name: sourceBinder.name
                    });
                }

                let bodyExpression: Expression = this.elaborator.elaborate(branch.body, branchLocals);
                if(resultType == undefined && inferredFirstBody == undefined) {
                    inferredFirstBody = bodyExpression.check(branchScopes);
                    resultType = inferredFirstBody.type(branchScopes);
                    const resolvedResultType = resultType.whnf(branchScopes);
                    const dependsOnPattern = [...fieldIds].some(id => resolvedResultType.freeVariables.has(id));
                    const hasBranchLocalMetavariables = scopes.mc
                        .findUnsolvedMetavariables([resolvedResultType])
                        .some(meta => !scopes.tc.containsContext(meta.localTC));
                    if(dependsOnPattern || hasBranchLocalMetavariables) {
                        throw new ElaborationError(
                            "Cannot infer a non-dependent match result type from the first branch; its type depends on a pattern variable or an unresolved branch-local metavariable. Add an expected type",
                            branch.body.span
                        );
                    }
                    resultType = resolvedResultType;
                    bodyExpression = new StaticTermExpression(inferredFirstBody, bodyExpression.toString());
                } else {
                    const checkedBody = bodyExpression.verify(branchScopes, resultType!);
                    bodyExpression = new StaticTermExpression(checkedBody, bodyExpression.toString());
                }

                const inductionHypothesisCount = definition.analyzeRecursiveOccurrences(
                    constructor,
                    variableType.parameters,
                    scopes
                ).length;
                for(let i = inductionHypothesisCount - 1; i >= 0; i--) {
                    bodyExpression = new PiExpr(new Name(`_match_ih${i}`), bodyExpression);
                }
                for(let i = constructor.fields.length - 1; i >= 0; i--) {
                    const field = constructor.fields[i]!;
                    bodyExpression = new PiExpr(field.binder, bodyExpression, field.implicit ?? false);
                }
                cases.set(constructor.name.id, bodyExpression);
            }

            for(const constructor of definition.constructors) {
                if(!cases.has(constructor.name.id)) {
                    throw new ElaborationError(
                        `Missing match case "${definition.name.name}.${constructor.name.name}"`,
                        this.syntax.span
                    );
                }
            }

            if(resultType == undefined) throw new ElaborationError("Could not infer the result type of this match", this.syntax.span);
            const motive = this.makeConstantMotive(definition, variableType.parameters, resultType, scopes);
            const recursor = new InductiveRecExpr(
                new StaticTermExpression(motive, "<match motive>"),
                cases,
                new StaticTermExpression(variable, variable.toString())
            );
            const checked = recursor.check(scopes);
            if(expectedType != undefined && !checked.type(scopes).tryUnify(expectedType, scopes)) {
                throw new ElaborationError(
                    `Match expression has type ${checked.type(scopes).toString()}, expected ${expectedType.toString()}`,
                    this.syntax.span
                );
            }
            return checked;
        } catch(error) {
            if(error instanceof ElaborationError) throw error;
            throw new ElaborationError(
                error instanceof Error ? error.message : String(error),
                this.syntax.span
            );
        }
    }
    // utility to assemble the recursive motive
    makeConstantMotive(definition: InductiveDefinition, parameters: Term[], resultType: Term, scopes: Scopes) {
        const initialScopes = definition.scopesForParameters(parameters, scopes);
        const build = (index: number, indices: Term[], currentScopes: Scopes): Term => {
            if(index == definition.indices.length) {
                const valueBinder = new Name("_match_value");
                return new Pi(valueBinder, new InductiveClass(definition, parameters, indices), resultType);
            }
            const indexDefinition = definition.indices[index]!;
            const indexType = indexDefinition.type(currentScopes).evaluateIn(currentScopes);
            const indexVariable = new Variable(indexDefinition.binder, indexType);
            const body = build(
                index + 1,
                [...indices, indexVariable],
                indexVariable.addTo(currentScopes)
            );
            return new Pi(indexDefinition.binder, indexType, body, indexDefinition.implicit ?? false);
        };
        return build(0, [], initialScopes);
    }
}