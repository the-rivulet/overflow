
import { emptyScopes, MetaContext, resetMetaCounter, Scopes, Term } from "../kernel/term.js";
import { installPrelude } from "../prelude/install.js";
import { Elaborator, ElaboratedModule, SourceAnnotation, SourceHole } from "../parser/elaborator.js";
import { Parser } from "../parser/parser.js";
import { basicSetup } from "codemirror";
import { linter, setDiagnostics, Diagnostic } from "@codemirror/lint";
import { Decoration, EditorView, hoverTooltip } from "@codemirror/view";

const editorElement = document.querySelector<HTMLDivElement>("#editor")!;
const parseResult = document.querySelector<HTMLPreElement>("#parse-result")!;

// updated after each compilation
let sourceAnnotations: readonly SourceAnnotation[] = [];
let sourceHoles: readonly SourceHole[] = [];
let diagnostics: readonly Diagnostic[] = [];
let displayMetaContext: MetaContext | undefined;

function createTooltip(messageText: string, isError = false) {
    const dom = document.createElement("div");
    dom.className = isError
        ? "overflow-error-tooltip"
        : "overflow-tooltip";
    const message = document.createElement("div");
    message.textContent = messageText;
    dom.append(message);
    return dom;
}

function findIdentifier(view: EditorView, pos: number): { from: number; to: number } | undefined {
    const line = view.state.doc.lineAt(pos);
    let from = pos, to = pos;
    // get rid of surrounding whitespace
    while(from > line.from && /[\w.$']/.test(view.state.doc.sliceString(from - 1, from))) from--;
    while(to < line.to && /[\w.$']/.test(view.state.doc.sliceString(to, to + 1))) to++;
    return from == to ? undefined : { from, to };
}

function findTypeAnnotation(from: number, to: number): SourceAnnotation | undefined {
    return sourceAnnotations.filter(({span}) => span.start.progress <= from && span.end.progress >= to)
        .sort((a, b) => (a.span.end.progress - a.span.start.progress) - (b.span.end.progress - b.span.start.progress))[0];
}

function isOpenHole(hole: SourceHole): boolean {
    return displayMetaContext?.findUnsolvedMetavariables(
        [hole.metavariable]
    ).length !== 0;
}

function findHoleAnnotation(pos: number): SourceHole | undefined {
    return sourceHoles.filter(hole =>
        isOpenHole(hole) && hole.span.start.progress <= pos && pos < hole.span.end.progress
    ).sort((a, b) =>
        (a.span.end.progress - a.span.start.progress) - (b.span.end.progress - b.span.start.progress)
    )[0];
}

function displayType(type: Term): string {
    return displayMetaContext ? displayMetaContext.formatTerm(type) : type.toString();
}

function displayHole(hole: SourceHole): string {
    const context = hole.context.map(({name, type}) => `${name} : ${displayType(type)}`);
    return (context.length ? `[with ${context.join(", ")}] ` : "") + displayType(hole.metavariable.expectedType);
}

const messageTooltip = hoverTooltip((view, pos) => {
    const diagnostic = diagnostics.find(({from, to}) => from <= pos && pos < to);
    if(diagnostic) {
        return {pos: diagnostic.from, end: diagnostic.to, above: true, create() {
            return {dom: createTooltip(diagnostic.message, true)};
        }};
    }
    const hole = findHoleAnnotation(pos);
    if(hole) {
        const from = hole.span.start.progress, to = hole.span.end.progress;
        return {pos: from, end: to, above: true, create() {
            return {dom: createTooltip(displayHole(hole), false)};
        }};
    }
    const identifier = findIdentifier(view, pos);
    if(!identifier) return null;
    const annotation = findTypeAnnotation(identifier.from, identifier.to);
    if(!annotation) return null;
    return {pos: identifier.from, end: identifier.to, above: true, create() {
        return {
            dom: createTooltip(
                displayType(annotation.type),
                false
            )
        }}
    };
}, { hoverTime: 1, hideOnChange: true });

const typeHoverMark = Decoration.mark({class: "cm-type-hover-highlight"});
const typeHoverHighlight = EditorView.decorations.compute(
    [messageTooltip.active],
    state => {
        const activeTooltips = state.field(messageTooltip.active);
        const ranges = [];
        for(const tooltip of activeTooltips) {
            const from = tooltip.pos;
            const to = tooltip.end ?? from;
            if(diagnostics.some(diagnostic =>
                diagnostic.from <= from && from < diagnostic.to
            )) continue;
            const hole = findHoleAnnotation(from);
            if(hole) {
                const start = hole.span.start.progress;
                const end = hole.span.end.progress;
                if(start < end) ranges.push(typeHoverMark.range(start, end));
                continue;
            }
            // display the annotation
            const annotation = findTypeAnnotation(from, to);
            if(!annotation) continue;
            const start = Math.max(0, Math.min(state.doc.length, annotation.span.start.progress));
            const end = Math.max(start, Math.min(state.doc.length, annotation.span.end.progress));
            if(start < end) ranges.push(typeHoverMark.range(start, end));
        }
        return Decoration.set(ranges, true);
    }
);

let compileTimeout: ReturnType<typeof setTimeout> | undefined;
const autoCompile = EditorView.updateListener.of(update => {
    if(!update.docChanged) return;
    clearTimeout(compileTimeout);
    compileTimeout = setTimeout(() => {
        compile();
    }, 200);
});

const editor = new EditorView({
    doc: "",
    extensions: [
        basicSetup,
        linter(null, {tooltipFilter: () => []}),
        autoCompile,
        messageTooltip,
        typeHoverHighlight
    ],
    parent: editorElement
});

interface SpanLike {
    start: { progress: number };
    end: { progress: number };
}

function diagnosticFor(error: unknown, message?: string): Diagnostic | undefined {
    if(!(error instanceof Error)) return undefined;
    const span = (error as Error & { span?: SpanLike }).span;
    if (span == undefined) return undefined;
    const length = editor.state.doc.length;
    const from = Math.max(0, Math.min(length, span.start.progress));
    const end = Math.max(from, Math.min(length, span.end.progress));
    const to = end == from && from < length ? from + 1 : end;
    return {from, to, severity: "error", message: message ?? error.message};
}

function updateDiagnostics(next: readonly Diagnostic[]) {
    diagnostics = next;
    editor.dispatch(setDiagnostics(editor.state, [...next]));
}
function clearDiagnostics() {
    updateDiagnostics([]);
}
function showError(element: HTMLElement, error: unknown) {
    const rawMessage = error instanceof Error ? error.message : String(error);
    const message = displayMetaContext ? displayMetaContext.formatMetavariables(rawMessage) : rawMessage;
    element.textContent = message;
    element.classList.add("error");
    const diagnostic = diagnosticFor(error);
    updateDiagnostics(diagnostic ? [{...diagnostic, message}] : []);
}
function showSuccess(element: HTMLElement, message: string) {
    element.textContent += message;
    element.classList.remove("error");
}

function verifyModule(module: ElaboratedModule, scopes: Scopes) {
    const declarations: {
        name: string;
        type: Term;
        value: Term;
    }[] = [];
    for(const definition of module.definitions.values()) {
        declarations.push({
            name: definition.sourceName,
            type: definition.type,
            value: definition.value
        });
    }
    for(const inductive of module.inductives.values()) {
        declarations.push({
            name: inductive.sourceName,
            type: inductive.type,
            value: inductive.value
        });
        for(const constructor of inductive.constructors.values()) {
            declarations.push({
                name: `${inductive.sourceName}.${constructor.sourceName}`,
                type: constructor.type,
                value: constructor.value
            });
        }
    }
    const verified: string[] = [];
    for (const declaration of declarations) {
        const actualType = declaration.value.type(scopes);
        if (!actualType.isDefEq(declaration.type, scopes)) {
            throw new Error(`Kernel verification failed for "${declaration.name}": expected ${declaration.type.toString()}, got ${actualType.toString()}`);
        }
        verified.push(`${declaration.name} : ${scopes.mc.formatTerm(declaration.type)}`);
    }
    return verified;
}

function compile() {
    sourceAnnotations = [];
    sourceHoles = [];
    displayMetaContext = undefined;
    parseResult.textContent = "";
    parseResult.classList.remove("error");
    clearDiagnostics();
    resetMetaCounter();
    const source = editor.state.doc.toString();
    // 1. Parsing
    let syntax;
    try {
        syntax = new Parser(source).parseFile();
        showSuccess(parseResult, "Parsed. ");
    } catch (error) {
        showError(parseResult, error);
        return;
    }
    // 2. Elaboration
    let elaboratedModule: ElaboratedModule;
    // the "prelude" will be automatically imported
    const prelude = installPrelude(emptyScopes());
    const elaborator = new Elaborator(prelude.scopes, {
        globals: prelude.globals,
        operators: prelude.operators
    });
    displayMetaContext = elaborator.currentScopes.mc;
    try {
        elaboratedModule = elaborator.elaborateModule(syntax);
        sourceAnnotations = elaboratedModule.annotations;
        sourceHoles = elaboratedModule.holes;
        showSuccess(
            parseResult,
            `Installed ${elaboratedModule.definitions.size} definition(s) and ${elaboratedModule.inductives.size} inductive type(s). `
        );
    } catch(error) {
        sourceAnnotations = elaborator.sourceAnnotations;
        sourceHoles = elaborator.sourceHoles;
        showError(parseResult, error);
        return;
    }
    // 3. Check
    try {
        const verified = verifyModule(elaboratedModule, elaboratedModule.scopes);
        const openHoles = sourceHoles.filter(isOpenHole);
        const holeSummary = openHoles.length
            ? `\n\nOpen holes:\n` + openHoles.map(hole => `  ${hole.span.start.line}:${hole.span.start.column} = ` + displayHole(hole)).join("\n")
            : "";
        showSuccess(
            parseResult,
            `Checked ${verified.length} declaration(s).\n\n` +
            (verified.length ? verified.join("\n") : "No declarations to check.") +
            holeSummary
        );
    } catch(error) {
        showError(parseResult, error);
    }
}