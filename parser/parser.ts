export interface SourcePosition {
    progress: number;
    line: number;
    column: number;
}
export interface Span {
    start: SourcePosition;
    end: SourcePosition;
}
function combineSpans(first: Span, last: Span): Span {
    return { start: first.start, end: last.end };
}

export class ParseError extends Error {
    constructor(message: string, public span: Span = {start: {progress: 0, line: 1, column: 1}, end: {progress: 0, line: 1, column: 1}}) {
        super(span ? `Parse failed: ${message} at ${span.start.line}:${span.start.column}` : message);
        this.name = "ParseError";
    }
}

export enum TokenKind { identifier, number, keyword, operator, punctuation, eof }
export interface Token {
    kind: TokenKind;
    text: string;
    span: Span;
}

enum Keyword {
    definition = "def",
    inductive = "inductive",
    function = "fn",
    let = "let",
    universe = "Type",
    recursor = "rec",
    match = "match"
}
function isKeyword(value: string): value is Keyword {
  return Object.values<string>(Keyword).includes(value);
}

const OPERATOR_CHARACTERS = [..."+-*/=<>!&|%^~"];
const MULTI_CHARACTER_TOKENS = ["->", "=>", ":="];

export class Lexer {
    progress = 0; line = 1; column = 1;
    constructor(public readonly source: string) {}
    tokenize(): Token[] {
        const tokens: Token[] = [];
        while(true) {
            this.skipTrivia();
            if(this.isAtEnd()) {
                const position = this.position();
                tokens.push({
                    kind: TokenKind.eof,
                    text: "",
                    span: {start: position, end: position}
                });
                return tokens;
            }
            tokens.push(this.scanToken());
        }
    }
    scanToken() {
        const start = this.position(), character = this.peekCharacter();
        // identifiers and keywords
        if(this.isIdentifierStart(character)) {
            return this.scanIdentifier(start);
        }
        // numeric literals (currently used for universe levels)
        if(this.isDigit(character)) {
            return this.scanNumber(start);
        }
        // multi-character punctuation
        for(const mc of MULTI_CHARACTER_TOKENS) {
            if(this.source.startsWith(mc, this.progress)) {
                for(let i = 0; i < mc.length; i++) this.advance();
                return this.makeToken(TokenKind.punctuation, mc, start);
            }
        }
        // single-character punctuation
        if("(){}[],:;.?".includes(character)) {
            this.advance();
            return this.makeToken(TokenKind.punctuation, character, start);
        }
        // infix operators
        if(OPERATOR_CHARACTERS.includes(character)) {
            let text = "";
            while(OPERATOR_CHARACTERS.includes(this.peekCharacter())) {
                text += this.advance();
            }
            return this.makeToken(TokenKind.operator, text, start);
        }
        throw new ParseError(`Could not parse "${character}"`, {start, end: start});
    }
    // helpers to scan specific things
    scanIdentifier(start: SourcePosition) {
        let text = this.advance();
        while(
            this.isIdentifierPart(this.peekCharacter()) ||
            (this.peekCharacter() == "." && this.isIdentifierStart(this.peekCharacter(1)))
        ) {
            text += this.advance();
        }
        const kind = isKeyword(text) ? TokenKind.keyword : TokenKind.identifier;
        return this.makeToken(kind, text, start);
    }
    scanNumber(start: SourcePosition) {
        let text = "";

        while (this.isDigit(this.peekCharacter())) {
            text += this.advance();
        }

        return this.makeToken(TokenKind.number, text, start);
    }
    /** ignore whitespace and comments */
    skipTrivia() {
        while (!this.isAtEnd()) {
            const character = this.peekCharacter();
            if(/\s/.test(character)) { this.advance(); continue; }
            else if(this.source.startsWith("//", this.progress)) {
                while (!this.isAtEnd() && this.peekCharacter() != "\n") {
                    this.advance();
                }
                continue;
            }
            else if(this.source.startsWith("/*", this.progress)) {
                this.advance();
                this.advance();
                while(!this.isAtEnd() && !this.source.startsWith("*/", this.progress)) {
                    this.advance();
                }
                if(this.isAtEnd()) {
                    // unterminated comment, who even cares.
                    continue;
                }
                this.advance();
                this.advance();
                continue;
            }
            break;
        }
    }
    // utilities
    makeToken(kind: TokenKind, text: string, start: SourcePosition): Token {
        return {kind, text, span: {start, end: this.position()}};
    }
    position(): SourcePosition {
        return {progress: this.progress, line: this.line, column: this.column};
    }
    peekCharacter(distance = 0) {
        return this.source[this.progress + distance] ?? "";
    }
    isAtEnd() {
        return this.progress >= this.source.length;
    }
    advance() {
        const character = this.peekCharacter();
        if(character == "") return "";
        this.progress++;
        if(character == "\r") {
            if(this.peekCharacter() == "\n") this.progress++;
            this.line++;
            this.column = 1;
        } else if(character == "\n") {
            this.line++;
            this.column = 1;
        } else {
            this.column++;
        }
        return character;
    }
    isIdentifierStart(character: string) {
        return /[A-Za-z_$]/.test(character);
    }
    isIdentifierPart(character: string) {
        return /[A-Za-z0-9_$']/.test(character);
    }
    isDigit(character: string) {
        return /[0-9]/.test(character);
    }
}
export function lexicalize(source: string) { return new Lexer(source).tokenize(); }

// syntax tree!
export interface Binder {
    name: string;
    annotation?: Syntax;
    implicit: boolean;
    nameSpan: Span;
    span: Span;
}
export abstract class Syntax { constructor(public span: Span) {} }
export class NameS extends Syntax { constructor(public name: string, span: Span) { super(span); } }
export class HoleS extends Syntax { constructor(span: Span) { super(span); } }
export class UniverseS extends Syntax { constructor(public level: number, span: Span) { super(span); } }
export class CallS extends Syntax { constructor(public func: Syntax, public arg: Syntax, span: Span) { super(span); } }
export class PiS extends Syntax { constructor(public binder: Binder, public body: Syntax, span: Span) { super(span); } }
export class PiTypeS extends Syntax { constructor(public binder: Binder | undefined, public domain: Syntax, public codomain: Syntax, public implicit: boolean, span: Span) { super(span); } }
export class LetS extends Syntax { constructor(public binder: string, public annotation: Syntax | undefined, public value: Syntax, public then: Syntax, span: Span, public binderSpan: Span = span) { super(span); } }
export class InfixS extends Syntax { constructor(public operator: string, public left: Syntax, public right: Syntax, span: Span) { super(span); } }
export class GroupS extends Syntax { constructor(public expr: Syntax, span: Span) { super(span); } }
export class RecCaseS { constructor(public constructorName: string, public body: Syntax, public span: Span, public constructorSpan: Span) {} }
export class RecS extends Syntax { constructor(public variable: Syntax, public motive: Syntax, public cases: RecCaseS[], span: Span) { super(span); } }
export class PatternBinderS { constructor(public name: string, public span: Span) {} }
export class ConstructorPatternS { constructor(public constructorName: string, public binders: PatternBinderS[], public span: Span, public constructorSpan: Span) {} }
export class MatchCaseS { constructor(public pattern: ConstructorPatternS, public body: Syntax, public span: Span) {} }
export class MatchS extends Syntax { constructor(public variable: Syntax, public cases: MatchCaseS[], span: Span) { super(span); } }
export class DefinitionS extends Syntax { constructor(public name: string, public type: Syntax | undefined, public value: Syntax, span: Span, public nameSpan: Span = span) { super(span); } }
export class ConstructorS extends Syntax {constructor( public name: string, public fields: Binder[], public result: Syntax | undefined, span: Span, public nameSpan: Span = span) { super(span); } }
export class InductiveS extends Syntax { constructor(public name: string, public parameters: Binder[], public familyType: Syntax, public constructors: ConstructorS[], span: Span, public nameSpan: Span = span) { super(span); } }
export class ModuleS extends Syntax { constructor(public decls: DeclarationS[], span: Span) { super(span); } }
export type DeclarationS = DefinitionS | InductiveS;

export enum Associativity { left, right };
export interface OperatorInfo { precedence: number; assoc: Associativity; }
export interface ParserOptions { operators?: ReadonlyMap<string, OperatorInfo>; }

export const DEFAULT_OPERATORS: ReadonlyMap<string, OperatorInfo> = new Map([
    ["+", { precedence: 40, assoc: Associativity.left }],
    ["-", { precedence: 40, assoc: Associativity.left }],
    ["*", { precedence: 50, assoc: Associativity.left }],
    ["/", { precedence: 50, assoc: Associativity.left }]
]);
const ARROW_PRECEDENCE = 10, APPLICATION_PRECEDENCE = 999;

export class Parser {
    readonly tokens: Token[];
    readonly operators: ReadonlyMap<string, OperatorInfo>;
    position = 0;
    constructor(source: string, options: ParserOptions = {}) {
        this.tokens = lexicalize(source);
        const operators = new Map(DEFAULT_OPERATORS);
        // parse custom operators
        for(const [operator, info] of options.operators ?? []) {
            if(
                !Number.isInteger(info.precedence) ||
                info.precedence < 0 ||
                info.precedence >= APPLICATION_PRECEDENCE
            ) { throw new ParseError(`Invalid precedence "${info.precedence}" for operator "${operator}"`); }
            operators.set(operator, info);
        }
        this.operators = operators;
    }
    /** top-level parsing */
    parseFile() {
        const start = this.peek().span.start;
        const declarations: DeclarationS[] = [];
        while(!this.atEOF()) {
            // Optional top-level semicolons.
            if(this.matchText(";")) continue;
            else if(this.atKeyword(Keyword.definition)) {
                declarations.push(this.parseDefinition());
            } else if(this.atKeyword(Keyword.inductive)) {
                declarations.push(this.parseInductive());
            } else throw this.error("Expected a definition");
        }
        const end = declarations.length ? declarations[declarations.length - 1]!.span.end : start;
        return new ModuleS(declarations, {start, end});
    }
    parseDefinition() {
        const keyword = this.expectKeyword(Keyword.definition), name = this.expectIdentifier();
        let type: Syntax | undefined;
        if(this.matchText(":")) {
            type = this.parseExpr(0);
        }
        this.expectText(":=");
        const value = this.parseExpr(0);
        return new DefinitionS(name.text, type, value, combineSpans(keyword.span, value.span), name.span);
    }
    parseInductive(): InductiveS {
        const keyword = this.expectKeyword(Keyword.inductive);
        const name = this.expectIdentifier();
        const parameters: Binder[] = [];
        while(
            (this.atText("(") || this.atText("{")) &&
            this.looksLikeTypedBinder(this.peek().text)
        ) {
            const open = this.peek().text;
            parameters.push(this.parseTypedBinderGroup(open, open == "(" ? ")" : "}"));
        }
        this.expectText(":");
        const familyType = this.parseExpr(0);
        this.expectText(":=");
        const constructors: ConstructorS[] = [];
        while(this.matchText("|")) {
            const bar = this.previous();
            const constructorName = this.expectIdentifier();
            const fields: Binder[] = [];
            while(
                (this.atText("(") || this.atText("{")) &&
                this.looksLikeTypedBinder(this.peek().text)
            ) {
                const open = this.peek().text;
                fields.push(this.parseTypedBinderGroup(open, open == "(" ? ")" : "}"));
            }
            const result = this.matchText(":") ? this.parseExpr(0) : undefined;
            const end = result?.span.end ?? fields.at(-1)?.span.end ?? constructorName.span.end;
            constructors.push(new ConstructorS(
                constructorName.text, fields, result,
                combineSpans(bar.span, {start: end, end}), constructorName.span
            ));
            this.matchText(";");
        }
        if(!constructors.length) {
            throw this.error(`Inductive type '${name.text}' must have at least one constructor`);
        }
        const lastConstructor = constructors.at(-1)!;
        return new InductiveS(
            name.text,
            parameters,
            familyType,
            constructors,
            combineSpans(keyword.span, lastConstructor.span),
            name.span
        );
    }
    /** parse a single expression */
    parseExpr(minPrecedence = 0) {
        let left = this.parsePrefix();
        while(true) {
            const next = this.peek();
            // function application is left-associative
            if(this.startsExpression(next) && APPLICATION_PRECEDENCE >= minPrecedence) {
                const arg = this.parseExpr(APPLICATION_PRECEDENCE + 0.001);
                left = new CallS(left, arg, combineSpans(left.span, arg.span));
                continue;
            }
            // arrows are right-associative
            if(next.text == "->" && ARROW_PRECEDENCE >= minPrecedence) {
                this.advance();
                const codomain = this.parseExpr(ARROW_PRECEDENCE);
                left = new PiTypeS(undefined, left, codomain, false, combineSpans(left.span, codomain.span));
                continue;
            }
            // regular infix operators...
            if(next.kind != TokenKind.operator) break;
            const info = this.operators.get(next.text);
            if(info == undefined || info.precedence < minPrecedence) break;
            this.advance();
            const rightPrecedence = info.assoc == Associativity.left ? info.precedence + 0.001 : info.precedence;
            const right = this.parseExpr(rightPrecedence);
            left = new InfixS(next.text, left, right, combineSpans(left.span, right.span));
        }
        return left;
    }
    // utilities for parsing particular things
    parsePrefix(): Syntax {
        const token = this.peek();
        if(this.matchText("?")) return new HoleS(token.span);
        if(token.kind == TokenKind.identifier) {
            this.advance();
            return new NameS(token.text, token.span);
        }
        else if(this.atKeyword(Keyword.universe)) return this.parseUniverse();
        else if(this.atKeyword(Keyword.function)) return this.parseLambda();
        else if(this.atKeyword(Keyword.let)) return this.parseLet();
        else if(this.atKeyword(Keyword.recursor)) return this.parseRec();
        else if(this.atKeyword(Keyword.match)) return this.parseMatch();
        else if(token.text == "(" && this.looksLikeTypedBinder("(")) return this.parseDependentPi("(", ")");
        else if(token.text == "{" && this.looksLikeTypedBinder("{")) return this.parseDependentPi("{", "}");
        else if(this.matchText("(")) {
            const open = this.previous();
            const expression = this.parseExpr(0);
            const close = this.expectText(")");
            return new GroupS(expression, combineSpans(open.span, close.span));
        } else throw this.error("Expected an expression");
    }
    parseUniverse() {
        const keyword = this.expectKeyword(Keyword.universe);
        let level = 0, end = keyword.span;
        if(this.peek().kind == TokenKind.number) {
            const number = this.advance();
            level = Number(number.text);
            end = number.span;
            if(!Number.isSafeInteger(level)) throw this.error(`Invalid universe level "${level}"`);
        }
        return new UniverseS(level, combineSpans(keyword.span, end));
    }
    parseDependentPi(open: string, close: string) {
        const binder = this.parseTypedBinderGroup(open, close);
        this.expectText("->");
        const codomain = this.parseExpr(ARROW_PRECEDENCE), domain = binder.annotation!;
        return new PiTypeS(binder, domain, codomain, binder.implicit, combineSpans(binder.span, codomain.span));
    }
    parseLambda() {
        const keyword = this.expectKeyword(Keyword.function);
        const binders: Binder[] = [];
        while(!this.atText("=>")) {
            if(this.atEOF()) throw this.error(`Expected "=>" after lambda binders`);
            binders.push(this.parseLambdaBinder());
        }
        if(!binders.length) throw this.error("A lambda must have at least one binder");
        this.expectText("=>");
        let body = this.parseExpr(0);
        // if there are multiple binders, turn them into nested lambdas
        for (let i = binders.length - 1; i >= 0; i--) {
            body = new PiS(binders[i]!, body, combineSpans(keyword.span, body.span));
        }
        return body;
    }
    parseLambdaBinder(): Binder {
        if(this.atText("(")) return this.parseLambdaBinderGroup("(", ")");
        else if(this.atText("{")) return this.parseLambdaBinderGroup("{", "}");
        const name = this.expectIdentifier();
        return {name: name.text, implicit: false, nameSpan: name.span, span: name.span};
    }
    parseLambdaBinderGroup(open: string, close: string): Binder {
        const openToken = this.expectText(open), name = this.expectIdentifier();
        let annotation: Syntax | undefined;
        if(this.matchText(":")) annotation = this.parseExpr(0);
        const closeToken = this.expectText(close);
        return {
            name: name.text,
            annotation,
            implicit: open == "{",
            nameSpan: name.span,
            span: combineSpans(openToken.span, closeToken.span)
        };
    }
    parseTypedBinderGroup(open: string, close: string): Binder {
        const openToken = this.expectText(open);
        const name = this.expectIdentifier();
        this.expectText(":");
        const annotation = this.parseExpr(0);
        const closeToken = this.expectText(close);
        return {
            name: name.text,
            annotation,
            implicit: open == "{",
            nameSpan: name.span,
            span: combineSpans(openToken.span, closeToken.span)
        };
    }
    parseLet() {
        const keyword = this.expectKeyword(Keyword.let);
        const name = this.expectIdentifier();
        let annotation: Syntax | undefined;
        if(this.matchText(":")) annotation = this.parseExpr(0);
        this.expectText(":=");
        const value = this.parseExpr(0);
        this.expectText(";");
        const body = this.parseExpr(0);
        return new LetS(name.text, annotation, value, body, combineSpans(keyword.span, body.span), name.span);
    }
    parseMatch() {
        const keyword = this.expectKeyword(Keyword.match);
        const variable = this.parseExpr(0);
        this.expectText("{");
        const cases: MatchCaseS[] = [];
        while(!this.atText("}")) {
            if(this.atEOF()) throw this.error(`Expected "}" to close match cases`);
            const constructor = this.expectIdentifier();
            const binders: PatternBinderS[] = [];
            while(!this.atText("=>")) {
                if(this.peek().kind != TokenKind.identifier) {
                    throw this.error(`Expected a pattern variable or "=>" after constructor "${constructor.text}"`);
                }
                const binder = this.advance();
                binders.push(new PatternBinderS(binder.text, binder.span));
            }
            this.expectText("=>");
            const body = this.parseExpr(0);
            const patternEnd = binders.at(-1)?.span.end ?? constructor.span.end;
            const pattern = new ConstructorPatternS(
                constructor.text,
                binders,
                {start: constructor.span.start, end: patternEnd},
                constructor.span
            );
            cases.push(new MatchCaseS(pattern, body, combineSpans(constructor.span, body.span)));
            if(!this.matchText(";") && !this.atText("}")) {
                throw this.error(`Expected ";" or "}" after match case`);
            }
        }
        if(!cases.length) throw this.error("A match expression must contain at least one case");
        const close = this.expectText("}");
        return new MatchS(variable, cases, combineSpans(keyword.span, close.span));
    }
    parseRec() {
        const keyword = this.expectKeyword(Keyword.recursor);
        const variable = this.parseExpr(0);
        this.expectText(":");
        const motive = this.parseExpr(0);
        this.expectText("{");
        const cases: RecCaseS[] = [];
        while(!this.atText("}")) {
            if(this.atEOF()) throw this.error(`Expected "}" to close recursor cases`);
            const constructor = this.expectIdentifier();
            this.expectText("=>");
            const body = this.parseExpr(0);
            cases.push(new RecCaseS(
                constructor.text,
                body,
                combineSpans(constructor.span, body.span),
                constructor.span
            ));
            if(!this.matchText(";") && !this.atText("}")) {
                throw this.error(`Expected ";" or "}" after recursor case`);
            }
        }
        const close = this.expectText("}");
        return new RecS(variable, motive, cases, combineSpans(keyword.span, close.span));
    }

    // utilities
    looksLikeTypedBinder(open: string) {
        return (this.atText(open) && this.peek(1).kind == TokenKind.identifier && this.peek(2).text == ":");
    }
    startsExpression(token: Token) {
        if(token.kind == TokenKind.identifier) return true;
        else if(token.kind == TokenKind.keyword) return ([Keyword.universe, Keyword.function, Keyword.let, Keyword.recursor, Keyword.match] as string[]).includes(token.text);
        else if(token.text == "(" || token.text == "?") return true;
        else if(token.text == "{") return this.looksLikeTypedBinder("{");
        else return false;
    }
    atEOF() { return this.peek().kind == TokenKind.eof; }
    atText(text: string) { return this.peek().text == text; }
    atKeyword(text: string) {
        const token = this.peek();
        return token.kind == TokenKind.keyword && token.text == text;
    }
    matchText(text: string) {
        if(!this.atText(text)) return false;
        this.advance();
        return true;
    }
    expectText(text: string): Token {
        if(!this.atText(text)) throw this.error(`Expected text "${text}"`);
        return this.advance();
    }
    expectKeyword(text: string): Token {
        if(!this.atKeyword(text)) throw this.error(`Expected keyword "${text}"`);
        return this.advance();
    }
    expectIdentifier(): Token {
        if(this.peek().kind != TokenKind.identifier) {
            throw this.error("Expected an identifier");
        }
        return this.advance();
    }
    expectKind(kind: TokenKind): Token {
        if(this.peek().kind != kind) throw new ParseError(`Expected ${TokenKind[kind]}`, this.peek().span);
        return this.advance();
    }
    peek(distance = 0) { return this.tokens[Math.min(this.position + distance, this.tokens.length - 1)]!; }
    previous() { return this.tokens[Math.max(0, this.position - 1)]!; }
    advance(): Token {
        const token = this.peek()
        if(token.kind != TokenKind.eof) this.position++;
        return token;
    }
    error(message: string) {
        return new ParseError(message, this.peek().span);
    }
}