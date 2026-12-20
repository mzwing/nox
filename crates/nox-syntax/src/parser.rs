//! Parser, ported from `syntax/parser.nra`

use std::sync::Arc;

use rustc_hash::{FxHashMap, FxHashSet};
use smol_str::{SmolStr, format_smolstr};

use crate::arena::{AstArena, ExprId, PatId, StmtId};
use crate::ast::{
    self, AliasDecl, Arg, ArrowExprData, Attribute, AttributeArgument, Block, CForStmtData,
    CallExprData, ConstDecl, Decl, DistinctDecl, DotUse, EnumDecl, Expr, ExternBlock, FieldDecl,
    FieldInit, FieldPattern, File, ForStmtData, FuncDecl, IfStmtData, ImplDecl, ImportDecl,
    ImportName, LoopReference, MapLitData, MatchArm, MatchExprData, NodeId, Param, PatCtorData,
    Pattern, Pos, SourceFacts, Stmt, StructDecl, StructLitData, TemplatePart, TemplatePartError,
    TestDecl, TraitDecl, TypeExpr, VarStmtData, VariantDecl, WhileStmtData, YieldBinding,
    YieldStmtData,
};
use crate::fixes::{self, Fix};
pub use crate::id_shift::shift_parsed_ids;
use crate::lexer::{self, LexError, Symbol, Token, TokenKind};
use crate::line_index::LineIndex;
use crate::trivia::{self, Collector, FOR_AWAIT_PAREN_TAG, Trivia, TriviaKey};

/// Lexical or syntactic diagnostic returned by the parser
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Diagnostic {
    /// Stable diagnostic code such as `E0047`
    pub code: &'static str,
    /// 1-based position where the error was reported
    pub pos: Pos,
    /// Human-readable error message
    pub message: String,
    /// Suggested quick fixes attached to this diagnostic
    pub fixes: Vec<Fix>,
}

/// Output of parsing a single Narra source file
#[derive(Clone, Debug)]
pub struct Parsed {
    /// Parsed AST, arena, imports, declarations, and source facts
    pub file: Arc<File>,
    /// Next unallocated `NodeId` after parsing this file
    pub next_id: NodeId,
    /// Lexed tokens with split `>>` restored for downstream tools
    pub tokens: Vec<Token>,
}

struct TypeParams {
    names: Vec<SmolStr>,
    bounds: Vec<Vec<TypeExpr>>,
    effects: Vec<SmolStr>,
    constants: Vec<SmolStr>,
}

struct TraitLists {
    implementations: Vec<TypeExpr>,
    derived: Vec<TypeExpr>,
}

struct IfBranch {
    start_index: usize,
    pos: Pos,
    condition: ExprId,
    then_block: Block,
}

struct TemplatePieces {
    parts: Vec<TemplatePart>,
    holes: Vec<ExprId>,
    literal_ids: Vec<NodeId>,
}

struct AttributeRow {
    name: &'static str,
    takes_arguments: bool,
    takes_text: bool,
}

struct Ident {
    name: SmolStr,
    pos: Pos,
}

const KNOWN_ATTRIBUTES: &[AttributeRow] = &[
    AttributeRow {
        name: "target",
        takes_arguments: true,
        takes_text: false,
    },
    AttributeRow {
        name: "trusted",
        takes_arguments: false,
        takes_text: false,
    },
    AttributeRow {
        name: "extern",
        takes_arguments: true,
        takes_text: true,
    },
    AttributeRow {
        name: "const",
        takes_arguments: false,
        takes_text: false,
    },
];

const MAX_DEPTH: i32 = 1600;
const NEST_COST: i32 = 2;

const BINARY_LEVELS: &[&[Symbol]] = &[
    &[Symbol::Or],
    &[Symbol::And],
    &[Symbol::EqualEqual, Symbol::NotEqual],
    &[
        Symbol::Less,
        Symbol::LessEqual,
        Symbol::Greater,
        Symbol::GreaterEqual,
    ],
    &[Symbol::Pipe],
    &[Symbol::Caret],
    &[Symbol::Ampersand],
    &[Symbol::ShiftLeft, Symbol::ShiftRight],
    &[Symbol::Plus, Symbol::Minus],
    &[Symbol::Star, Symbol::Slash, Symbol::Percent],
];

const IS_LEVEL: usize = 2;

const COMPOUND_OPERATORS: &[Symbol] = &[
    Symbol::Plus,
    Symbol::Minus,
    Symbol::Star,
    Symbol::Slash,
    Symbol::Percent,
    Symbol::Ampersand,
    Symbol::Pipe,
    Symbol::Caret,
    Symbol::ShiftLeft,
    Symbol::ShiftRight,
];

/// Formats a `Diagnostic` as `line:column: message`
#[must_use]
pub fn format_diagnostic(diagnostic: &Diagnostic) -> String {
    format!(
        "{}:{}: {}",
        diagnostic.pos.line, diagnostic.pos.column, diagnostic.message
    )
}

/// # Errors
/// Returns `Diagnostic` on the first lexical or syntactic error
pub fn parse(source: &str, first_id: NodeId) -> Result<Parsed, Diagnostic> {
    parse_arc(Arc::from(source), first_id)
}

/// Parses a pre-allocated `Arc<str>` source without cloning the buffer into `SourceFacts`
///
/// # Errors
/// Returns `Diagnostic` on the first lexical or syntactic error
pub fn parse_arc(source: Arc<str>, first_id: NodeId) -> Result<Parsed, Diagnostic> {
    parse_with_types_arc(source, first_id, &[])
}

/// # Errors
/// Returns `Diagnostic` on the first lexical or syntactic error
pub fn parse_with_types(
    source: &str,
    first_id: NodeId,
    known_types: &[SmolStr],
) -> Result<Parsed, Diagnostic> {
    parse_with_types_arc(Arc::from(source), first_id, known_types)
}

fn parse_with_types_arc(
    source: Arc<str>,
    first_id: NodeId,
    known_types: &[SmolStr],
) -> Result<Parsed, Diagnostic> {
    let tokens = lexer::lex(&source).map_err(split_lex_error)?;
    let mut arena = AstArena::with_capacity_for_source(source.len());
    let (next_id, tokens, facts, imports, declarations) = {
        let mut parser = Parser::new(&mut arena, tokens, first_id, known_types, false);
        let (imports, declarations) = parser.parse_file_parts();
        if let Some(diagnostic) = parser.failed {
            return Err(diagnostic);
        }
        parser.restore_split_tokens();
        (
            parser.next_id,
            parser.tokens,
            parser.facts,
            imports,
            declarations,
        )
    };
    Ok(build_parsed(
        arena,
        tokens,
        facts,
        imports,
        declarations,
        next_id,
        source,
    ))
}

fn build_parsed(
    mut arena: AstArena,
    mut tokens: Vec<Token>,
    facts: SourceFacts,
    imports: Vec<ImportDecl>,
    declarations: Vec<Decl>,
    next_id: NodeId,
    source: Arc<str>,
) -> Parsed {
    tokens.shrink_to_fit();
    let facts = finish_facts(&tokens, facts, source);
    arena.shrink_to_fit();
    Parsed {
        file: Arc::new(File {
            arena: Arc::new(arena),
            imports,
            declarations: Arc::from(declarations),
            facts,
        }),
        next_id,
        tokens,
    }
}

/// Appends parsed declarations and imports from `source` directly into `file`'s existing arena
///
/// # Errors
/// Returns `Diagnostic` on the first lexical or syntactic error, leaving `file` unchanged
pub fn parse_into_file(
    file: &mut File,
    next_id: NodeId,
    source: &str,
    known_types: &[SmolStr],
) -> Result<NodeId, Diagnostic> {
    let tokens = lexer::lex(source).map_err(split_lex_error)?;
    let arena = Arc::make_mut(&mut file.arena);
    let prev_exprs = arena.exprs().len();
    let prev_stmts = arena.stmts().len();
    let prev_patterns = arena.patterns().len();
    let mut parser = Parser::new(arena, tokens, next_id, known_types, false);
    let (imports, declarations) = parser.parse_file_parts();
    if let Some(diagnostic) = parser.failed {
        arena.truncate(prev_exprs, prev_stmts, prev_patterns);
        return Err(diagnostic);
    }
    let final_next_id = parser.next_id;
    let new_facts = parser.facts;
    arena.shrink_to_fit();
    file.imports.extend(imports);
    if !declarations.is_empty() {
        let mut merged = Vec::with_capacity(file.declarations.len() + declarations.len());
        merged.extend(file.declarations.iter().cloned());
        merged.extend(declarations);
        file.declarations = Arc::from(merged);
    }
    file.facts.name_positions.extend(new_facts.name_positions);
    file.facts.shorthand_ids.extend(new_facts.shorthand_ids);
    file.facts.call_ends.extend(new_facts.call_ends);
    file.facts.tagged_calls.extend(new_facts.tagged_calls);
    file.facts.value_ends.extend(new_facts.value_ends);
    file.facts.let_positions.extend(new_facts.let_positions);
    Ok(final_next_id)
}

/// # Errors
/// Returns `Diagnostic` on the first lexical or syntactic error
pub fn parse_with_trivia(source: &str, first_id: NodeId) -> Result<(Parsed, Trivia), Diagnostic> {
    let source_arc: Arc<str> = Arc::from(source);
    let (tokens, comments) = lexer::lex_with_comments(&source_arc).map_err(split_lex_error)?;
    let mut arena = AstArena::with_capacity_for_source(source_arc.len());
    let (trivia, next_id, tokens, facts, imports, declarations) = {
        let mut parser = Parser::new(&mut arena, tokens, first_id, &[], true);
        parser.collector.reserve_for_source(source_arc.len());
        let (imports, declarations) = parser.parse_file_parts();
        if let Some(diagnostic) = parser.failed {
            return Err(diagnostic);
        }
        parser.restore_split_tokens();
        let line_index = LineIndex::new(&source_arc);
        let trivia =
            trivia::build_trivia_owned(parser.collector, comments, &source_arc, &line_index);
        (
            trivia,
            parser.next_id,
            parser.tokens,
            parser.facts,
            imports,
            declarations,
        )
    };
    Ok((
        build_parsed(
            arena,
            tokens,
            facts,
            imports,
            declarations,
            next_id,
            source_arc,
        ),
        trivia,
    ))
}

/// Formats `text` as a Go double-quoted string literal escaping control and invisible Unicode characters
#[must_use]
pub fn quote_go(text: &str) -> String {
    let mut out = String::with_capacity(text.len() + 2);
    out.push('"');
    for character in text.chars() {
        let code = character as u32;
        match character {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\u{7}' => out.push_str("\\a"),
            '\u{8}' => out.push_str("\\b"),
            '\u{c}' => out.push_str("\\f"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\u{b}' => out.push_str("\\v"),
            _ if code < 0x20 || code == 0x7f => {
                out.push_str("\\x");
                out.push_str(&lexer::hex(code, 2));
            }
            _ if not_printable(code) => {
                out.push_str("\\u");
                out.push_str(&lexer::hex(code, 4));
            }
            _ => out.push(character),
        }
    }
    out.push('"');
    out
}

const fn not_printable(code: u32) -> bool {
    (code >= 0x80 && code <= 0xa0)
        || code == 0xad
        || code == 0x1680
        || (code >= 0x2000 && code <= 0x200f)
        || (code >= 0x2028 && code <= 0x202f)
        || (code >= 0x205f && code <= 0x2064)
        || code == 0x3000
        || code == 0xfeff
}

fn split_lex_error(error: LexError) -> Diagnostic {
    Diagnostic {
        code: error.code,
        pos: Pos {
            line: error.line,
            column: error.column,
        },
        message: error.message,
        fixes: error.fixes,
    }
}

const fn is_name_start_byte(byte: u8) -> bool {
    byte.is_ascii_alphabetic() || byte == b'_'
}

const fn is_name_byte(byte: u8) -> bool {
    is_name_start_byte(byte) || byte.is_ascii_digit()
}

fn mark_template_dots(names: &mut FxHashSet<SmolStr>, text: &str) {
    let bytes = text.as_bytes();
    let count = bytes.len();
    let mut index = 0_usize;
    while index < count {
        if !is_name_start_byte(bytes[index]) {
            index += 1;
            continue;
        }
        let mut end = index;
        while end < count && is_name_byte(bytes[end]) {
            end += 1;
        }
        if end < count && bytes[end] == b'.' {
            names.insert(SmolStr::new(&text[index..end]));
            index = end + 1;
        } else {
            index = end;
        }
    }
}

fn is_blank_range(bytes: &[u8], first: usize, end: usize) -> bool {
    bytes[first..end]
        .iter()
        .all(|&byte| matches!(byte, 32 | 9 | 13 | 11 | 12))
}

const fn find_line_end(bytes: &[u8], first: usize) -> usize {
    let mut end = first;
    while end < bytes.len() && bytes[end] != b'\n' {
        end += 1;
    }
    end
}

fn find_header_line(source: &str) -> i32 {
    let bytes = source.as_bytes();
    let mut header = 1;
    let mut line_start = 0_usize;
    let mut line_number = 1;
    while line_start + 1 < bytes.len() && bytes[line_start] == b'/' && bytes[line_start + 1] == b'/'
    {
        let line_end = find_line_end(bytes, line_start);
        if line_end >= bytes.len() {
            break;
        }
        let next_start = line_end + 1;
        if is_blank_range(bytes, next_start, find_line_end(bytes, next_start)) {
            header = line_number + 1;
        }
        line_start = next_start;
        line_number += 1;
    }
    header
}

fn finish_facts(tokens: &[Token], mut facts: SourceFacts, source: Arc<str>) -> SourceFacts {
    let mut in_template = FxHashSet::default();
    let mut dot_uses: FxHashMap<SmolStr, Vec<DotUse>> = FxHashMap::default();
    for (index, token) in tokens.iter().enumerate() {
        if token.kind == TokenKind::TokTemplate {
            mark_template_dots(&mut in_template, &token.text);
        }
        if token.kind != TokenKind::TokIdent || index + 1 >= tokens.len() {
            continue;
        }
        let next = &tokens[index + 1];
        if next.symbol != Symbol::Dot {
            continue;
        }
        if index > 0 && tokens[index - 1].symbol == Symbol::Dot {
            continue;
        }
        let member = if index + 2 < tokens.len() && tokens[index + 2].kind == TokenKind::TokIdent {
            tokens[index + 2].text.clone()
        } else {
            SmolStr::new_static("")
        };
        dot_uses
            .entry(token.text.clone())
            .or_default()
            .push(DotUse {
                pos: token_pos(token),
                member,
            });
    }
    collect_referenced_names(&mut facts.referenced, tokens);
    let header = find_header_line(&source);
    SourceFacts {
        source,
        header,
        in_template,
        dot_uses,
        ..facts
    }
}

fn collect_referenced_names(names: &mut FxHashSet<SmolStr>, tokens: &[Token]) {
    let mut in_import = false;
    for (index, token) in tokens.iter().enumerate() {
        if token.symbol == Symbol::KeywordImport {
            in_import = true;
            continue;
        }
        if in_import {
            in_import = token.kind != TokenKind::TokString;
            continue;
        }
        if token.kind != TokenKind::TokIdent {
            continue;
        }
        if index > 0 && tokens[index - 1].symbol == Symbol::Dot {
            continue;
        }
        names.insert(token.text.clone());
    }
}

const fn token_pos(token: &Token) -> Pos {
    Pos {
        line: token.line,
        column: token.column,
    }
}

struct Parser<'arena, 'types> {
    arena: &'arena mut AstArena,
    tokens: Vec<Token>,
    index: usize,
    next_id: NodeId,
    failed: Option<Diagnostic>,
    ternary_ids: FxHashSet<NodeId>,
    collector: Collector,
    type_names: Vec<SmolStr>,
    known_types: &'types [SmolStr],
    facts: SourceFacts,
    result_function: bool,
    statement_start: Option<usize>,
    for_head: bool,
    contract_pattern: bool,
    split_index: Option<usize>,
    split_positions: Vec<usize>,
    depth: i32,
    height: i32,
    paren_closers: Vec<Option<usize>>,
}

impl<'arena, 'types> Parser<'arena, 'types> {
    fn new(
        arena: &'arena mut AstArena,
        tokens: Vec<Token>,
        first_id: NodeId,
        known_types: &'types [SmolStr],
        keep_trivia: bool,
    ) -> Self {
        Self {
            arena,
            tokens,
            index: 0,
            next_id: first_id,
            failed: None,
            ternary_ids: FxHashSet::default(),
            collector: trivia::create_collector(keep_trivia),
            type_names: Vec::new(),
            known_types,
            facts: ast::create_empty_facts(),
            result_function: false,
            statement_start: None,
            for_head: false,
            contract_pattern: false,
            split_index: None,
            split_positions: Vec::new(),
            depth: 0,
            height: 0,
            paren_closers: Vec::new(),
        }
    }

    fn alloc_expr(&mut self, expr: Expr) -> ExprId {
        self.arena.alloc_expr(expr)
    }

    fn alloc_stmt(&mut self, stmt: Stmt) -> StmtId {
        self.arena.alloc_stmt(stmt)
    }

    fn alloc_pattern(&mut self, pattern: Pattern) -> PatId {
        self.arena.alloc_pattern(pattern)
    }

    fn dummy_expr(&mut self) -> ExprId {
        self.alloc_expr(create_dummy_expr())
    }

    fn dummy_stmt(&mut self) -> StmtId {
        self.alloc_stmt(Stmt::BlockStmt(Box::default()))
    }

    fn dummy_pattern(&mut self) -> PatId {
        self.alloc_pattern(create_dummy_pattern())
    }

    fn restore_split_tokens(&mut self) {
        for index in self.split_positions.drain(..) {
            let token = &mut self.tokens[index];
            token.text = SmolStr::new_static(">>");
            token.column -= 1;
            token.start -= 1;
            token.symbol = Symbol::ShiftRight;
        }
    }

    fn get_call_end(&self) -> Pos {
        fixes::move_column(token_pos(&self.tokens[self.index - 1]), 1)
    }

    fn get_end_pos(&self) -> Pos {
        if self.collector.enabled
            && self.split_index == Some(self.index)
            && let Some(rest) = self.tokens.get(self.index)
        {
            return Pos {
                line: rest.line,
                column: rest.column,
            };
        }
        let mut idx = self.index;
        while idx > 0 && self.tokens[idx - 1].kind == TokenKind::TokNewline {
            idx -= 1;
        }
        if idx == 0 {
            return Pos::default();
        }
        let token = &self.tokens[idx - 1];
        Pos {
            line: token.end_line,
            column: token.end_column,
        }
    }

    fn note_key(&mut self, key: TriviaKey, start_index: usize) {
        if self.collector.enabled && self.is_ok() {
            let start = token_pos(&self.tokens[start_index]);
            let end = self.get_end_pos();
            trivia::note_node(&mut self.collector, key, start, end);
        }
    }

    fn note_expr(&mut self, start_index: usize, expression: ExprId) {
        if self.collector.enabled && self.is_ok() {
            let id = self.arena[expression].id();
            self.note_key(TriviaKey::id(id), start_index);
        }
    }

    fn note_type(&mut self, start_index: usize, ty: &TypeExpr) {
        if self.collector.enabled && self.is_ok() {
            self.note_key(TriviaKey::pos(b't', ty.pos), start_index);
        }
    }

    const fn is_ok(&self) -> bool {
        self.failed.is_none()
    }

    #[cold]
    #[inline(never)]
    fn fail_nesting(&mut self, start_index: usize) {
        let pos = token_pos(&self.tokens[start_index]);
        self.fail_at(
            pos,
            "E0048",
            format!(
                "this code is nested too deeply: at most {} levels of nesting; split it into smaller parts",
                MAX_DEPTH / NEST_COST
            ),
        );
    }

    fn enter_node(&mut self, cost: i32) -> i32 {
        self.depth += cost;
        if self.depth > MAX_DEPTH && self.is_ok() {
            let index = self.index;
            self.fail_nesting(index);
        }
        let outer_height = self.height;
        self.height = 0;
        outer_height
    }

    fn leave_node(&mut self, outer_height: i32, cost: i32, start_index: usize) {
        self.depth -= cost;
        let height = self.height + cost;
        self.height = height.max(outer_height);
        if self.height > MAX_DEPTH && self.is_ok() {
            self.fail_nesting(start_index);
        }
    }

    #[cold]
    #[inline(never)]
    fn fail_at(&mut self, pos: Pos, code: &'static str, message: impl Into<String>) {
        self.fail_at_fix(pos, code, Vec::new(), message);
    }

    #[cold]
    #[inline(never)]
    fn fail_at_fix(
        &mut self,
        pos: Pos,
        code: &'static str,
        fixes: Vec<Fix>,
        message: impl Into<String>,
    ) {
        if self.failed.is_some() {
            return;
        }
        let token = self.current_token();
        if token.symbol == Symbol::Semicolon && !self.for_head && token_pos(token) == pos {
            self.failed = Some(Diagnostic {
                code: "E0003",
                pos,
                message: String::from(
                    "semicolons are not used; end the statement with a line break",
                ),
                fixes: fixes::build_semicolon_to_comma_fix(pos),
            });
            return;
        }
        self.failed = Some(Diagnostic {
            code,
            pos,
            message: message.into(),
            fixes,
        });
    }

    #[cold]
    #[inline(never)]
    fn fail_here(&mut self, code: &'static str, message: impl Into<String>) {
        let pos = token_pos(self.current_token());
        self.fail_at(pos, code, message);
    }

    #[cold]
    #[inline(never)]
    fn fail_found(&mut self, code: &'static str, message: &str) {
        let token = self.current_token();
        let pos = token_pos(token);
        let desc = describe_token(token);
        self.fail_at(pos, code, format!("{message}, found {desc}"));
    }

    const fn new_id(&mut self) -> NodeId {
        let id = self.next_id;
        self.next_id += 1;
        id
    }

    fn current_token(&self) -> &Token {
        &self.tokens[self.index]
    }

    fn peek_token(&self, offset: usize) -> &Token {
        self.tokens
            .get(self.index + offset)
            .unwrap_or_else(|| &self.tokens[self.tokens.len() - 1])
    }

    const fn advance(&mut self) {
        if self.index + 1 < self.tokens.len() {
            self.index += 1;
        }
    }

    fn advance_pos(&mut self) -> Pos {
        let pos = token_pos(&self.tokens[self.index]);
        self.advance();
        pos
    }

    fn advance_text(&mut self) -> SmolStr {
        let text = self.tokens[self.index].text.clone();
        self.advance();
        text
    }

    fn advance_ident(&mut self) -> Ident {
        let token = &self.tokens[self.index];
        let ident = Ident {
            name: token.text.clone(),
            pos: token_pos(token),
        };
        self.advance();
        ident
    }

    fn is_at(&self, symbol: Symbol) -> bool {
        self.tokens[self.index].symbol == symbol
    }

    fn accept(&mut self, symbol: Symbol) -> bool {
        if self.is_at(symbol) {
            self.advance();
            return true;
        }
        false
    }

    fn expect(&mut self, symbol: Symbol) -> Pos {
        if !self.is_at(symbol) {
            let token = self.current_token();
            let pos = token_pos(token);
            let desc = describe_token(token);
            self.fail_at(
                pos,
                "E0011",
                format!("expected \"{}\", found {desc}", symbol.as_str()),
            );
            return pos;
        }
        self.advance_pos()
    }

    fn expect_ident(&mut self) -> Ident {
        let token = self.current_token();
        let pos = token_pos(token);
        if token.kind != TokenKind::TokIdent {
            let desc = describe_token(token);
            self.fail_at(pos, "E0012", format!("expected a name, found {desc}"));
            return Ident {
                name: SmolStr::new_static(""),
                pos,
            };
        }
        let name = token.text.clone();
        if name == "this" {
            self.fail_at(
                pos,
                "E0928",
                "there is no `this`; pass the value as a parameter",
            );
        }
        self.advance();
        Ident { name, pos }
    }

    fn is_word(&self, word: &str) -> bool {
        let token = self.current_token();
        token.kind == TokenKind::TokIdent && token.text == word
    }

    fn skip_newlines(&mut self) {
        while self.current_token().kind == TokenKind::TokNewline {
            self.advance();
        }
    }

    fn end_statement(&mut self) {
        let token = self.current_token();
        if token.kind == TokenKind::TokNewline {
            self.skip_newlines();
        } else if token.symbol == Symbol::RightBrace || token.kind == TokenKind::TokEof {
        } else {
            let pos = token_pos(token);
            let desc = describe_token(token);
            self.fail_at(
                pos,
                "E0013",
                format!("expected the end of the statement, found {desc}"),
            );
        }
    }

    fn end_type_decl(&mut self) {
        if self.index > 0 {
            let previous = &self.tokens[self.index - 1];
            let current = self.current_token();
            if previous.symbol == Symbol::Greater && current.line > previous.line {
                return;
            }
        }
        self.end_statement();
    }

    fn report_habit_word(&mut self, token_index: usize) {
        let token = &self.tokens[token_index];
        let pos = token_pos(token);
        let next = self
            .tokens
            .get(token_index + 1)
            .unwrap_or_else(|| &self.tokens[self.tokens.len() - 1]);
        let next_kind = next.kind;
        let next_symbol = next.symbol;
        let next_pos = token_pos(next);
        let next_is_throw_operand = is_throw_operand(next);
        match token.text.as_str() {
            "this" => self.fail_at(
                pos,
                "E0928",
                "there is no `this`; pass the value as a parameter",
            ),
            "new" if next_kind == TokenKind::TokIdent => self.fail_at(
                pos,
                "E0925",
                "there is no `new`; write a struct literal such as `Name { field: value }`, or call a function",
            ),
            "try" if next_symbol == Symbol::LeftBrace => self.fail_at(
                pos,
                "E0926",
                "there is no `try` or `catch`; return a `Result` and check it with `is Err` or `match`",
            ),
            "throw" if next_is_throw_operand => {
                let mut fixes = Vec::new();
                if self.result_function
                    && self.is_statement_start()
                    && let Some(end) = self.speculate_expression()
                {
                    fixes.push(fixes::create_fix(
                        "return an Err",
                        vec![
                            fixes::create_edit(pos, next_pos, "return Err("),
                            fixes::insert_at(end, ")"),
                        ],
                    ));
                }
                self.fail_at_fix(
                    pos,
                    "E0927",
                    fixes,
                    "there is no `throw`; return `Err(value)`, or call `panic` for a bug",
                );
            }
            _ => {}
        }
    }

    fn is_statement_start(&self) -> bool {
        if self.index < 2 {
            return false;
        }
        let before = &self.tokens[self.index - 2];
        before.kind == TokenKind::TokNewline
            || matches!(before.symbol, Symbol::LeftBrace | Symbol::RightBrace)
    }

    fn speculate_expression(&mut self) -> Option<Pos> {
        let saved_index = self.index;
        let saved_id = self.next_id;
        let saved_exprs = self.arena.exprs().len();
        let saved_stmts = self.arena.stmts().len();
        let saved_patterns = self.arena.patterns().len();
        self.parse_expr();
        let mut end = None;
        if self.is_ok() {
            let last = &self.tokens[self.index - 1];
            let after = self.current_token();
            if after.kind == TokenKind::TokNewline || after.symbol == Symbol::RightBrace {
                end = Some(Pos {
                    line: last.end_line,
                    column: last.end_column,
                });
            }
        }
        self.index = saved_index;
        self.next_id = saved_id;
        self.arena
            .truncate(saved_exprs, saved_stmts, saved_patterns);
        self.failed = None;
        end
    }

    fn parse_file_parts(&mut self) -> (Vec<ImportDecl>, Vec<Decl>) {
        let mut imports = Vec::new();
        let mut declarations = Vec::new();
        self.skip_newlines();
        while self.is_ok() && self.is_at(Symbol::KeywordImport) {
            imports.push(self.parse_import());
            self.skip_newlines();
        }
        while self.is_ok() && self.current_token().kind != TokenKind::TokEof {
            self.type_names.clear();
            let start_index = self.index;
            let attributes = self.parse_attribute_list();
            if self.is_extern_block_start() {
                for member in self.parse_extern_block(&attributes, start_index) {
                    declarations.push(Decl::Func(Arc::new(member)));
                }
            } else {
                declarations.push(self.parse_decl_with_attributes(attributes, start_index));
            }
            self.skip_newlines();
        }
        (imports, declarations)
    }

    fn parse_import(&mut self) -> ImportDecl {
        let start_index = self.index;
        let pos = self.expect(Symbol::KeywordImport);
        let mut alias = SmolStr::new_static("");
        let mut alias_pos = Pos::default();
        let mut names = Vec::new();
        if self.accept(Symbol::Star) {
            self.expect(Symbol::KeywordAs);
            let alias_ident = self.expect_ident();
            alias = alias_ident.name;
            alias_pos = alias_ident.pos;
        } else if self.accept(Symbol::LeftBrace) {
            self.skip_newlines();
            while self.is_ok() && !self.is_at(Symbol::RightBrace) {
                let name_ident = self.expect_ident();
                let (local, end) = if self.accept(Symbol::KeywordAs) {
                    let local_ident = self.expect_ident();
                    let end = fixes::move_column(
                        local_ident.pos,
                        i32::try_from(local_ident.name.chars().count()).unwrap_or(i32::MAX),
                    );
                    (local_ident.name, end)
                } else {
                    let end = fixes::move_column(
                        name_ident.pos,
                        i32::try_from(name_ident.name.chars().count()).unwrap_or(i32::MAX),
                    );
                    (name_ident.name.clone(), end)
                };
                names.push(ImportName {
                    pos: name_ident.pos,
                    name: name_ident.name,
                    local,
                    end,
                });
                self.skip_newlines();
                if !self.accept(Symbol::Comma) {
                    break;
                }
                self.skip_newlines();
            }
            self.skip_newlines();
            self.expect(Symbol::RightBrace);
        } else {
            let at = token_pos(self.current_token());
            let mut fixes = Vec::new();
            if self.current_token().kind == TokenKind::TokIdent {
                fixes.push(fixes::create_fix(
                    "import the module as a namespace",
                    vec![fixes::insert_at(at, "* as ")],
                ));
            }
            self.fail_at_fix(
                at,
                "E0014",
                fixes,
                "use `import * as Name from \"path\"` or `import { a, b } from \"path\"`; there are no default imports",
            );
        }
        self.expect(Symbol::KeywordFrom);
        let path = if self.current_token().kind == TokenKind::TokString {
            self.advance_text()
        } else {
            self.fail_here("E0015", "expected a module path string");
            SmolStr::new_static("")
        };
        self.end_statement();
        if self.collector.enabled {
            self.note_key(TriviaKey::pos(b'i', pos), start_index);
        }
        ImportDecl {
            pos,
            alias,
            alias_pos,
            names,
            path: path.clone(),
            written_path: path,
        }
    }

    fn is_fields_only_body(&self) -> bool {
        let name = self.peek_token(1);
        let open = self.peek_token(2);
        if name.kind != TokenKind::TokIdent || open.symbol != Symbol::LeftBrace {
            return false;
        }
        let mut offset = 3_usize;
        loop {
            while self.peek_token(offset).kind == TokenKind::TokNewline {
                offset += 1;
            }
            let field = self.peek_token(offset);
            if field.symbol == Symbol::RightBrace {
                return true;
            }
            let colon = self.peek_token(offset + 1);
            if field.kind != TokenKind::TokIdent || colon.symbol != Symbol::Colon {
                return false;
            }
            offset += 2;
            while self.peek_token(offset).kind != TokenKind::TokNewline {
                let part = self.peek_token(offset);
                if part.kind == TokenKind::TokEof {
                    return false;
                }
                if matches!(
                    part.symbol,
                    Symbol::Semicolon
                        | Symbol::Comma
                        | Symbol::LeftBrace
                        | Symbol::RightBrace
                        | Symbol::Question
                        | Symbol::LeftParen
                        | Symbol::Equals
                ) {
                    return false;
                }
                offset += 1;
            }
        }
    }

    fn parse_decl_with_attributes(
        &mut self,
        attributes: Vec<Attribute>,
        start_index: usize,
    ) -> Decl {
        let body = self.parse_decl_body();
        let declaration = self.add_attributes(body, attributes);
        if self.collector.enabled {
            self.note_key(TriviaKey::pos(b'd', declaration.pos()), start_index);
        }
        declaration
    }

    fn parse_attribute_list(&mut self) -> Vec<Attribute> {
        let mut attributes: Vec<Attribute> = Vec::new();
        while self.is_ok() && self.is_at(Symbol::At) {
            let written = self.parse_attribute();
            self.skip_newlines();
            if self.collector.enabled && self.is_ok() {
                let key = TriviaKey::pos(b'@', written.pos);
                let end = token_pos(self.current_token());
                trivia::note_node(&mut self.collector, key, written.pos, end);
            }
            if self.is_ok() && attributes.iter().any(|attr| attr.name == written.name) {
                self.fail_at(
                    written.pos,
                    "E0990",
                    format!(
                        "`@{}` is written once, before a function declaration",
                        written.name
                    ),
                );
            }
            attributes.push(written);
        }
        attributes
    }

    fn add_attributes(&mut self, declaration: Decl, attributes: Vec<Attribute>) -> Decl {
        if attributes.is_empty() {
            return declaration;
        }
        if let Decl::Func(func_decl) = declaration {
            self.reject_extern_attribute(&attributes);
            let mut updated = (*func_decl).clone();
            updated.attributes = attributes;
            return Decl::Func(Arc::new(updated));
        }
        let first = &attributes[0];
        self.fail_at(
            first.pos,
            "E0990",
            format!(
                "`@{}` is written once, before a function declaration",
                first.name
            ),
        );
        declaration
    }

    fn reject_extern_attribute(&mut self, attributes: &[Attribute]) {
        for attribute in attributes {
            if attribute.name == "extern" {
                self.fail_at(
                    attribute.pos,
                    "E1000",
                    "@extern is written on a function inside an `extern { } from` block",
                );
            }
        }
    }

    fn is_extern_block_start(&self) -> bool {
        self.is_word("extern") && self.peek_token(1).symbol == Symbol::LeftBrace
    }

    fn parse_extern_block(
        &mut self,
        attributes: &[Attribute],
        start_index: usize,
    ) -> Vec<FuncDecl> {
        let mut targets = Vec::new();
        for attribute in attributes {
            if self.is_ok() && attribute.name != "target" {
                self.fail_at(
                    attribute.pos,
                    "E1000",
                    format!(
                        "@{} is not written before an extern block; only @target is",
                        attribute.name
                    ),
                );
            }
            targets.push(attribute.clone());
        }
        let pos = self.advance_pos();
        self.expect(Symbol::LeftBrace);
        self.skip_newlines();
        let mut members = Vec::new();
        while self.is_ok() && !self.is_at(Symbol::RightBrace) {
            members.push(self.parse_extern_member());
            self.skip_newlines();
        }
        if self.is_ok() && members.is_empty() {
            self.fail_at(
                pos,
                "E1000",
                "an extern block declares at least one C function",
            );
        }
        let close_index = self.index;
        let end = self.expect(Symbol::RightBrace);
        if self.collector.enabled {
            self.note_key(TriviaKey::pos(b'r', end), close_index);
        }
        let from_index = self.index;
        if self.is_ok() && !self.accept(Symbol::KeywordFrom) {
            self.fail_found("E1000", "an extern block ends with `from \"library\"`");
        }
        let (library_pos, library_kind, library_text) = {
            let token = self.current_token();
            (token_pos(token), token.kind, token.text.clone())
        };
        if self.collector.enabled {
            self.note_key(TriviaKey::pos(b'k', library_pos), from_index);
        }
        if self.is_ok() && library_kind != TokenKind::TokString {
            self.fail_found("E1000", "an extern block ends with `from \"library\"`");
        }
        if self.is_ok() {
            let library_index = self.index;
            self.advance();
            if self.collector.enabled {
                self.note_key(TriviaKey::pos(b'l', library_pos), library_index);
            }
            if ast::is_c_file_path(&library_text) {
                if !library_text.ends_with(".c") {
                    self.fail_at(
                        library_pos,
                        "E1000",
                        format!(
                            "{} is not a C file; a path in `from` ends with .c",
                            quote_go(&library_text)
                        ),
                    );
                }
            } else if !is_library_name(&library_text) && !ast::is_package_file_path(&library_text) {
                self.fail_at(
                    library_pos,
                    "E1000",
                    format!(
                        "{} is not a library name; write the name cc takes after -l, such as \"m\"",
                        quote_go(&library_text)
                    ),
                );
            }
        }
        if self.collector.enabled {
            self.note_key(TriviaKey::pos(b'x', pos), start_index);
        }
        let block = Arc::new(ExternBlock {
            pos,
            end,
            library: library_text,
            library_pos,
            attributes: targets.clone(),
        });
        members
            .into_iter()
            .map(|mut member| {
                let mut member_attributes = targets.clone();
                member_attributes.extend(member.attributes);
                member.attributes = member_attributes;
                member.extern_block = Some(Arc::clone(&block));
                member
            })
            .collect()
    }

    fn parse_extern_member(&mut self) -> FuncDecl {
        let start_index = self.index;
        let attributes = self.parse_attribute_list();
        for attribute in &attributes {
            if self.is_ok() && attribute.name != "extern" {
                self.fail_at(
                    attribute.pos,
                    "E1000",
                    format!(
                        "@{} is not written on a function of an extern block; only @extern is",
                        attribute.name
                    ),
                );
            }
        }
        let exported = self.accept(Symbol::KeywordExport);
        if self.is_ok() && !self.is_at(Symbol::KeywordFunction) {
            self.fail_found("E1000", "an extern block holds only function signatures");
        }
        let mut header = self.parse_func_header(exported);
        if self.is_ok() && (header.generator || !header.type_parameters.is_empty()) {
            self.fail_at(
                header.pos,
                "E1000",
                format!(
                    "{} in an extern block cannot be generic or a generator",
                    header.name
                ),
            );
        }
        if self.is_ok() && !header.effects.is_empty() {
            self.fail_at(
                header.pos,
                "E1000",
                format!(
                    "{} in an extern block has the unsafe effect already; remove `uses`",
                    header.name
                ),
            );
        }
        if self.is_ok() && self.is_at(Symbol::LeftBrace) {
            self.fail_here(
                "E1000",
                format!(
                    "{} in an extern block has no body; the C library provides it",
                    header.name
                ),
            );
        }
        let next = self.current_token();
        let at_end = next.symbol == Symbol::RightBrace
            || next.kind == TokenKind::TokNewline
            || (self.index > 0 && next.line > self.tokens[self.index - 1].end_line);
        if self.is_ok() && !at_end {
            self.fail_found("E0013", "expected the end of the statement");
        }
        if self.collector.enabled {
            self.note_key(TriviaKey::pos(b'd', header.pos), start_index);
        }
        header.effects = vec![SmolStr::new_static("unsafe")];
        header.attributes = attributes;
        header
    }

    fn parse_decl_body(&mut self) -> Decl {
        let exported = self.accept(Symbol::KeywordExport);
        if let Some(declaration) = self.parse_opaque_or_distinct(exported) {
            return declaration;
        }
        if self.is_word("type") && self.peek_token(1).kind == TokenKind::TokIdent {
            return Decl::Alias(Arc::new(self.parse_alias_decl(exported)));
        }
        if self.is_at(Symbol::KeywordFunction) {
            return Decl::Func(Arc::new(self.parse_func_decl(exported)));
        }
        if self.is_at(Symbol::KeywordAsync) {
            return Decl::Func(Arc::new(self.parse_async_func_decl(exported)));
        }
        if self.is_at(Symbol::KeywordConst) {
            return Decl::Const(Arc::new(self.parse_const_decl(exported)));
        }
        if self.is_at(Symbol::KeywordStruct) {
            return Decl::Struct(Arc::new(self.parse_struct_decl(exported)));
        }
        if self.is_at(Symbol::KeywordEnum) {
            return Decl::Enum(Arc::new(self.parse_enum_decl(exported)));
        }
        if self.is_at(Symbol::KeywordTrait) {
            return Decl::Trait(Arc::new(self.parse_trait_decl(exported)));
        }
        if self.is_at(Symbol::KeywordImplement) {
            if exported {
                self.fail_here(
                    "E0016",
                    "implement blocks cannot be exported; export the trait and the type",
                );
            }
            return Decl::Impl(Arc::new(self.parse_impl_decl()));
        }
        if self.is_at(Symbol::KeywordTest) {
            if exported {
                self.fail_here("E0017", "tests cannot be exported");
            }
            let pos = self.advance_pos();
            let name = if self.current_token().kind == TokenKind::TokString {
                self.advance_text()
            } else {
                self.fail_here("E0018", "expected the test name as a string");
                SmolStr::new_static("")
            };
            return Decl::Test(Arc::new(TestDecl {
                pos,
                name,
                body: self.parse_block(),
            }));
        }
        let (kind, pos, end) = {
            let token = self.current_token();
            (
                token.kind,
                token_pos(token),
                Pos {
                    line: token.end_line,
                    column: token.end_column,
                },
            )
        };
        if kind == TokenKind::TokIdent && (self.is_word("class") || self.is_word("interface")) {
            let is_class = self.is_word("class");
            let mut fixes = Vec::new();
            if self.is_fields_only_body() {
                fixes.push(fixes::create_fix(
                    "use struct",
                    vec![fixes::create_edit(pos, end, "struct")],
                ));
            }
            if is_class {
                self.fail_at_fix(
                    pos,
                    "E0923",
                    fixes,
                    "there is no `class`; use a `struct` and functions in a module",
                );
            } else {
                self.fail_at_fix(
                    pos,
                    "E0924",
                    fixes,
                    "there is no `interface`; use a `struct` for data or a `trait` for behavior",
                );
            }
        }
        let desc = describe_token(self.current_token());
        self.fail_at(
            pos,
            "E0019",
            format!("expected a declaration, found {desc}"),
        );
        Decl::Test(Arc::new(TestDecl {
            pos: Pos::default(),
            name: SmolStr::new_static(""),
            body: Block::default(),
        }))
    }

    fn parse_attribute(&mut self) -> Attribute {
        let pos = self.expect(Symbol::At);
        let name_ident = if self.is_at(Symbol::KeywordConst) {
            self.advance_ident()
        } else {
            self.expect_ident()
        };
        let mut takes_arguments = false;
        let mut takes_text = false;
        if self.is_ok() {
            if let Some(row) = KNOWN_ATTRIBUTES.iter().find(|r| r.name == name_ident.name) {
                takes_arguments = row.takes_arguments;
                takes_text = row.takes_text;
            } else {
                self.fail_at(
                    name_ident.pos,
                    "E0990",
                    format!(
                        "unknown attribute @{}; the known attributes are {}",
                        name_ident.name,
                        describe_known_attributes()
                    ),
                );
            }
        }
        let mut arguments = Vec::new();
        if !takes_arguments {
            return Attribute {
                pos,
                name: name_ident.name,
                has_parentheses: false,
                arguments,
            };
        }
        self.expect(Symbol::LeftParen);
        if takes_text {
            let text_token_kind = self.current_token().kind;
            if self.is_ok() && text_token_kind != TokenKind::TokString {
                self.fail_found(
                    "E0990",
                    &format!(
                        "@{} takes one string, as in @{}(\"name\")",
                        name_ident.name, name_ident.name
                    ),
                );
            }
            if self.is_ok() {
                let text_pos = token_pos(self.current_token());
                let text_value = self.advance_text();
                arguments.push(AttributeArgument {
                    pos: text_pos,
                    name: SmolStr::new_static(""),
                    type_name: SmolStr::new_static(""),
                    type_pos: text_pos,
                    variant: SmolStr::new_static(""),
                    text: Some(text_value),
                });
            }
            self.expect(Symbol::RightParen);
            return Attribute {
                pos,
                name: name_ident.name,
                has_parentheses: true,
                arguments,
            };
        }
        while self.is_ok() && !self.is_at(Symbol::RightParen) {
            let argument = self.expect_ident();
            self.expect(Symbol::Equals);
            let type_pos = token_pos(self.current_token());
            let mut type_name = String::new();
            let mut variant = self.expect_ident().name;
            while self.is_ok() && self.accept(Symbol::Dot) {
                if !type_name.is_empty() {
                    type_name.push('.');
                }
                type_name.push_str(&variant);
                variant = self.expect_ident().name;
            }
            if self.is_ok() && type_name.is_empty() {
                self.fail_at(
                    type_pos,
                    "E0990",
                    format!(
                        "@{} {} takes a variant such as Os.Windows",
                        name_ident.name, argument.name
                    ),
                );
            }
            if self.is_ok() {
                arguments.push(AttributeArgument {
                    pos: argument.pos,
                    name: argument.name,
                    type_name: SmolStr::new(type_name),
                    type_pos,
                    variant,
                    text: None,
                });
            }
            if !self.accept(Symbol::Comma) {
                break;
            }
        }
        self.expect(Symbol::RightParen);
        Attribute {
            pos,
            name: name_ident.name,
            has_parentheses: true,
            arguments,
        }
    }

    fn parse_opaque_or_distinct(&mut self, exported: bool) -> Option<Decl> {
        let opaque = if self.is_word("opaque") {
            if !exported {
                self.fail_here(
                    "E0043",
                    "only an exported type can be opaque; write `export opaque`",
                );
            }
            self.advance();
            true
        } else {
            false
        };
        if self.is_at(Symbol::KeywordStruct) && opaque {
            let mut decl = self.parse_struct_decl(exported);
            decl.opaque = true;
            return Some(Decl::Struct(Arc::new(decl)));
        }
        if self.is_word("distinct") {
            let pos = self.advance_pos();
            if !self.is_word("type") {
                self.fail_found("E0044", "expected `type` after `distinct`");
            }
            self.advance();
            let name = self.expect_ident().name;
            self.expect(Symbol::Equals);
            let base = self.parse_type();
            let trait_lists = self.parse_trait_lists();
            let refinement = self.parse_refinement();
            self.end_type_decl();
            return Some(Decl::Distinct(Arc::new(DistinctDecl {
                pos,
                name,
                exported,
                opaque,
                base,
                implementations: trait_lists.implementations,
                derived: trait_lists.derived,
                refinement,
            })));
        }
        if opaque {
            self.fail_found(
                "E0045",
                "expected `struct` or `distinct type` after `opaque`",
            );
        }
        None
    }

    fn parse_refinement(&mut self) -> Vec<PatId> {
        let mut items = Vec::new();
        let mut offset = 0_usize;
        while self.peek_token(offset).kind == TokenKind::TokNewline {
            offset += 1;
        }
        if !is_requires_word(self.peek_token(offset)) {
            return items;
        }
        self.skip_newlines();
        let requires_index = self.index;
        let mut previous_end_line = self.current_token().end_line;
        self.advance();
        while self.is_ok() {
            let token = self.current_token();
            let is_later_line = token.line > previous_end_line && !is_refinement_start(token);
            if token.kind == TokenKind::TokNewline
                || token.kind == TokenKind::TokEof
                || token.symbol == Symbol::And
                || is_later_line
            {
                let pos = token_pos(token);
                let desc = describe_token(token);
                self.fail_at(
                    pos,
                    "E1220",
                    format!("a distinct type's `requires` needs a pattern here, found {desc}"),
                );
                break;
            }
            self.contract_pattern = true;
            items.push(self.parse_pattern());
            self.contract_pattern = false;
            if !self.is_at(Symbol::And) {
                break;
            }
            previous_end_line = self.current_token().end_line;
            self.advance();
        }
        if self.collector.enabled
            && let Some(&first) = items.first()
        {
            let first_id = self.arena[first].id();
            self.note_key(TriviaKey::ensures(first_id), requires_index);
        }
        let mut offset = 0_usize;
        while self.peek_token(offset).kind == TokenKind::TokNewline {
            offset += 1;
        }
        if self.is_ok() && is_requires_word(self.peek_token(offset)) {
            self.skip_newlines();
            self.fail_here(
                "E1220",
                "a distinct type takes one `requires` list; join its patterns with `&&`",
            );
        }
        if self.is_ok()
            && (self.is_at(Symbol::KeywordImplements) || self.is_at(Symbol::KeywordDerives))
        {
            self.fail_here(
                "E1220",
                "`implements` and `derives` come before `requires` on a distinct type",
            );
        }
        items
    }

    fn parse_type(&mut self) -> TypeExpr {
        stacker::maybe_grow(64 * 1024, 1024 * 1024, || {
            let start_index = self.index;
            let outer_height = self.enter_node(NEST_COST);
            if !self.is_ok() {
                self.leave_node(outer_height, NEST_COST, start_index);
                return TypeExpr::default();
            }
            let ty = self.parse_type_body();
            self.note_type(start_index, &ty);
            self.leave_node(outer_height, NEST_COST, start_index);
            ty
        })
    }

    fn parse_type_body(&mut self) -> TypeExpr {
        if self.is_at(Symbol::LeftParen) {
            return self.parse_func_type();
        }
        if self.is_at(Symbol::HashBracket) {
            let pos = self.advance_pos();
            let mut arguments = Vec::new();
            while self.is_ok() && !self.is_at(Symbol::RightBracket) {
                arguments.push(self.parse_type());
                if !self.accept(Symbol::Comma) {
                    break;
                }
            }
            self.expect(Symbol::RightBracket);
            return TypeExpr {
                pos,
                arguments,
                is_tuple: true,
                ..TypeExpr::default()
            };
        }
        if self.is_word("typeof") && self.peek_token(1).kind == TokenKind::TokIdent {
            let pos = self.advance_pos();
            let value_name = self.expect_ident().name;
            self.facts.has_typeof = true;
            return TypeExpr {
                pos,
                typeof_name: value_name,
                ..TypeExpr::default()
            };
        }
        if self.is_constant_type_ahead() {
            return self.parse_constant_type();
        }
        let ident = self.expect_ident();
        if !self.is_ok() {
            return TypeExpr::default();
        }
        let pos = ident.pos;
        let mut name = ident.name;
        if self.accept(Symbol::Dot) {
            name = format_smolstr!("{name}.{}", self.expect_ident().name);
        }
        let mut arguments = Vec::new();
        if self.accept(Symbol::Less) {
            while self.is_ok() {
                arguments.push(self.parse_type());
                self.reject_type_arithmetic();
                if !self.accept(Symbol::Comma) {
                    break;
                }
            }
            if self.is_at(Symbol::ShiftRight) {
                let idx = self.index;
                let tok = &mut self.tokens[idx];
                tok.text = SmolStr::new_static(">");
                tok.column += 1;
                tok.start += 1;
                tok.symbol = Symbol::Greater;
                self.split_index = Some(idx);
                self.split_positions.push(idx);
                return TypeExpr {
                    pos,
                    name,
                    arguments,
                    ..TypeExpr::default()
                };
            }
            self.expect(Symbol::Greater);
        }
        let mut effects = Vec::new();
        if matches!(name.as_str(), "Generator" | "Coroutine" | "AsyncGenerator") {
            effects = self.parse_type_uses(pos);
            if !effects.is_empty() {
                return TypeExpr {
                    pos,
                    name,
                    arguments,
                    effects,
                    ..TypeExpr::default()
                };
            }
        }
        if self.is_at(Symbol::LeftBracket) && self.peek_token(1).symbol == Symbol::RightBracket {
            let open = token_pos(self.current_token());
            let shut = fixes::move_column(token_pos(self.peek_token(1)), 1);
            self.fail_at_fix(
                open,
                "E0020",
                vec![fixes::create_fix(
                    "write Array<...>",
                    vec![
                        fixes::insert_at(pos, "Array<"),
                        fixes::create_edit(open, shut, ">"),
                    ],
                )],
                "there is no `T[]` array type; write `Array<T>`",
            );
        }
        TypeExpr {
            pos,
            name,
            arguments,
            effects,
            ..TypeExpr::default()
        }
    }

    fn parse_type_params(&mut self, allow_bounds: bool) -> TypeParams {
        let mut names = Vec::new();
        let mut bounds = Vec::new();
        let mut effects = Vec::new();
        let mut constants = Vec::new();
        if !self.accept(Symbol::Less) {
            return TypeParams {
                names,
                bounds,
                effects,
                constants,
            };
        }
        while self.is_ok() && !self.is_at(Symbol::Greater) {
            if self.accept(Symbol::KeywordConst) {
                let constant_name = self.expect_ident().name;
                self.expect(Symbol::Colon);
                let kind = self.expect_ident();
                if self.is_ok() && kind.name != "int" {
                    self.fail_at(
                        kind.pos,
                        "E0992",
                        format!(
                            "a constant type parameter must have type int, found {}",
                            kind.name
                        ),
                    );
                }
                names.push(constant_name.clone());
                constants.push(constant_name.clone());
                self.type_names.push(constant_name);
                bounds.push(Vec::new());
                if !self.accept(Symbol::Comma) {
                    break;
                }
                continue;
            }
            if self.is_word("effect") && self.peek_token(1).kind == TokenKind::TokIdent {
                self.advance();
                effects.push(self.expect_ident().name);
                if !self.accept(Symbol::Comma) {
                    break;
                }
                continue;
            }
            let parameter_name = self.expect_ident().name;
            names.push(parameter_name.clone());
            self.type_names.push(parameter_name);
            let mut trait_bounds = Vec::new();
            if allow_bounds && self.accept(Symbol::Colon) {
                while self.is_ok() {
                    let bound = self.expect_ident();
                    trait_bounds.push(create_named_type(bound));
                    if !self.accept(Symbol::Ampersand) {
                        break;
                    }
                }
            }
            bounds.push(trait_bounds);
            if !self.accept(Symbol::Comma) {
                break;
            }
        }
        self.expect(Symbol::Greater);
        TypeParams {
            names,
            bounds,
            effects,
            constants,
        }
    }

    fn is_constant_type_ahead(&self) -> bool {
        self.current_token().kind == TokenKind::TokInt
            || (self.is_at(Symbol::Minus) && self.peek_token(1).kind == TokenKind::TokInt)
    }

    fn parse_constant_type(&mut self) -> TypeExpr {
        let pos = token_pos(self.current_token());
        let sign = if self.accept(Symbol::Minus) { "-" } else { "" };
        let literal = self.advance_text();
        TypeExpr {
            pos,
            name: format_smolstr!("{sign}{literal}"),
            is_constant: true,
            ..TypeExpr::default()
        }
    }

    fn reject_type_arithmetic(&mut self) {
        if self.is_ok()
            && matches!(
                self.current_token().symbol,
                Symbol::Plus | Symbol::Minus | Symbol::Star | Symbol::Slash | Symbol::Percent
            )
        {
            let token = self.current_token();
            let pos = token_pos(token);
            let text = token.text.clone();
            self.fail_at(
                pos,
                "E0992",
                format!(
                    "a type argument cannot compute with `{text}`; write an integer literal or a constant parameter",
                ),
            );
        }
    }

    fn parse_type_decl_params(&mut self, allow_constants: bool, allow_bounds: bool) -> TypeParams {
        let pos = token_pos(self.current_token());
        let type_parameters = self.parse_type_params(allow_bounds);
        if !allow_constants && !type_parameters.constants.is_empty() {
            self.fail_at(
                pos,
                "E0992",
                "constant type parameters are allowed only on functions and structs",
            );
        }
        type_parameters
    }

    fn parse_const_decl(&mut self, exported: bool) -> ConstDecl {
        let pos = self.expect(Symbol::KeywordConst);
        let name = self.expect_ident().name;
        let declared_type = self.accept(Symbol::Colon).then(|| self.parse_type());
        self.expect(Symbol::Equals);
        let value = self.parse_expr();
        self.end_statement();
        ConstDecl {
            pos,
            name,
            exported,
            ty: declared_type,
            value,
        }
    }

    fn parse_func_decl(&mut self, exported: bool) -> FuncDecl {
        let mut header = self.parse_func_header(exported);
        let conditions = self.parse_requires_lines();
        let results = self.parse_ensures_lines();
        if !conditions.is_empty() || !results.is_empty() {
            self.skip_newlines();
        }
        let saved_result = self.result_function;
        self.result_function = header.result.as_ref().is_some_and(|r| r.name == "Result");
        let body = self.parse_block();
        self.result_function = saved_result;
        header.requires = conditions;
        header.ensures = results;
        header.body = Some(body);
        header
    }

    fn parse_async_func_decl(&mut self, exported: bool) -> FuncDecl {
        let async_pos = self.advance_pos();
        if !self.is_at(Symbol::KeywordFunction) {
            let found = describe_token(self.current_token());
            self.fail_at(
                async_pos,
                "E1108",
                format!("async must be followed by function, an arrow function or a block, found {found}"),
            );
            return self.parse_func_decl(exported);
        }
        let mut declaration = self.parse_func_decl(exported);
        declaration.is_async = true;
        declaration
    }

    fn parse_requires_lines(&mut self) -> Vec<ExprId> {
        let mut conditions = Vec::new();
        while self.is_ok() && self.is_contract_line("requires") {
            self.skip_newlines();
            let line_start = self.index;
            self.advance();
            let condition = self.parse_expr();
            if self.collector.enabled {
                let id = self.arena[condition].id();
                self.note_key(TriviaKey::requires(id), line_start);
            }
            conditions.push(condition);
        }
        conditions
    }

    fn parse_ensures_lines(&mut self) -> Vec<PatId> {
        let mut patterns = Vec::new();
        while self.is_ok() && self.is_contract_line("ensures") {
            self.skip_newlines();
            let line_start = self.index;
            self.advance();
            self.contract_pattern = true;
            let pattern = self.parse_pattern();
            self.contract_pattern = false;
            if self.collector.enabled {
                let id = self.arena[pattern].id();
                self.note_key(TriviaKey::ensures(id), line_start);
            }
            patterns.push(pattern);
        }
        patterns
    }

    fn is_contract_line(&self, word: &str) -> bool {
        let mut offset = 0_usize;
        while self.peek_token(offset).kind == TokenKind::TokNewline {
            offset += 1;
        }
        let token = self.peek_token(offset);
        if token.kind != TokenKind::TokIdent || token.text != word || self.index < 1 {
            return false;
        }
        offset > 0 || token.line > self.tokens[self.index - 1].end_line
    }

    fn parse_func_header(&mut self, exported: bool) -> FuncDecl {
        let pos = self.expect(Symbol::KeywordFunction);
        let generator = self.accept(Symbol::Star);
        let name = if self.is_at(Symbol::KeywordOf) || self.is_at(Symbol::KeywordFrom) {
            self.advance_text()
        } else {
            self.expect_ident().name
        };
        let type_parameters = self.parse_type_params(true);
        self.expect(Symbol::LeftParen);
        let mut parameters = Vec::new();
        while self.is_ok() && !self.is_at(Symbol::RightParen) {
            let param_pos = token_pos(self.current_token());
            let param_start = self.index;
            let is_mutable = self.accept(Symbol::KeywordMutable);
            let escaping = if is_mutable {
                false
            } else {
                self.accept_escaping()
            };
            let param_ident = self.expect_ident();
            if self.is_at(Symbol::Question) {
                self.report_optional_parameter(&param_ident.name, false);
                break;
            }
            if !self.is_at(Symbol::Colon) && param_start > 0 {
                self.report_type_uses_comma(param_start - 1);
            }
            self.expect(Symbol::Colon);
            let param_type = self.parse_type();
            let default_value = self.accept(Symbol::Equals).then(|| self.parse_expr());
            let param_id = self.new_id();
            self.facts.name_positions.insert(param_id, param_ident.pos);
            parameters.push(Param {
                id: param_id,
                pos: param_pos,
                name: param_ident.name,
                is_mutable,
                ty: Some(param_type),
                escaping,
                default: default_value,
            });
            if self.collector.enabled {
                self.note_key(TriviaKey::id(param_id), param_start);
            }
            if !self.accept(Symbol::Comma) {
                break;
            }
        }
        self.expect(Symbol::RightParen);
        let mut result = None;
        if self.accept(Symbol::Colon) {
            result = Some(self.parse_result_type());
            if self.is_at(Symbol::Comma) {
                self.report_type_uses_comma(self.index);
            }
        }
        let effects = self.parse_uses_list(pos);
        FuncDecl {
            pos,
            name,
            type_parameters: type_parameters.names,
            bounds: type_parameters.bounds,
            exported,
            generator,
            is_async: false,
            parameters,
            result,
            effects,
            effect_parameters: type_parameters.effects,
            constant_parameters: type_parameters.constants,
            requires: Vec::new(),
            ensures: Vec::new(),
            body: None,
            attributes: Vec::new(),
            extern_block: None,
        }
    }

    fn report_optional_parameter(&mut self, name: &str, is_arrow: bool) {
        let question = self.advance_pos();
        self.expect(Symbol::Colon);
        let type_start = self.index;
        let type_pos = token_pos(self.current_token());
        self.parse_type();
        if !self.is_ok() {
            return;
        }
        let mut type_text = String::new();
        for token in &self.tokens[type_start..self.index] {
            type_text.push_str(&token.text);
            if token.text == "," {
                type_text.push(' ');
            }
        }
        if is_arrow {
            self.fail_at(
                question,
                "E1216",
                format!(
                    "an arrow function parameter cannot be optional; write {}",
                    quote_go(&format!("{name}: Option<{type_text}>"))
                ),
            );
            return;
        }
        let written = format!("{name}: Option<{type_text}> = None");
        let mut fixes = Vec::new();
        if !self.is_at(Symbol::Equals) {
            fixes.push(fixes::create_fix(
                format!("write {written}"),
                vec![
                    fixes::create_edit(question, fixes::move_column(question, 1), ""),
                    fixes::insert_at(type_pos, "Option<"),
                    fixes::insert_at(self.get_end_pos(), "> = None"),
                ],
            ));
        }
        self.fail_at_fix(
            question,
            "E1216",
            fixes,
            format!(
                "optional parameters are written with a default; write {}",
                quote_go(&written)
            ),
        );
    }

    fn parse_field_list(&mut self) -> Vec<FieldDecl> {
        let mut fields = Vec::new();
        self.skip_newlines();
        while self.is_ok() && !self.is_at(Symbol::RightBrace) {
            let pos = token_pos(self.current_token());
            let field_start = self.index;
            let name = self.expect_ident().name;
            self.expect(Symbol::Colon);
            let field_type = self.parse_type();
            let default_value = self.accept(Symbol::Equals).then(|| self.parse_expr());
            fields.push(FieldDecl {
                pos,
                name,
                ty: field_type,
                default: default_value,
            });
            if self.collector.enabled {
                self.note_key(TriviaKey::pos(b'f', pos), field_start);
            }
            self.accept(Symbol::Comma);
            self.skip_newlines();
        }
        fields
    }

    fn parse_alias_decl(&mut self, exported: bool) -> AliasDecl {
        let pos = self.advance_pos();
        let name = self.expect_ident().name;
        let type_parameters = self.parse_type_decl_params(false, false).names;
        self.expect(Symbol::Equals);
        let body = self.parse_type();
        self.end_type_decl();
        AliasDecl {
            pos,
            name,
            type_parameters,
            exported,
            body,
        }
    }

    fn parse_struct_decl(&mut self, exported: bool) -> StructDecl {
        let pos = self.expect(Symbol::KeywordStruct);
        let name = self.expect_ident().name;
        let type_parameters = self.parse_type_decl_params(true, true);
        let trait_lists = self.parse_trait_lists();
        self.expect(Symbol::LeftBrace);
        let fields = self.parse_field_list();
        self.expect(Symbol::RightBrace);
        StructDecl {
            pos,
            name,
            type_parameters: type_parameters.names,
            bounds: type_parameters.bounds,
            constant_parameters: type_parameters.constants,
            exported,
            implementations: trait_lists.implementations,
            derived: trait_lists.derived,
            fields,
            opaque: false,
        }
    }

    fn parse_enum_decl(&mut self, exported: bool) -> EnumDecl {
        let pos = self.expect(Symbol::KeywordEnum);
        let name = self.expect_ident().name;
        let type_parameters = self.parse_type_decl_params(false, true);
        let trait_lists = self.parse_trait_lists();
        self.expect(Symbol::LeftBrace);
        self.skip_newlines();
        let mut variants = Vec::new();
        while self.is_ok() && !self.is_at(Symbol::RightBrace) {
            let variant_pos = token_pos(self.current_token());
            let variant_start = self.index;
            let variant_name = self.expect_ident().name;
            let mut fields = Vec::new();
            if self.accept(Symbol::LeftParen) {
                while self.is_ok() && !self.is_at(Symbol::RightParen) {
                    let field_pos = token_pos(self.current_token());
                    let field_start = self.index;
                    let field_name = self.expect_ident().name;
                    self.expect(Symbol::Colon);
                    let field_type = self.parse_type();
                    fields.push(FieldDecl {
                        pos: field_pos,
                        name: field_name,
                        ty: field_type,
                        default: None,
                    });
                    if self.collector.enabled {
                        self.note_key(TriviaKey::pos(b'f', field_pos), field_start);
                    }
                    if !self.accept(Symbol::Comma) {
                        break;
                    }
                }
                self.expect(Symbol::RightParen);
            }
            variants.push(VariantDecl {
                pos: variant_pos,
                name: variant_name,
                fields,
            });
            if self.collector.enabled {
                self.note_key(TriviaKey::pos(b'v', variant_pos), variant_start);
            }
            self.accept(Symbol::Comma);
            self.skip_newlines();
        }
        self.expect(Symbol::RightBrace);
        EnumDecl {
            pos,
            name,
            type_parameters: type_parameters.names,
            bounds: type_parameters.bounds,
            exported,
            implementations: trait_lists.implementations,
            derived: trait_lists.derived,
            variants,
        }
    }

    fn parse_trait_lists(&mut self) -> TraitLists {
        let implementations = if self.accept(Symbol::KeywordImplements) {
            self.parse_trait_names()
        } else {
            Vec::new()
        };
        let derived = if self.accept(Symbol::KeywordDerives) {
            self.parse_trait_names()
        } else {
            Vec::new()
        };
        TraitLists {
            implementations,
            derived,
        }
    }

    fn parse_trait_names(&mut self) -> Vec<TypeExpr> {
        let mut traits = Vec::new();
        while self.is_ok() {
            let trait_start = self.index;
            let ident = self.expect_ident();
            let trait_type = create_named_type(ident);
            self.note_type(trait_start, &trait_type);
            traits.push(trait_type);
            if !self.accept(Symbol::Comma) {
                break;
            }
        }
        traits
    }

    fn parse_trait_decl(&mut self, exported: bool) -> TraitDecl {
        let pos = self.expect(Symbol::KeywordTrait);
        let name = self.expect_ident().name;
        if self.is_at(Symbol::Less) {
            self.fail_here(
                "E0023",
                "a trait has no type parameters; use Self for the implementing type",
            );
        }
        self.expect(Symbol::LeftBrace);
        self.skip_newlines();
        let mut functions = Vec::new();
        while self.is_ok() && !self.is_at(Symbol::RightBrace) {
            if !self.is_at(Symbol::KeywordFunction) {
                self.fail_found("E0024", "a trait has functions only");
                break;
            }
            let function_start = self.index;
            self.reject_nested_generator();
            let header = self.parse_func_header(false);
            if self.is_contract_line("requires") {
                self.skip_newlines();
                self.fail_here(
                    "E0984",
                    "requires needs a function body; a trait function has none, so state it on the implementations",
                );
            }
            if self.is_contract_line("ensures") {
                self.skip_newlines();
                self.fail_here(
                    "E0987",
                    "ensures needs a function body; a trait function has none, so state it on the implementations",
                );
            }
            if self.is_at(Symbol::LeftBrace) {
                self.fail_here(
                    "E0025",
                    "trait functions have no default implementation; remove the body",
                );
            }
            let header_pos = header.pos;
            functions.push(Arc::new(header));
            self.end_type_decl();
            if self.collector.enabled {
                self.note_key(TriviaKey::pos(b'd', header_pos), function_start);
            }
        }
        self.expect(Symbol::RightBrace);
        TraitDecl {
            pos,
            name,
            exported,
            functions,
        }
    }

    fn reject_nested_generator(&mut self) {
        let next = self.peek_token(1);
        if next.symbol == Symbol::Star {
            self.fail_at(
                token_pos(next),
                "E0046",
                "a generator must be a top-level function; declare `function*` at module level",
            );
        }
    }

    fn parse_impl_decl(&mut self) -> ImplDecl {
        let pos = self.expect(Symbol::KeywordImplement);
        let trait_start = self.index;
        let ident = self.expect_ident();
        let trait_type = create_named_type(ident);
        self.note_type(trait_start, &trait_type);
        self.expect(Symbol::KeywordFor);
        let declared_type = self.parse_type();
        self.expect(Symbol::LeftBrace);
        self.skip_newlines();
        let mut functions = Vec::new();
        while self.is_ok() && !self.is_at(Symbol::RightBrace) {
            let function_start = self.index;
            let attributes = self.parse_attribute_list();
            for attribute in &attributes {
                if self.is_ok() && attribute.name != "trusted" {
                    self.fail_at(
                        attribute.pos,
                        "E0990",
                        format!(
                            "`@{}` is not allowed in an implement block; only @trusted is",
                            attribute.name
                        ),
                    );
                }
            }
            if self.is_at(Symbol::KeywordExport) {
                self.fail_here(
                    "E0026",
                    "functions in an implement block cannot be exported",
                );
                break;
            }
            if !self.is_at(Symbol::KeywordFunction) {
                self.fail_found("E0027", "an implement block has functions only");
                break;
            }
            self.reject_nested_generator();
            let mut parsed_function = self.parse_func_decl(false);
            parsed_function.attributes = attributes;
            let impl_pos = parsed_function.pos;
            functions.push(Arc::new(parsed_function));
            if self.collector.enabled {
                self.note_key(TriviaKey::pos(b'd', impl_pos), function_start);
            }
            self.skip_newlines();
        }
        self.expect(Symbol::RightBrace);
        ImplDecl {
            pos,
            trait_type,
            ty: declared_type,
            functions,
        }
    }

    fn parse_func_type(&mut self) -> TypeExpr {
        let pos = self.expect(Symbol::LeftParen);
        let mut arguments = Vec::new();
        let mut names = Vec::new();
        while self.is_ok() && !self.is_at(Symbol::RightParen) {
            let name = if self.current_token().kind == TokenKind::TokIdent
                && self.peek_token(1).symbol == Symbol::Colon
            {
                let text = self.advance_text();
                self.advance();
                text
            } else {
                SmolStr::new_static("")
            };
            names.push(name);
            arguments.push(self.parse_type());
            if self.is_at(Symbol::Equals) {
                self.fail_here("E1213", "a function type cannot have parameter defaults");
            }
            if !self.accept(Symbol::Comma) {
                break;
            }
        }
        self.expect(Symbol::RightParen);
        self.expect(Symbol::Arrow);
        let result = self.parse_result_type();
        let effects = self.parse_type_uses(pos);
        TypeExpr {
            pos,
            arguments,
            is_func: true,
            result: Some(Box::new(result)),
            effects,
            parameter_names: names,
            ..TypeExpr::default()
        }
    }

    fn parse_result_type(&mut self) -> TypeExpr {
        let mut result = self.parse_type();
        self.facts
            .result_ends
            .insert(result.pos, self.get_end_pos());
        if !self.accept(Symbol::KeywordFrom) {
            return result;
        }
        if self.current_token().kind != TokenKind::TokIdent {
            self.fail_found("E0047", "`from` needs the name of a parameter");
            return result;
        }
        let name = self.advance_ident();
        self.facts.from_names.insert(result.pos, name.pos);
        result.result_from = name.name;
        result
    }

    fn parse_uses_list(&mut self, owner: Pos) -> Vec<SmolStr> {
        let mut names = Vec::new();
        let keyword_index = self.index;
        if self.accept(Symbol::KeywordUses) {
            self.note_uses_keyword(owner, keyword_index);
            while self.is_ok() {
                let effect_index = self.index;
                let effect = self.expect_ident();
                self.report_repeated_effect(&names, &effect);
                self.note_uses_effect(owner, names.len(), effect_index);
                names.push(effect.name);
                if !self.accept(Symbol::Comma) {
                    break;
                }
            }
        }
        names
    }

    fn parse_type_uses(&mut self, owner: Pos) -> Vec<SmolStr> {
        let mut names = Vec::new();
        let keyword_index = self.index;
        if !self.accept(Symbol::KeywordUses) {
            return names;
        }
        self.note_uses_keyword(owner, keyword_index);
        if !self.accept(Symbol::LeftParen) {
            let effect_index = self.index;
            names.push(self.expect_ident().name);
            self.note_uses_effect(owner, 0, effect_index);
            return names;
        }
        while self.is_ok() {
            let effect_index = self.index;
            let effect = self.expect_ident();
            self.report_repeated_effect(&names, &effect);
            self.note_uses_effect(owner, names.len(), effect_index);
            names.push(effect.name);
            if !self.accept(Symbol::Comma) || self.is_at(Symbol::RightParen) {
                break;
            }
        }
        self.expect(Symbol::RightParen);
        names
    }

    fn note_uses_keyword(&mut self, owner: Pos, keyword_index: usize) {
        self.note_key(TriviaKey::pos(b'u', owner), keyword_index);
    }

    fn note_uses_effect(&mut self, owner: Pos, position: usize, effect_index: usize) {
        self.note_key(TriviaKey::uses_effect(owner, position), effect_index);
    }

    fn report_repeated_effect(&mut self, names: &[SmolStr], effect: &Ident) {
        if names.iter().any(|name| name == &effect.name) {
            self.fail_at(
                effect.pos,
                "E1242",
                format!("`{}` is listed twice in this `uses` list", effect.name),
            );
        }
    }

    fn report_type_uses_comma(&mut self, comma_index: usize) {
        if comma_index < 2 || comma_index + 1 >= self.tokens.len() {
            return;
        }
        let comma = &self.tokens[comma_index];
        let effect = &self.tokens[comma_index - 1];
        let next = &self.tokens[comma_index + 1];
        if comma.symbol != Symbol::Comma
            || effect.kind != TokenKind::TokIdent
            || self.tokens[comma_index - 2].symbol != Symbol::KeywordUses
            || next.kind != TokenKind::TokIdent
        {
            return;
        }
        self.fail_at(
            token_pos(comma),
            "E1240",
            format!(
                "a type's `uses` list takes one effect, or several in parentheses: `uses ({}, {})`",
                effect.text, next.text
            ),
        );
    }

    fn accept_escaping(&mut self) -> bool {
        if self.is_word("escaping") && self.peek_token(1).kind == TokenKind::TokIdent {
            self.advance();
            return true;
        }
        false
    }

    fn is_arrow_ahead(&mut self) -> bool {
        let count = self.tokens.len();
        if self.paren_closers.len() != count {
            self.paren_closers = find_paren_closers(&self.tokens);
        }
        if self.index >= count {
            return false;
        }
        let Some(close) = self.paren_closers[self.index] else {
            return false;
        };
        if close + 1 >= count || self.tokens[close + 1].kind != TokenKind::TokPunct {
            return false;
        }
        match self.tokens[close + 1].symbol {
            Symbol::Colon => is_result_type_then_arrow(&self.tokens, close + 2),
            Symbol::Arrow => true,
            _ => false,
        }
    }

    fn parse_arrow(&mut self) -> ExprId {
        let pos = self.expect(Symbol::LeftParen);
        let mut parameters = Vec::new();
        while self.is_ok() && !self.is_at(Symbol::RightParen) {
            if self.is_at(Symbol::KeywordMutable) {
                self.fail_here("E0028", "arrow function parameters cannot be mutable");
                return self.dummy_expr();
            }
            let param_pos = token_pos(self.current_token());
            let param_start = self.index;
            let param_name = self.expect_ident().name;
            if self.is_at(Symbol::Question) {
                self.report_optional_parameter(&param_name, true);
                return self.dummy_expr();
            }
            let param_type = self.accept(Symbol::Colon).then(|| self.parse_type());
            if self.is_at(Symbol::Equals) {
                self.fail_here("E1213", "an arrow function parameter cannot have a default");
                return self.dummy_expr();
            }
            let param_id = self.new_id();
            parameters.push(Param {
                id: param_id,
                pos: param_pos,
                name: param_name,
                is_mutable: false,
                ty: param_type,
                escaping: false,
                default: None,
            });
            if self.collector.enabled {
                self.note_key(TriviaKey::id(param_id), param_start);
            }
            if !self.accept(Symbol::Comma) {
                break;
            }
        }
        self.expect(Symbol::RightParen);
        let result = self.accept(Symbol::Colon).then(|| self.parse_result_type());
        self.expect(Symbol::Arrow);
        let saved_result = self.result_function;
        self.result_function = false;
        if self.is_at(Symbol::LeftBrace) {
            let block = self.parse_block();
            self.result_function = saved_result;
            let id = self.new_id();
            return self.alloc_expr(Expr::ArrowExpr {
                id,
                pos,
                data: Box::new(ArrowExprData {
                    parameters,
                    result,
                    body: None,
                    block: Some(block),
                }),
            });
        }
        let body = self.parse_expr();
        let body_id = self.arena[body].id();
        self.facts.value_ends.insert(body_id, self.get_end_pos());
        self.result_function = saved_result;
        let id = self.new_id();
        self.alloc_expr(Expr::ArrowExpr {
            id,
            pos,
            data: Box::new(ArrowExprData {
                parameters,
                result,
                body: Some(body),
                block: None,
            }),
        })
    }

    fn parse_block(&mut self) -> Block {
        let start_index = self.index;
        let pos = self.expect(Symbol::LeftBrace);
        self.skip_newlines();
        let mut statements = Vec::new();
        while self.is_ok() && !self.is_at(Symbol::RightBrace) {
            if self.current_token().kind == TokenKind::TokEof {
                self.fail_here("E0029", "unexpected end of file inside a block");
                break;
            }
            statements.push(self.parse_stmt());
        }
        let end = token_pos(self.current_token());
        self.expect(Symbol::RightBrace);
        if self.collector.enabled {
            self.note_key(TriviaKey::pos(b'b', pos), start_index);
        }
        Block {
            pos,
            end,
            statements,
            is_unsafe: false,
            keyword_pos: None,
        }
    }

    fn parse_loop_exit_label(&mut self) -> SmolStr {
        if self.current_token().kind == TokenKind::TokIdent {
            return self.advance_text();
        }
        SmolStr::new_static("")
    }

    fn is_marked_entries(&self) -> bool {
        self.is_at(Symbol::KeywordConst)
            && self.peek_token(1).symbol == Symbol::HashBracket
            && self.peek_token(2).kind == TokenKind::TokIdent
            && self.peek_token(3).symbol == Symbol::Comma
            && self.peek_token(4).symbol == Symbol::KeywordMutable
    }

    fn parse_reference_for(&mut self, pos: Pos, await_pos: Option<Pos>) -> StmtId {
        let mut index_name = SmolStr::new_static("");
        let mut index_pos = pos;
        if self.accept(Symbol::KeywordConst) {
            self.expect(Symbol::HashBracket);
            let index_ident = self.expect_ident();
            index_name = index_ident.name;
            index_pos = index_ident.pos;
            self.expect(Symbol::Comma);
        }
        self.expect(Symbol::KeywordMutable);
        let name_ident = self.expect_ident();
        if !index_name.is_empty() {
            self.expect(Symbol::RightBracket);
        }
        self.expect(Symbol::KeywordOf);
        let iterable = self.parse_expr();
        self.expect(Symbol::RightParen);
        let body = self.parse_block();
        self.skip_newlines();
        let mut index_id = -1;
        if !index_name.is_empty() {
            index_id = self.new_id();
            self.facts.name_positions.insert(index_id, index_pos);
        }
        let for_id = self.new_id();
        self.facts.name_positions.insert(for_id, name_ident.pos);
        self.alloc_stmt(Stmt::ForStmt(Box::new(ForStmtData {
            id: for_id,
            pos,
            label: SmolStr::new_static(""),
            name: name_ident.name,
            iterable,
            body,
            reference: Some(LoopReference {
                index_id,
                index_name,
            }),
            await_pos,
        })))
    }

    fn expect_for_await_paren(&mut self, await_pos: Option<Pos>) {
        let paren_index = self.index;
        self.expect(Symbol::LeftParen);
        if let Some(written) = await_pos {
            self.note_key(TriviaKey::pos(FOR_AWAIT_PAREN_TAG, written), paren_index);
        }
    }

    fn parse_for_await(&mut self) -> Option<Pos> {
        if !self.is_at(Symbol::KeywordAwait) {
            return None;
        }
        let await_index = self.index;
        let await_pos = self.advance_pos();
        self.note_key(TriviaKey::pos(b'k', await_pos), await_index);
        Some(await_pos)
    }

    fn parse_labeled_stmt(&mut self) -> StmtId {
        let label = self.advance_ident();
        let label_pos = label.pos;
        self.advance();
        if !self.is_at(Symbol::KeywordFor) && !self.is_at(Symbol::KeywordWhile) {
            self.fail_at(
                label_pos,
                "E0918",
                format!("label \"{}\" must be on a for or while loop", label.name),
            );
            return self.alloc_stmt(Stmt::BreakStmt {
                pos: label_pos,
                label: SmolStr::new_static(""),
            });
        }
        let stmt_id = self.parse_stmt_body();
        match &mut self.arena[stmt_id] {
            Stmt::WhileStmt(data) => {
                data.pos = label_pos;
                data.label = label.name;
            }
            Stmt::CForStmt(data) => {
                data.pos = label_pos;
                data.label = label.name;
            }
            Stmt::ForStmt(data) => {
                data.pos = label_pos;
                data.label = label.name;
            }
            _ => {}
        }
        stmt_id
    }

    fn parse_c_style_for_head(&mut self, pos: Pos, keyword_pos: Pos, is_mutable: bool) -> StmtId {
        self.for_head = true;
        let name_ident = self.expect_ident();
        let name_pos = name_ident.pos;
        if !is_mutable {
            self.fail_at(
                name_pos,
                "E0960",
                "the first part of a for loop must be `let`, because the step changes it",
            );
            return self.alloc_stmt(Stmt::BreakStmt {
                pos,
                label: SmolStr::new_static(""),
            });
        }
        let declared_type = self.accept(Symbol::Colon).then(|| self.parse_type());
        self.expect(Symbol::Equals);
        let value = self.parse_expr();
        let var_id = self.new_id();
        self.facts.name_positions.insert(var_id, name_pos);
        let declaration = self.alloc_stmt(Stmt::VarStmt(Box::new(VarStmtData {
            id: var_id,
            pos: keyword_pos,
            is_mutable: true,
            name: name_ident.name,
            pattern: None,
            ty: declared_type,
            value,
        })));
        self.parse_c_style_for(pos, Some(declaration))
    }

    fn parse_statement_expr(&mut self) -> ExprId {
        let enclosing_start = self.statement_start;
        self.statement_start = Some(self.index);
        let expression = self.parse_expr();
        self.statement_start = enclosing_start;
        expression
    }

    fn parse_c_style_for(&mut self, pos: Pos, init: Option<StmtId>) -> StmtId {
        self.for_head = true;
        self.expect(Symbol::Semicolon);
        let condition = (!self.is_at(Symbol::Semicolon)).then(|| self.parse_expr());
        self.expect(Symbol::Semicolon);
        let mut step = None;
        if !self.is_at(Symbol::RightParen) {
            let step_pos = token_pos(self.current_token());
            let target = self.parse_statement_expr();
            if self.accept(Symbol::Equals) {
                let value = self.parse_expr();
                step = Some(self.alloc_stmt(Stmt::AssignStmt {
                    pos: step_pos,
                    target,
                    value,
                }));
            } else if self.is_compound_tail_ahead() {
                step = Some(self.finish_compound_tail(step_pos, target));
            } else if matches!(self.arena[target], Expr::CallExpr { .. }) {
                step = Some(self.alloc_stmt(Stmt::ExprStmt {
                    pos: step_pos,
                    expression: target,
                }));
            } else {
                self.fail_at(
                    step_pos,
                    "E0961",
                    "the last part of a for loop must be an assignment or a call",
                );
            }
        }
        self.expect(Symbol::RightParen);
        self.for_head = false;
        let body = self.parse_block();
        self.skip_newlines();
        self.alloc_stmt(Stmt::CForStmt(Box::new(CForStmtData {
            pos,
            label: SmolStr::new_static(""),
            init,
            condition,
            step,
            body,
        })))
    }

    fn parse_stmt(&mut self) -> StmtId {
        stacker::maybe_grow(64 * 1024, 1024 * 1024, || {
            let start_index = self.index;
            let outer_height = self.enter_node(NEST_COST);
            if !self.is_ok() {
                self.leave_node(outer_height, NEST_COST, start_index);
                return self.dummy_stmt();
            }
            let statement = self.parse_stmt_body();
            if self.collector.enabled {
                let stmt_pos = self.arena[statement].pos();
                self.note_key(TriviaKey::pos(b's', stmt_pos), start_index);
            }
            self.leave_node(outer_height, NEST_COST, start_index);
            statement
        })
    }

    fn parse_binding_target(&mut self) -> (SmolStr, Option<PatId>) {
        let after = self.peek_token(1);
        let is_constructor = self.current_token().kind == TokenKind::TokIdent
            && matches!(after.symbol, Symbol::LeftParen | Symbol::Dot);
        if self.is_at(Symbol::LeftBrace)
            || self.is_at(Symbol::HashBracket)
            || self.is_at(Symbol::LeftBracket)
            || is_constructor
        {
            (SmolStr::new_static(""), Some(self.parse_pattern()))
        } else {
            (self.expect_ident().name, None)
        }
    }

    fn parse_stmt_body(&mut self) -> StmtId {
        let token = self.current_token();
        let pos = token_pos(token);
        let kind = token.kind;
        let is_unsafe = kind == TokenKind::TokIdent && token.text == "unsafe";
        let following = self.peek_token(1);
        let following_symbol = following.symbol;
        let following_pos = token_pos(following);
        if kind == TokenKind::TokIdent && following_symbol == Symbol::Colon {
            return self.parse_labeled_stmt();
        }
        if self.is_at(Symbol::KeywordAsync) && following_symbol == Symbol::KeywordFunction {
            self.fail_at(
                following_pos,
                "E0930",
                "a function inside a function is not supported; declare it at module level as a private function and pass the enclosing values as arguments",
            );
        }
        if is_unsafe && following_symbol == Symbol::LeftBrace {
            self.advance();
            let mut block = self.parse_block();
            self.skip_newlines();
            block.is_unsafe = true;
            block.keyword_pos = Some(pos);
            return self.alloc_stmt(Stmt::BlockStmt(Box::new(block)));
        }
        if self.is_at(Symbol::KeywordFunction) {
            self.fail_at(
                pos,
                "E0930",
                "a function inside a function is not supported; declare it at module level as a private function and pass the enclosing values as arguments",
            );
        }
        if self.is_at(Symbol::KeywordConst) || self.is_at(Symbol::KeywordLet) {
            let is_mutable = self.is_at(Symbol::KeywordLet);
            self.advance();
            let name_pos = token_pos(self.current_token());
            let (name, pattern) = self.parse_binding_target();
            let declared_type = self.accept(Symbol::Colon).then(|| self.parse_type());
            self.expect(Symbol::Equals);
            if self.is_at(Symbol::KeywordYield)
                && !name.is_empty()
                && declared_type.is_none()
                && self.peek_token(1).symbol != Symbol::Star
            {
                let yield_pos = self.advance_pos();
                let next = self.current_token();
                if next.kind == TokenKind::TokNewline
                    || next.kind == TokenKind::TokEof
                    || next.symbol == Symbol::RightBrace
                {
                    self.fail_here(
                        "E0046",
                        "`yield` needs a value: write `yield value`, or `yield* generator`",
                    );
                    return self.alloc_stmt(Stmt::BreakStmt {
                        pos,
                        label: SmolStr::new_static(""),
                    });
                }
                let yielded = self.parse_expr();
                self.end_statement();
                let binding_id = self.new_id();
                self.facts.name_positions.insert(binding_id, name_pos);
                return self.alloc_stmt(Stmt::YieldStmt(Box::new(YieldStmtData {
                    pos: yield_pos,
                    value: yielded,
                    delegate: false,
                    binding: Some(YieldBinding {
                        id: binding_id,
                        is_mutable,
                        name,
                        pos,
                    }),
                })));
            }
            let value = self.parse_expr();
            let value_id = self.arena[value].id();
            self.facts.value_ends.insert(value_id, self.get_end_pos());
            self.end_statement();
            let var_id = self.new_id();
            self.facts.name_positions.insert(var_id, name_pos);
            return self.alloc_stmt(Stmt::VarStmt(Box::new(VarStmtData {
                id: var_id,
                pos,
                is_mutable,
                name,
                pattern,
                ty: declared_type,
                value,
            })));
        }
        if self.is_at(Symbol::KeywordReturn) {
            self.advance();
            let value = if self.current_token().kind != TokenKind::TokNewline
                && !self.is_at(Symbol::RightBrace)
            {
                let returned = self.parse_expr();
                let returned_id = self.arena[returned].id();
                self.facts
                    .value_ends
                    .insert(returned_id, self.get_end_pos());
                if self.is_ternary(returned) {
                    self.end_statement();
                    return self.convert_returned_ternary(returned);
                }
                Some(returned)
            } else {
                None
            };
            self.end_statement();
            return self.alloc_stmt(Stmt::ReturnStmt { pos, value });
        }
        if self.is_at(Symbol::KeywordIf) {
            return self.parse_if(0);
        }
        if self.is_at(Symbol::KeywordWhile) {
            self.advance();
            self.expect(Symbol::LeftParen);
            let condition = self.parse_expr();
            self.expect(Symbol::RightParen);
            let body = self.parse_block();
            self.skip_newlines();
            return self.alloc_stmt(Stmt::WhileStmt(Box::new(WhileStmtData {
                pos,
                label: SmolStr::new_static(""),
                condition,
                body,
            })));
        }
        if self.is_at(Symbol::KeywordFor) {
            self.advance();
            let await_pos = self.parse_for_await();
            self.expect_for_await_paren(await_pos);
            if self.is_at(Symbol::KeywordMutable) || self.is_marked_entries() {
                return self.parse_reference_for(pos, await_pos);
            }
            if let Some(written) = await_pos
                && !self.is_at(Symbol::KeywordConst)
            {
                self.fail_here("E0030", "write `for await (const item of stream)`");
                return self.alloc_stmt(Stmt::BreakStmt {
                    pos: written,
                    label: SmolStr::new_static(""),
                });
            }
            if self.is_at(Symbol::Semicolon) {
                return self.parse_c_style_for(pos, None);
            }
            if !self.is_at(Symbol::KeywordConst) && !self.is_at(Symbol::KeywordLet) {
                self.fail_here("E0030", "write `for (const item of items)`");
                return self.alloc_stmt(Stmt::BreakStmt {
                    pos,
                    label: SmolStr::new_static(""),
                });
            }
            let keyword_pos = token_pos(self.current_token());
            let is_mutable = self.is_at(Symbol::KeywordLet);
            self.advance();
            let head_pos = token_pos(self.current_token());
            let after = self.peek_token(1);
            if self.current_token().kind == TokenKind::TokIdent
                && matches!(after.symbol, Symbol::Equals | Symbol::Colon)
            {
                return self.parse_c_style_for_head(pos, keyword_pos, is_mutable);
            }
            let (mut name, pattern) = self.parse_binding_target();
            if self.is_word("in") {
                self.fail_here(
                    "E0031",
                    "use `of`; `for ... in` is not part of the language",
                );
                return self.alloc_stmt(Stmt::BreakStmt {
                    pos,
                    label: SmolStr::new_static(""),
                });
            }
            self.expect(Symbol::KeywordOf);
            let iterable = self.parse_expr();
            self.expect(Symbol::RightParen);
            let mut body = self.parse_block();
            self.skip_newlines();
            if is_mutable || pattern.is_some() {
                let hidden = format_smolstr!("__for_{}_{}", head_pos.line, head_pos.column);
                let declaration_id = self.new_id();
                let hidden_id = self.new_id();
                if is_mutable {
                    self.facts.let_positions.insert(declaration_id, keyword_pos);
                }
                let hidden_expr = self.alloc_expr(Expr::Ident {
                    id: hidden_id,
                    pos: head_pos,
                    name: hidden.clone(),
                });
                let declaration = self.alloc_stmt(Stmt::VarStmt(Box::new(VarStmtData {
                    id: declaration_id,
                    pos: head_pos,
                    is_mutable,
                    name,
                    pattern,
                    ty: None,
                    value: hidden_expr,
                })));
                body.statements.insert(0, declaration);
                name = hidden;
            }
            let for_id = self.new_id();
            self.facts.name_positions.insert(for_id, head_pos);
            return self.alloc_stmt(Stmt::ForStmt(Box::new(ForStmtData {
                id: for_id,
                pos,
                label: SmolStr::new_static(""),
                name,
                iterable,
                body,
                reference: None,
                await_pos,
            })));
        }
        if self.is_at(Symbol::KeywordYield) {
            self.advance();
            let delegate = self.accept(Symbol::Star);
            let next = self.current_token();
            if next.kind == TokenKind::TokNewline
                || next.kind == TokenKind::TokEof
                || next.symbol == Symbol::RightBrace
            {
                self.fail_here(
                    "E0046",
                    "`yield` needs a value: write `yield value`, or `yield* generator`",
                );
                return self.alloc_stmt(Stmt::BreakStmt {
                    pos,
                    label: SmolStr::new_static(""),
                });
            }
            let value = self.parse_expr();
            self.end_statement();
            return self.alloc_stmt(Stmt::YieldStmt(Box::new(YieldStmtData {
                pos,
                value,
                delegate,
                binding: None,
            })));
        }
        if self.is_at(Symbol::KeywordBreak) {
            self.advance();
            let label = self.parse_loop_exit_label();
            self.end_statement();
            return self.alloc_stmt(Stmt::BreakStmt { pos, label });
        }
        if self.is_at(Symbol::KeywordContinue) {
            self.advance();
            let label = self.parse_loop_exit_label();
            self.end_statement();
            return self.alloc_stmt(Stmt::ContinueStmt { pos, label });
        }
        if self.is_at(Symbol::LeftBrace) {
            self.fail_at(
                pos,
                "E0032",
                "a block must belong to a statement such as if or while",
            );
            return self.alloc_stmt(Stmt::BreakStmt {
                pos,
                label: SmolStr::new_static(""),
            });
        }
        let expression = self.parse_statement_expr();
        if self.accept(Symbol::Equals) {
            let value = self.parse_expr();
            let value_id = self.arena[value].id();
            self.facts.value_ends.insert(value_id, self.get_end_pos());
            self.end_statement();
            return self.alloc_stmt(Stmt::AssignStmt {
                pos,
                target: expression,
                value,
            });
        }
        if self.is_compound_tail_ahead() {
            let compound = self.finish_compound_tail(pos, expression);
            self.end_statement();
            return compound;
        }
        if matches!(self.arena[expression], Expr::MatchExpr { .. }) {
            self.skip_newlines();
            return self.alloc_stmt(Stmt::ExprStmt { pos, expression });
        }
        self.end_statement();
        self.alloc_stmt(Stmt::ExprStmt { pos, expression })
    }

    fn parse_if(&mut self, cost: i32) -> StmtId {
        let start_index = self.index;
        let outer_height = self.enter_node(cost);
        if !self.is_ok() {
            self.leave_node(outer_height, cost, start_index);
            return self.dummy_stmt();
        }
        let statement = self.parse_if_body();
        if self.collector.enabled {
            let stmt_pos = self.arena[statement].pos();
            self.note_key(TriviaKey::pos(b's', stmt_pos), start_index);
        }
        self.leave_node(outer_height, cost, start_index);
        statement
    }

    fn parse_if_body(&mut self) -> StmtId {
        let mut branches = Vec::new();
        let mut final_else = None;
        loop {
            let start_index = self.index;
            let pos = self.expect(Symbol::KeywordIf);
            self.expect(Symbol::LeftParen);
            let condition = self.parse_expr();
            self.expect(Symbol::RightParen);
            let then_block = self.parse_block();
            branches.push(IfBranch {
                start_index,
                pos,
                condition,
                then_block,
            });
            let saved_index = self.index;
            self.skip_newlines();
            if self.is_ok() && self.accept(Symbol::KeywordElse) {
                if self.is_at(Symbol::KeywordIf) {
                    continue;
                }
                let block = self.parse_block();
                self.skip_newlines();
                final_else = Some(self.alloc_stmt(Stmt::BlockStmt(Box::new(block))));
                break;
            }
            self.index = saved_index;
            self.skip_newlines();
            break;
        }
        let mut index = branches.len();
        let mut statement = final_else;
        while let Some(branch) = branches.pop() {
            index -= 1;
            let stmt = self.alloc_stmt(Stmt::IfStmt(Box::new(IfStmtData {
                pos: branch.pos,
                condition: branch.condition,
                then: branch.then_block,
                or_else: statement,
            })));
            if index > 0 && self.collector.enabled {
                self.note_key(TriviaKey::pos(b's', branch.pos), branch.start_index);
            }
            statement = Some(stmt);
        }
        statement.unwrap_or_else(|| self.dummy_stmt())
    }

    fn parse_expr(&mut self) -> ExprId {
        stacker::maybe_grow(64 * 1024, 1024 * 1024, || {
            let start_index = self.index;
            let outer_height = self.enter_node(NEST_COST);
            if !self.is_ok() {
                self.leave_node(outer_height, NEST_COST, start_index);
                return self.dummy_expr();
            }
            let expression = self.parse_expr_body();
            self.note_expr(start_index, expression);
            self.leave_node(outer_height, NEST_COST, start_index);
            expression
        })
    }

    fn parse_expr_body(&mut self) -> ExprId {
        let start = token_pos(self.current_token());
        let condition = self.parse_binary(0);
        if !self.is_at(Symbol::Question) {
            return condition;
        }
        let pos = self.advance_pos();
        let then_value = self.parse_expr();
        let then_id = self.arena[then_value].id();
        self.facts.value_ends.insert(then_id, self.get_end_pos());
        if !self.is_at(Symbol::Colon) {
            let saved_index = self.index;
            self.skip_newlines();
            let spans = self.is_at(Symbol::Colon);
            self.index = saved_index;
            if spans {
                self.fail_here(
                    "E0934",
                    "a conditional expression that spans lines must be wrapped in parentheses, as in `(cond ? a : b)`",
                );
            } else {
                self.fail_here(
                    "E0934",
                    "a conditional expression needs `:` and a second value, as in `cond ? a : b`",
                );
            }
            return self.dummy_expr();
        }
        self.advance();
        let else_value = self.parse_expr();
        let else_id = self.arena[else_value].id();
        self.facts.value_ends.insert(else_id, self.get_end_pos());
        let then_block = create_return_block(self.arena, then_value);
        let else_block = create_return_block(self.arena, else_value);
        let else_stmt = self.alloc_stmt(Stmt::BlockStmt(Box::new(else_block)));
        let if_statement = self.alloc_stmt(Stmt::IfStmt(Box::new(IfStmtData {
            pos,
            condition,
            then: then_block,
            or_else: Some(else_stmt),
        })));
        let ternary_id = self.new_id();
        self.ternary_ids.insert(ternary_id);
        self.alloc_expr(Expr::BlockExpr {
            id: ternary_id,
            pos: start,
            block: Box::new(Block {
                pos,
                end: pos,
                statements: vec![if_statement],
                is_unsafe: false,
                keyword_pos: None,
            }),
        })
    }

    fn is_ternary(&self, expression: ExprId) -> bool {
        matches!(self.arena[expression], Expr::BlockExpr { id, .. } if self.ternary_ids.contains(&id))
    }

    fn convert_returned_ternary(&mut self, value: ExprId) -> StmtId {
        stacker::maybe_grow(64 * 1024, 1024 * 1024, || {
            if !self.is_ternary(value) {
                let pos = self.arena[value].pos();
                return self.alloc_stmt(Stmt::ReturnStmt {
                    pos,
                    value: Some(value),
                });
            }
            let Expr::BlockExpr {
                id: ternary_id,
                ref mut block,
                ..
            } = self.arena[value]
            else {
                return self.dummy_return_stmt();
            };
            let Some(if_stmt_id) = block.statements.pop() else {
                return self.dummy_return_stmt();
            };
            let (if_pos, then_ret, else_block_stmt_id) = {
                let Stmt::IfStmt(if_data) = &mut self.arena[if_stmt_id] else {
                    return self.dummy_return_stmt();
                };
                (if_data.pos, if_data.then.statements.pop(), if_data.or_else)
            };
            let Some(else_stmt_id) = else_block_stmt_id else {
                return self.dummy_return_stmt();
            };
            let else_ret = match &mut self.arena[else_stmt_id] {
                Stmt::BlockStmt(else_block) => else_block.statements.pop(),
                _ => None,
            };
            let then_val = self.take_return_expr(then_ret);
            let else_val = self.take_return_expr(else_ret);
            if self.collector.enabled {
                let key = TriviaKey::id(ternary_id);
                self.collector.converted_keys.insert(key);
                self.collector
                    .converted_anchors
                    .insert(key, TriviaKey::pos(b'w', if_pos));
            }
            let then_stmt = self.convert_returned_ternary(then_val);
            let else_stmt = self.convert_returned_ternary(else_val);
            if let Stmt::IfStmt(if_data) = &mut self.arena[if_stmt_id] {
                if_data.then.statements = vec![then_stmt];
            }
            if let Stmt::BlockStmt(else_block) = &mut self.arena[else_stmt_id] {
                else_block.statements = vec![else_stmt];
            }
            if_stmt_id
        })
    }

    fn dummy_return_stmt(&mut self) -> StmtId {
        let dummy = self.dummy_expr();
        self.alloc_stmt(Stmt::ReturnStmt {
            pos: Pos::default(),
            value: Some(dummy),
        })
    }

    fn take_return_expr(&mut self, return_stmt: Option<StmtId>) -> ExprId {
        if let Some(stmt_id) = return_stmt
            && let Stmt::ReturnStmt {
                value: Some(expr), ..
            } = self.arena[stmt_id]
        {
            return expr;
        }
        self.dummy_expr()
    }

    fn parse_binary(&mut self, level: usize) -> ExprId {
        if level == BINARY_LEVELS.len() {
            return self.parse_unary();
        }
        let start_index = self.index;
        let mut left = self.parse_binary(level + 1);
        while self.is_ok() {
            let token = self.current_token();
            let symbol = token.symbol;
            let kind = token.kind;
            let pos = token_pos(token);
            if level == IS_LEVEL && symbol == Symbol::KeywordIs {
                self.advance();
                let pattern = self.parse_pattern();
                let id = self.new_id();
                left = self.alloc_expr(Expr::IsExpr {
                    id,
                    pos,
                    subject: left,
                    pattern,
                });
                self.note_expr(start_index, left);
                continue;
            }
            if kind != TokenKind::TokPunct {
                return left;
            }
            if matches!(symbol, Symbol::TripleEqual | Symbol::NotDoubleEqual) {
                let replacement = &token.text[..2];
                self.fail_at_fix(
                    pos,
                    "E0033",
                    vec![fixes::create_fix(
                        format!("use {replacement}"),
                        vec![fixes::create_edit(
                            pos,
                            fixes::move_column(pos, 3),
                            replacement,
                        )],
                    )],
                    format!("use `{replacement}`; there is no strict equality operator"),
                );
                return left;
            }
            if !BINARY_LEVELS[level].contains(&symbol) {
                return left;
            }
            if self.is_compound_operator_ahead() || self.is_increment_ahead() {
                if Some(start_index) != self.statement_start {
                    self.fail_at(
                        pos,
                        "E0964",
                        "`+=`, `++` and the other compound assignments are statements; they have no value",
                    );
                }
                return left;
            }
            let operator = self.advance_text();
            if self.collector.enabled {
                self.collector.operator_ends.insert(self.get_end_pos());
                self.collector.operator_starts.insert(pos);
            }
            let right = self.parse_binary(level + 1);
            let id = self.new_id();
            left = self.alloc_expr(Expr::BinaryExpr {
                id,
                pos,
                operator,
                left,
                right,
            });
            self.note_expr(start_index, left);
        }
        left
    }

    fn is_compound_tail_ahead(&self) -> bool {
        self.is_ok() && (self.is_compound_operator_ahead() || self.is_increment_ahead())
    }

    fn finish_compound_tail(&mut self, pos: Pos, target: ExprId) -> StmtId {
        if self.is_compound_operator_ahead() {
            let operator = self.advance_text();
            self.advance();
            let value = self.parse_expr();
            return self.alloc_stmt(Stmt::CompoundAssignStmt {
                pos,
                target,
                operator: format_smolstr!("{operator}="),
                value,
            });
        }
        let operator = self.advance_ident();
        self.advance();
        let one_id = self.new_id();
        let one = self.alloc_expr(Expr::IntLit {
            id: one_id,
            pos: operator.pos,
            text: SmolStr::new_static("1"),
        });
        self.alloc_stmt(Stmt::CompoundAssignStmt {
            pos,
            target,
            operator: format_smolstr!("{}{}", operator.name, operator.name),
            value: one,
        })
    }

    fn is_compound_operator_ahead(&self) -> bool {
        let token = self.current_token();
        if token.kind != TokenKind::TokPunct {
            return false;
        }
        let next = self.peek_token(1);
        if next.symbol != Symbol::Equals {
            return false;
        }
        let len = i32::try_from(token.text.len()).unwrap_or(i32::MAX);
        if next.line != token.line || next.column != token.column + len {
            return false;
        }
        COMPOUND_OPERATORS.contains(&token.symbol)
    }

    fn is_increment_ahead(&self) -> bool {
        let token = self.current_token();
        if !matches!(token.symbol, Symbol::Plus | Symbol::Minus) {
            return false;
        }
        let next = self.peek_token(1);
        if next.symbol != token.symbol {
            return false;
        }
        if next.line != token.line || next.column != token.column + 1 {
            return false;
        }
        let after = self.peek_token(2);
        matches!(after.kind, TokenKind::TokNewline | TokenKind::TokEof)
            || matches!(after.symbol, Symbol::RightBrace | Symbol::RightParen)
    }

    fn is_prefix_increment_ahead(&self) -> bool {
        let token = self.current_token();
        if !matches!(token.symbol, Symbol::Plus | Symbol::Minus) {
            return false;
        }
        let next = self.peek_token(1);
        next.symbol == token.symbol && next.line == token.line && next.column == token.column + 1
    }

    fn parse_unary(&mut self) -> ExprId {
        if !matches!(
            self.current_token().symbol,
            Symbol::Minus | Symbol::Bang | Symbol::Tilde | Symbol::KeywordAwait
        ) {
            return self.parse_unary_body();
        }
        stacker::maybe_grow(64 * 1024, 1024 * 1024, || {
            let start_index = self.index;
            let outer_height = self.enter_node(NEST_COST);
            if !self.is_ok() {
                self.leave_node(outer_height, NEST_COST, start_index);
                return self.dummy_expr();
            }
            let expression = self.parse_unary_body();
            self.leave_node(outer_height, NEST_COST, start_index);
            expression
        })
    }

    fn parse_unary_body(&mut self) -> ExprId {
        let start_index = self.index;
        let token = self.current_token();
        let pos = token_pos(token);
        let symbol = token.symbol;
        if self.is_prefix_increment_ahead() {
            let operator = self.current_token().text.clone();
            self.fail_at(
                pos,
                "E0964",
                format!("there is no prefix `{operator}{operator}`; write `x{operator}{operator}` as a statement"),
            );
            let id = self.new_id();
            return self.alloc_expr(Expr::IntLit {
                id,
                pos,
                text: SmolStr::new_static("0"),
            });
        }
        if symbol == Symbol::KeywordAwait {
            self.advance();
            let operand = self.parse_unary();
            let id = self.new_id();
            let awaited = self.alloc_expr(Expr::AwaitExpr { id, pos, operand });
            self.note_expr(start_index, awaited);
            return awaited;
        }
        if matches!(symbol, Symbol::Minus | Symbol::Bang | Symbol::Tilde) {
            let operator = self.advance_text();
            let operand = self.parse_unary();
            let id = self.new_id();
            let unary = self.alloc_expr(Expr::UnaryExpr {
                id,
                pos,
                operator,
                operand,
            });
            self.note_expr(start_index, unary);
            return unary;
        }
        let expression = self.parse_primary();
        self.parse_postfix(expression, start_index)
    }

    fn parse_postfix(&mut self, mut expression: ExprId, start_index: usize) -> ExprId {
        while self.is_ok() {
            let token = self.current_token();
            let symbol = token.symbol;
            let kind = token.kind;
            let pos = token_pos(token);
            if symbol == Symbol::Dot {
                self.advance();
                let name = self.parse_member_name();
                let id = self.new_id();
                expression = self.alloc_expr(Expr::FieldExpr {
                    id,
                    pos: name.pos,
                    target: expression,
                    name: name.name,
                });
                self.note_expr(start_index, expression);
            } else if symbol == Symbol::Less && self.is_tagged_type_args_ahead(expression) {
                self.fail_at(
                    pos,
                    "E1200",
                    "a tag takes no type arguments; the tag's parameters give its type",
                );
                return self.dummy_expr();
            } else if symbol == Symbol::Less && self.is_call_type_args_ahead(expression) {
                let type_arguments = self.parse_literal_type_args();
                let open_pos = self.expect(Symbol::LeftParen);
                let arguments = self.parse_call_arguments();
                let call_id = self.new_id();
                self.facts.call_ends.insert(call_id, self.get_call_end());
                expression = self.alloc_expr(Expr::CallExpr {
                    id: call_id,
                    pos: open_pos,
                    data: Box::new(CallExprData {
                        callee: expression,
                        type_arguments,
                        arguments,
                    }),
                });
                self.note_expr(start_index, expression);
            } else if symbol == Symbol::LeftParen {
                self.advance();
                let arguments = self.parse_call_arguments();
                let call_id = self.new_id();
                self.facts.call_ends.insert(call_id, self.get_call_end());
                expression = self.alloc_expr(Expr::CallExpr {
                    id: call_id,
                    pos,
                    data: Box::new(CallExprData {
                        callee: expression,
                        type_arguments: Vec::new(),
                        arguments,
                    }),
                });
                self.note_expr(start_index, expression);
            } else if symbol == Symbol::LeftBracket {
                self.advance();
                let index = self.parse_expr();
                self.expect(Symbol::RightBracket);
                let id = self.new_id();
                expression = self.alloc_expr(Expr::IndexExpr {
                    id,
                    pos,
                    target: expression,
                    index,
                });
                self.note_expr(start_index, expression);
            } else if kind == TokenKind::TokTemplate && self.is_template_on_same_line() {
                if !self.is_tag_name(expression) {
                    self.fail_at(
                        pos,
                        "E1200",
                        "a template after an expression is a tagged template, and only a name or a dotted name can be its tag",
                    );
                    return self.dummy_expr();
                }
                let template_index = self.index;
                self.advance();
                expression = self.parse_tagged_template(expression, template_index);
                self.note_expr(start_index, expression);
            } else if self.is_at(Symbol::Less) || self.is_at(Symbol::LeftBrace) {
                let Expr::Ident {
                    id: ident_id,
                    pos: ident_pos,
                    ref name,
                } = self.arena[expression]
                else {
                    return expression;
                };
                let ident_name = name.clone();
                if !starts_upper(&ident_name) && !self.is_known_type(&ident_name) {
                    return expression;
                }
                let type_arguments = if self.is_at(Symbol::Less) {
                    if !self.is_literal_type_args_ahead() {
                        return expression;
                    }
                    self.parse_literal_type_args()
                } else {
                    Vec::new()
                };
                if self.collector.enabled {
                    self.collector.dropped_keys.insert(TriviaKey::id(ident_id));
                }
                expression = if ident_name == "Map" {
                    self.parse_map_lit(ident_pos, type_arguments)
                } else {
                    self.parse_struct_lit(ident_name, type_arguments, ident_pos)
                };
                self.note_expr(start_index, expression);
            } else {
                return expression;
            }
        }
        expression
    }

    fn is_template_on_same_line(&self) -> bool {
        if self.index == 0 {
            return false;
        }
        let previous = &self.tokens[self.index - 1];
        previous.kind != TokenKind::TokNewline && previous.end_line == self.current_token().line
    }

    fn is_template_after_name_line(&self) -> bool {
        self.index >= 2
            && self.tokens[self.index - 1].kind == TokenKind::TokNewline
            && self.tokens[self.index - 2].kind == TokenKind::TokIdent
    }

    fn is_tag_name(&self, expression: ExprId) -> bool {
        self.tokens[self.index - 1].kind == TokenKind::TokIdent
            && is_name_chain(self.arena, expression)
    }

    fn parse_call_arguments(&mut self) -> Vec<Arg> {
        let mut arguments = Vec::new();
        while self.is_ok() && !self.is_at(Symbol::RightParen) {
            let start = token_pos(self.current_token());
            let name = if self.current_token().kind == TokenKind::TokIdent
                && self.peek_token(1).symbol == Symbol::Colon
            {
                let text = self.advance_text();
                self.advance();
                Some(text)
            } else {
                None
            };
            let is_mutable = self.accept(Symbol::KeywordMutable);
            let value = self.parse_expr();
            arguments.push(Arg {
                pos: start,
                name,
                is_mutable,
                value,
            });
            if !self.accept(Symbol::Comma) {
                break;
            }
        }
        self.expect(Symbol::RightParen);
        arguments
    }

    fn is_call_type_args_ahead(&self, callee: ExprId) -> bool {
        let Some(after) = self.find_type_args_end(callee) else {
            return false;
        };
        self.peek_token(after).symbol == Symbol::LeftParen
    }

    fn is_tagged_type_args_ahead(&self, callee: ExprId) -> bool {
        let Some(after) = self.find_type_args_end(callee) else {
            return false;
        };
        let token = self.peek_token(after);
        token.kind == TokenKind::TokTemplate && token.line == self.peek_token(after - 1).end_line
    }

    fn find_type_args_end(&self, callee: ExprId) -> Option<usize> {
        match self.arena[callee] {
            Expr::FieldExpr { target, .. } => {
                if !matches!(self.arena[target], Expr::Ident { .. }) {
                    return None;
                }
            }
            Expr::Ident { .. } => {}
            _ => return None,
        }
        let mut depth = 0_i32;
        let mut offset = 0_usize;
        while self.index + offset < self.tokens.len() {
            let token = self.peek_token(offset);
            if token.kind == TokenKind::TokIdent {
                if depth == 0 {
                    return None;
                }
                let is_qualifier = self.peek_token(offset + 1).symbol == Symbol::Dot;
                if !self.is_type_name_ahead(&token.text) && !is_qualifier {
                    return None;
                }
            } else if self.is_constant_argument_token(offset) {
                if depth == 0 {
                    return None;
                }
            } else if token.kind != TokenKind::TokPunct {
                return None;
            } else if token.symbol == Symbol::Less {
                depth += 1;
            } else if matches!(token.symbol, Symbol::Greater | Symbol::ShiftRight) {
                depth -= if token.symbol == Symbol::Greater {
                    1
                } else {
                    2
                };
                if depth < 0 {
                    return None;
                }
                if depth == 0 {
                    return Some(offset + 1);
                }
            } else if !matches!(
                token.symbol,
                Symbol::Comma | Symbol::Dot | Symbol::HashBracket | Symbol::RightBracket
            ) {
                return None;
            }
            offset += 1;
        }
        None
    }

    fn is_constant_argument_token(&self, offset: usize) -> bool {
        let token = self.peek_token(offset);
        token.kind == TokenKind::TokInt
            || (token.symbol == Symbol::Minus
                && self.peek_token(offset + 1).kind == TokenKind::TokInt)
    }

    fn is_known_type(&self, name: &str) -> bool {
        self.known_types.iter().any(|known| known == name)
    }

    fn is_type_name_ahead(&self, name: &str) -> bool {
        self.type_names.iter().any(|tn| tn == name)
            || self.is_known_type(name)
            || is_primitive_type_name(name)
            || (starts_upper(name) && !is_constant_name(name))
    }

    fn parse_member_name(&mut self) -> Ident {
        if self.is_at(Symbol::KeywordFrom) || self.is_at(Symbol::KeywordOf) {
            return self.advance_ident();
        }
        self.expect_ident()
    }

    fn is_literal_type_args_ahead(&self) -> bool {
        let mut depth = 0_i32;
        let mut offset = 0_usize;
        while self.index + offset < self.tokens.len() {
            let token = self.peek_token(offset);
            if token.kind == TokenKind::TokIdent || self.is_constant_argument_token(offset) {
                if depth == 0 {
                    return false;
                }
            } else if token.kind != TokenKind::TokPunct {
                return false;
            } else if token.symbol == Symbol::Less {
                depth += 1;
            } else if matches!(token.symbol, Symbol::Greater | Symbol::ShiftRight) {
                depth -= if token.symbol == Symbol::Greater {
                    1
                } else {
                    2
                };
                if depth < 0 {
                    return false;
                }
                if depth == 0 {
                    return self.peek_token(offset + 1).symbol == Symbol::LeftBrace;
                }
            } else if !matches!(
                token.symbol,
                Symbol::Comma | Symbol::Dot | Symbol::HashBracket | Symbol::RightBracket
            ) {
                return false;
            }
            offset += 1;
        }
        false
    }

    fn parse_literal_type_args(&mut self) -> Vec<TypeExpr> {
        self.expect(Symbol::Less);
        let mut arguments = Vec::new();
        while self.is_ok() {
            arguments.push(self.parse_type());
            self.reject_type_arithmetic();
            if !self.accept(Symbol::Comma) {
                break;
            }
        }
        self.expect(Symbol::Greater);
        arguments
    }

    fn parse_map_lit(&mut self, pos: Pos, type_arguments: Vec<TypeExpr>) -> ExprId {
        self.expect(Symbol::LeftBrace);
        self.skip_newlines();
        let mut keys = Vec::new();
        let mut values = Vec::new();
        while self.is_ok() && !self.is_at(Symbol::RightBrace) {
            let key = if self.accept(Symbol::LeftBracket) {
                let expr = self.parse_expr();
                self.expect(Symbol::RightBracket);
                expr
            } else {
                let expr = self.parse_expr();
                if self.is_ok() && !is_literal_key(self.arena, expr) {
                    let expr_pos = self.arena[expr].pos();
                    self.fail_at(
                        expr_pos,
                        "E0035",
                        "a map key that is not a literal is written [key]: value",
                    );
                    break;
                }
                expr
            };
            self.expect(Symbol::Colon);
            keys.push(key);
            values.push(self.parse_expr());
            self.skip_newlines();
            if !self.accept(Symbol::Comma) {
                break;
            }
            self.skip_newlines();
        }
        self.skip_newlines();
        self.expect(Symbol::RightBrace);
        let id = self.new_id();
        self.alloc_expr(Expr::MapLit {
            id,
            pos,
            data: Box::new(MapLitData {
                type_arguments,
                keys,
                values,
            }),
        })
    }

    fn is_struct_lit_ahead(&self) -> bool {
        let mut offset = 1_usize;
        while self.peek_token(offset).kind == TokenKind::TokNewline {
            offset += 1;
        }
        if self.index + offset + 1 >= self.tokens.len() {
            return false;
        }
        let first = self.peek_token(offset);
        if matches!(first.symbol, Symbol::RightBrace | Symbol::Ellipsis) {
            return true;
        }
        let second = self.peek_token(offset + 1);
        if first.kind == TokenKind::TokString && second.symbol == Symbol::Colon {
            return true;
        }
        if first.kind != TokenKind::TokIdent
            || second.symbol != Symbol::Colon
            || self.index + offset + 2 >= self.tokens.len()
        {
            return false;
        }
        let third = self.peek_token(offset + 2);
        !matches!(third.symbol, Symbol::KeywordFor | Symbol::KeywordWhile)
    }

    fn parse_block_expr(&mut self) -> ExprId {
        let pos = token_pos(self.current_token());
        let block = self.parse_block();
        let id = self.new_id();
        self.alloc_expr(Expr::BlockExpr {
            id,
            pos,
            block: Box::new(block),
        })
    }

    fn parse_if_expr(&mut self) -> ExprId {
        let pos = self.expect(Symbol::KeywordIf);
        self.expect(Symbol::LeftParen);
        let condition = self.parse_expr();
        self.expect(Symbol::RightParen);
        let then_branch = self.parse_block_expr();
        let saved_index = self.index;
        self.skip_newlines();
        if self.is_ok() && !self.accept(Symbol::KeywordElse) {
            self.index = saved_index;
            self.expect(Symbol::KeywordElse);
        }
        let else_branch = if self.is_at(Symbol::KeywordIf) {
            stacker::maybe_grow(64 * 1024, 1024 * 1024, || {
                let start_index = self.index;
                let outer_height = self.enter_node(1);
                let branch = self.parse_if_expr();
                self.leave_node(outer_height, 1, start_index);
                branch
            })
        } else {
            self.parse_block_expr()
        };
        let then_block = create_return_block(self.arena, then_branch);
        let else_block = create_return_block(self.arena, else_branch);
        let else_stmt = self.alloc_stmt(Stmt::BlockStmt(Box::new(else_block)));
        let if_statement = self.alloc_stmt(Stmt::IfStmt(Box::new(IfStmtData {
            pos,
            condition,
            then: then_block,
            or_else: Some(else_stmt),
        })));
        let id = self.new_id();
        self.alloc_expr(Expr::BlockExpr {
            id,
            pos,
            block: Box::new(Block {
                pos,
                end: pos,
                statements: vec![if_statement],
                is_unsafe: false,
                keyword_pos: None,
            }),
        })
    }

    fn parse_struct_lit(
        &mut self,
        type_name: SmolStr,
        type_arguments: Vec<TypeExpr>,
        pos: Pos,
    ) -> ExprId {
        self.expect(Symbol::LeftBrace);
        self.skip_newlines();
        let mut fields = Vec::new();
        let mut spread = None;
        while self.is_ok() && !self.is_at(Symbol::RightBrace) {
            if self.is_at(Symbol::Ellipsis) {
                if spread.is_some() || !fields.is_empty() {
                    self.fail_here(
                        "E0036",
                        "a struct literal has at most one spread, and it comes first",
                    );
                    break;
                }
                self.advance();
                spread = Some(self.parse_expr());
                self.skip_newlines();
                if !self.accept(Symbol::Comma) {
                    break;
                }
                self.skip_newlines();
                continue;
            }
            let field_start = self.index;
            let name = self.expect_ident();
            let name_pos = name.pos;
            if self.is_ok() && (self.is_at(Symbol::Comma) || self.is_at(Symbol::RightBrace)) {
                let shorthand_id = self.new_id();
                let shorthand_value = self.alloc_expr(Expr::Ident {
                    id: shorthand_id,
                    pos: name_pos,
                    name: name.name.clone(),
                });
                fields.push(FieldInit {
                    pos: name_pos,
                    name: name.name,
                    value: shorthand_value,
                    is_shorthand: true,
                });
            } else {
                self.expect(Symbol::Colon);
                let value = self.parse_expr();
                fields.push(FieldInit {
                    pos: name_pos,
                    name: name.name,
                    value,
                    is_shorthand: false,
                });
            }
            if self.collector.enabled {
                self.note_key(TriviaKey::pos(b'f', name_pos), field_start);
            }
            self.skip_newlines();
            if !self.accept(Symbol::Comma) {
                break;
            }
            self.skip_newlines();
        }
        self.skip_newlines();
        self.expect(Symbol::RightBrace);
        let id = self.new_id();
        self.alloc_expr(Expr::StructLit {
            id,
            pos,
            data: Box::new(StructLitData {
                type_name,
                type_arguments,
                fields,
                spread,
            }),
        })
    }

    fn parse_primary(&mut self) -> ExprId {
        let start_index = self.index;
        let expression = self.parse_primary_body();
        self.note_expr(start_index, expression);
        expression
    }

    fn parse_primary_body(&mut self) -> ExprId {
        let token_index = self.index;
        let token = self.current_token();
        let pos = token_pos(token);
        let kind = token.kind;
        let symbol = token.symbol;
        let end = Pos {
            line: token.end_line,
            column: token.end_column,
        };
        match kind {
            TokenKind::TokInt => {
                let text = self.advance_text();
                let id = self.new_id();
                return self.alloc_expr(Expr::IntLit { id, pos, text });
            }
            TokenKind::TokFloat => {
                let text = self.advance_text();
                let id = self.new_id();
                return self.alloc_expr(Expr::FloatLit { id, pos, text });
            }
            TokenKind::TokString => {
                let value = self.advance_text();
                let id = self.new_id();
                return self.alloc_expr(Expr::StringLit {
                    id,
                    pos,
                    value,
                    end,
                });
            }
            TokenKind::TokChar => {
                let value = self.advance_text();
                let id = self.new_id();
                return self.alloc_expr(Expr::CharLit { id, pos, value });
            }
            TokenKind::TokTemplate => {
                if self.is_template_after_name_line() {
                    self.fail_at(
                        pos,
                        "E1203",
                        "a template at the start of a line is not tagged by the name that ends the line before; join the lines to tag it",
                    );
                    return self.dummy_expr();
                }
                self.advance();
                return self.parse_template(token_index);
            }
            TokenKind::TokIdent => {
                let name = self.advance_text();
                if matches!(name.as_str(), "this" | "new" | "try" | "throw") {
                    self.report_habit_word(token_index);
                }
                if name == "null" || name == "undefined" {
                    let len = i32::try_from(name.chars().count()).unwrap_or(i32::MAX);
                    self.fail_at_fix(
                        pos,
                        "E0038",
                        vec![fixes::create_fix(
                            "use None",
                            vec![fixes::create_edit(
                                pos,
                                fixes::move_column(pos, len),
                                "None",
                            )],
                        )],
                        format!("there is no {name}; use `None` with an `Option` type"),
                    );
                    return self.dummy_expr();
                }
                let id = self.new_id();
                return self.alloc_expr(Expr::Ident { id, pos, name });
            }
            TokenKind::TokKeyword => match symbol {
                Symbol::KeywordTrue | Symbol::KeywordFalse => {
                    self.advance();
                    let id = self.new_id();
                    return self.alloc_expr(Expr::BoolLit {
                        id,
                        pos,
                        value: symbol == Symbol::KeywordTrue,
                    });
                }
                Symbol::KeywordMatch => return self.parse_match(),
                Symbol::KeywordIf => return self.parse_if_expr(),
                Symbol::KeywordAsync => return self.parse_async_expr(),
                Symbol::KeywordYield => {
                    self.fail_at(
                        pos,
                        "E0046",
                        "`yield` is a statement, so it cannot be part of an expression",
                    );
                    return self.dummy_expr();
                }
                _ => {}
            },
            TokenKind::TokPunct => match symbol {
                Symbol::LeftParen => {
                    if self.is_arrow_ahead() {
                        return self.parse_arrow();
                    }
                    self.advance();
                    let inner = self.parse_expr();
                    self.expect(Symbol::RightParen);
                    if self.collector.enabled && self.is_ok() {
                        let inner_id = self.arena[inner].id();
                        self.collector.parenthesized.insert(inner_id);
                    }
                    return inner;
                }
                Symbol::LeftBracket | Symbol::HashBracket => {
                    self.advance();
                    let mut elements = Vec::new();
                    while self.is_ok() && !self.is_at(Symbol::RightBracket) {
                        elements.push(self.parse_expr());
                        if !self.accept(Symbol::Comma) {
                            break;
                        }
                    }
                    self.expect(Symbol::RightBracket);
                    let id = self.new_id();
                    return self.alloc_expr(Expr::ArrayLit {
                        id,
                        pos,
                        elements: elements.into_boxed_slice(),
                        is_tuple: symbol == Symbol::HashBracket,
                    });
                }
                Symbol::LeftBrace => {
                    if self.is_struct_lit_ahead() {
                        return self.parse_struct_lit(SmolStr::new_static(""), Vec::new(), pos);
                    }
                    return self.parse_block_expr();
                }
                _ => {}
            },
            TokenKind::TokEof | TokenKind::TokNewline => {}
        }
        if symbol == Symbol::Question {
            self.fail_at(
                pos,
                "E0934",
                "a conditional expression that spans lines must be wrapped in parentheses, as in `(cond ? a : b)`",
            );
            return self.dummy_expr();
        }
        let desc = describe_token(self.current_token());
        self.fail_at(
            pos,
            "E0039",
            format!("expected an expression, found {desc}"),
        );
        self.dummy_expr()
    }

    fn parse_async_expr(&mut self) -> ExprId {
        let start_index = self.index;
        let pos = self.advance_pos();
        if self.is_at(Symbol::LeftBrace) {
            let block = self.parse_block_expr();
            self.note_expr(start_index + 1, block);
            let id = self.new_id();
            return self.alloc_expr(Expr::AsyncExpr {
                id,
                pos,
                body: block,
            });
        }
        if self.is_at(Symbol::LeftParen) && self.is_arrow_ahead() {
            let arrow = self.parse_arrow();
            self.note_expr(start_index + 1, arrow);
            let id = self.new_id();
            return self.alloc_expr(Expr::AsyncExpr {
                id,
                pos,
                body: arrow,
            });
        }
        let found = describe_token(self.current_token());
        self.fail_at(
            pos,
            "E1108",
            format!(
                "async must be followed by function, an arrow function or a block, found {found}"
            ),
        );
        self.dummy_expr()
    }

    fn parse_template(&mut self, token_index: usize) -> ExprId {
        let token = &self.tokens[token_index];
        let pos = token_pos(token);
        let end = Pos {
            line: token.end_line,
            column: token.end_column,
        };
        let pieces = self.split_template(token_index, false);
        if !self.is_ok() {
            return self.dummy_expr();
        }
        let mut parts = Vec::new();
        let mut holes = pieces.holes.into_iter();
        for (index, part) in pieces.parts.into_iter().enumerate() {
            if let Ok(text) = part.decoded {
                let literal_id = pieces.literal_ids[index];
                if literal_id >= 0 {
                    parts.push(self.alloc_expr(Expr::StringLit {
                        id: literal_id,
                        pos,
                        value: text,
                        end,
                    }));
                }
            }
            if let Some(hole) = holes.next() {
                parts.push(hole);
            }
        }
        let id = self.new_id();
        self.alloc_expr(Expr::TemplateLit {
            id,
            pos,
            parts: parts.into_boxed_slice(),
        })
    }

    fn parse_tagged_template(&mut self, tag: ExprId, token_index: usize) -> ExprId {
        let token = &self.tokens[token_index];
        let pos = token_pos(token);
        let end = Pos {
            line: token.end_line,
            column: token.end_column,
        };
        let pieces = self.split_template(token_index, true);
        if !self.is_ok() {
            return self.dummy_expr();
        }
        let parts_id = self.new_id();
        let parts_expr = self.alloc_expr(Expr::TemplateParts {
            id: parts_id,
            pos,
            parts: pieces.parts.into_boxed_slice(),
        });
        let values_id = self.new_id();
        let values_expr = self.alloc_expr(Expr::ArrayLit {
            id: values_id,
            pos,
            elements: pieces.holes.into_boxed_slice(),
            is_tuple: false,
        });
        let call_id = self.new_id();
        self.facts.call_ends.insert(call_id, end);
        self.facts.tagged_calls.insert(call_id);
        self.alloc_expr(Expr::CallExpr {
            id: call_id,
            pos,
            data: Box::new(CallExprData {
                callee: tag,
                type_arguments: Vec::new(),
                arguments: vec![
                    Arg {
                        pos,
                        name: None,
                        is_mutable: false,
                        value: parts_expr,
                    },
                    Arg {
                        pos,
                        name: None,
                        is_mutable: false,
                        value: values_expr,
                    },
                ],
            }),
        })
    }

    fn split_template(&mut self, token_index: usize, tagged: bool) -> TemplatePieces {
        let token = &self.tokens[token_index];
        let pos = token_pos(token);
        let mut part_pos = Pos {
            line: token.line,
            column: token.column + 1,
        };
        let raw: Vec<char> = token.text.chars().collect();
        let count = raw.len();
        let mut parts = Vec::new();
        let mut holes = Vec::new();
        let mut literal_ids = Vec::new();
        let mut text = String::new();
        let mut part_error: Option<TemplatePartError> = None;
        let mut part_start = 0_usize;
        let mut index = 0_usize;
        let mut scanned = 0_usize;
        let mut cursor = part_pos;
        while self.is_ok() && index < count {
            let character = raw[index];
            if character == '\\' {
                cursor = advance_position(&raw, scanned, index, cursor);
                scanned = index;
                match lexer::decode_escape(&raw, index, cursor.line, cursor.column) {
                    Err(error) => {
                        let error_pos = Pos {
                            line: error.line,
                            column: error.column,
                        };
                        if !tagged {
                            self.fail_at(error_pos, error.code, error.message);
                            return TemplatePieces {
                                parts: Vec::new(),
                                holes: Vec::new(),
                                literal_ids: Vec::new(),
                            };
                        }
                        if part_error.is_none() {
                            part_error = Some(TemplatePartError {
                                code: error.code,
                                message: error.message,
                                pos: error_pos,
                            });
                        }
                        index += 2;
                        continue;
                    }
                    Ok(escaped) => {
                        text.push_str(&escaped.text);
                        index = escaped.end;
                        continue;
                    }
                }
            }
            if character == '$' && index + 1 < count && raw[index + 1] == '{' {
                let Some(close_index) = find_interpolation_end(&raw, index + 2) else {
                    self.fail_at(pos, "E0040", "unterminated ${ in template string");
                    return TemplatePieces {
                        parts: Vec::new(),
                        holes: Vec::new(),
                        literal_ids: Vec::new(),
                    };
                };
                literal_ids.push(self.take_literal_id(tagged, &text));
                parts.push(create_template_part(
                    &raw,
                    part_start,
                    index,
                    std::mem::take(&mut text),
                    part_error.take(),
                    part_pos,
                ));
                let source: String = raw[index + 2..close_index - 1].iter().collect();
                cursor = advance_position(&raw, scanned, index + 2, cursor);
                scanned = index + 2;
                let lexed = match lexer::lex_from(&source, cursor.line, cursor.column) {
                    Ok(toks) => toks,
                    Err(error) => {
                        self.fail_at(
                            pos,
                            "E0041",
                            format!("in template string: {}", lexer::format_lex_error(&error)),
                        );
                        return TemplatePieces {
                            parts: Vec::new(),
                            holes: Vec::new(),
                            literal_ids: Vec::new(),
                        };
                    }
                };
                for inner_token in &lexed {
                    self.facts.template_token_ends.insert(
                        token_pos(inner_token),
                        Pos {
                            line: inner_token.end_line,
                            column: inner_token.end_column,
                        },
                    );
                }
                collect_referenced_names(&mut self.facts.referenced, &lexed);
                let mut inner_parser =
                    Parser::new(self.arena, lexed, self.next_id, self.known_types, false);
                inner_parser.depth = self.depth;
                inner_parser.height = self.height;
                let expression = inner_parser.parse_expr();
                self.next_id = inner_parser.next_id;
                self.height = inner_parser.height;
                self.facts
                    .template_token_ends
                    .extend(inner_parser.facts.template_token_ends);
                self.facts.referenced.extend(inner_parser.facts.referenced);
                self.facts.call_ends.extend(inner_parser.facts.call_ends);
                self.facts
                    .tagged_calls
                    .extend(inner_parser.facts.tagged_calls);
                if let Some(diagnostic) = inner_parser.failed {
                    self.fail_at(diagnostic.pos, diagnostic.code, diagnostic.message);
                    return TemplatePieces {
                        parts: Vec::new(),
                        holes: Vec::new(),
                        literal_ids: Vec::new(),
                    };
                }
                holes.push(expression);
                index = close_index;
                cursor = advance_position(&raw, scanned, index, cursor);
                scanned = index;
                part_start = index;
                part_pos = cursor;
                continue;
            }
            text.push(character);
            index += 1;
        }
        literal_ids.push(self.take_literal_id(tagged, &text));
        parts.push(create_template_part(
            &raw, part_start, count, text, part_error, part_pos,
        ));
        TemplatePieces {
            parts,
            holes,
            literal_ids,
        }
    }

    const fn take_literal_id(&mut self, tagged: bool, text: &str) -> NodeId {
        if tagged || text.is_empty() {
            return -1;
        }
        self.new_id()
    }

    fn parse_match(&mut self) -> ExprId {
        let pos = self.expect(Symbol::KeywordMatch);
        self.expect(Symbol::LeftParen);
        let subject = self.parse_expr();
        self.expect(Symbol::RightParen);
        self.expect(Symbol::LeftBrace);
        self.skip_newlines();
        let mut arms = Vec::new();
        while self.is_ok() && !self.is_at(Symbol::RightBrace) {
            let arm_pos = token_pos(self.current_token());
            let arm_start = self.index;
            let pattern = self.parse_pattern();
            let guard = if self.accept(Symbol::KeywordIf) {
                self.expect(Symbol::LeftParen);
                let g = self.parse_expr();
                self.expect(Symbol::RightParen);
                Some(g)
            } else {
                None
            };
            self.expect(Symbol::Arrow);
            if self.is_at(Symbol::LeftBrace) {
                let block = self.parse_block();
                arms.push(MatchArm {
                    pos: arm_pos,
                    pattern,
                    guard,
                    body: None,
                    block: Some(block),
                    next: arm_pos,
                });
            } else {
                let body = self.parse_expr();
                arms.push(MatchArm {
                    pos: arm_pos,
                    pattern,
                    guard,
                    body: Some(body),
                    block: None,
                    next: arm_pos,
                });
            }
            if self.collector.enabled {
                self.note_key(TriviaKey::pos(b'a', arm_pos), arm_start);
            }
            self.accept(Symbol::Comma);
            self.skip_newlines();
            if let Some(last) = arms.last_mut() {
                last.next = token_pos(self.current_token());
            }
        }
        self.expect(Symbol::RightBrace);
        let id = self.new_id();
        self.alloc_expr(Expr::MatchExpr {
            id,
            pos,
            data: Box::new(MatchExprData { subject, arms }),
        })
    }

    fn parse_pattern(&mut self) -> PatId {
        stacker::maybe_grow(64 * 1024, 1024 * 1024, || {
            let start_index = self.index;
            let outer_height = self.enter_node(NEST_COST);
            if !self.is_ok() {
                self.leave_node(outer_height, NEST_COST, start_index);
                return self.dummy_pattern();
            }
            let pattern = self.parse_pattern_alternatives();
            self.leave_node(outer_height, NEST_COST, start_index);
            pattern
        })
    }

    fn parse_pattern_alternatives(&mut self) -> PatId {
        let start_index = self.index;
        let pos = token_pos(self.current_token());
        let first = self.parse_single_pattern();
        if !self.is_ok() || !self.is_alternative_ahead() {
            return first;
        }
        let mut alternatives = vec![first];
        while self.is_ok() && self.is_alternative_ahead() {
            self.skip_newlines();
            self.advance();
            self.skip_newlines();
            alternatives.push(self.parse_single_pattern());
        }
        let pat_id = self.new_id();
        let pattern = self.alloc_pattern(Pattern::PatOr {
            id: pat_id,
            pos,
            alternatives: alternatives.into_boxed_slice(),
        });
        if self.collector.enabled && self.is_ok() {
            self.note_key(TriviaKey::id(pat_id), start_index);
        }
        pattern
    }

    fn is_alternative_ahead(&self) -> bool {
        let mut offset = 0_usize;
        while self.peek_token(offset).kind == TokenKind::TokNewline {
            offset += 1;
        }
        self.peek_token(offset).symbol == Symbol::Pipe
    }

    fn parse_single_pattern(&mut self) -> PatId {
        let start_index = self.index;
        let pattern = self.parse_pattern_body();
        if self.collector.enabled && self.is_ok() {
            let pat_id = self.arena[pattern].id();
            self.note_key(TriviaKey::id(pat_id), start_index);
        }
        pattern
    }

    fn parse_pattern_body(&mut self) -> PatId {
        let token = self.current_token();
        let pos = token_pos(token);
        let kind = token.kind;
        let symbol = token.symbol;
        if self.contract_pattern && is_comparison_token(token) {
            let operator = self.advance_text();
            let saved_contract = self.contract_pattern;
            self.contract_pattern = false;
            let bound = self.parse_unary();
            self.contract_pattern = saved_contract;
            let id = self.new_id();
            return self.alloc_pattern(Pattern::PatCompare {
                id,
                pos,
                operator,
                bound,
            });
        }
        if symbol == Symbol::LeftBrace {
            self.advance();
            self.skip_newlines();
            let mut fields = Vec::new();
            while self.is_ok() && !self.is_at(Symbol::RightBrace) {
                let field_start = self.index;
                let name = self.expect_ident();
                let name_pos = name.pos;
                if self.accept(Symbol::Colon) {
                    let subpattern = self.parse_pattern();
                    fields.push(FieldPattern {
                        pos: name_pos,
                        name: name.name,
                        pattern: subpattern,
                    });
                } else {
                    let shorthand_id = self.new_id();
                    self.facts.shorthand_ids.insert(shorthand_id);
                    let shorthand = self.alloc_pattern(Pattern::PatName {
                        id: shorthand_id,
                        pos: name_pos,
                        name: name.name.clone(),
                    });
                    fields.push(FieldPattern {
                        pos: name_pos,
                        name: name.name,
                        pattern: shorthand,
                    });
                }
                if self.collector.enabled {
                    self.note_key(TriviaKey::pos(b'f', name_pos), field_start);
                }
                self.skip_newlines();
                if !self.accept(Symbol::Comma) {
                    break;
                }
                self.skip_newlines();
            }
            self.skip_newlines();
            self.expect(Symbol::RightBrace);
            let id = self.new_id();
            return self.alloc_pattern(Pattern::PatStruct {
                id,
                pos,
                fields: fields.into_boxed_slice(),
            });
        }
        if symbol == Symbol::HashBracket {
            self.advance();
            let arguments = self.parse_pattern_list(Symbol::RightBracket);
            let id = self.new_id();
            return self.alloc_pattern(Pattern::PatTuple {
                id,
                pos,
                arguments: arguments.into_boxed_slice(),
            });
        }
        if symbol == Symbol::LeftBracket {
            return self.parse_array_pattern();
        }
        if symbol == Symbol::Minus {
            self.advance();
            let number = self.current_token();
            if !matches!(number.kind, TokenKind::TokInt | TokenKind::TokFloat) {
                let num_pos = token_pos(number);
                let desc = describe_token(number);
                self.fail_at(
                    num_pos,
                    "E0042",
                    format!("expected a number after - in a pattern, found {desc}"),
                );
                return self.dummy_pattern();
            }
            let operand = self.parse_primary();
            let lit_id = self.new_id();
            let literal = self.alloc_expr(Expr::UnaryExpr {
                id: lit_id,
                pos,
                operator: SmolStr::new_static("-"),
                operand,
            });
            let id = self.new_id();
            return self.alloc_pattern(Pattern::PatLit { id, pos, literal });
        }
        if matches!(
            kind,
            TokenKind::TokInt | TokenKind::TokFloat | TokenKind::TokString | TokenKind::TokChar
        ) || matches!(symbol, Symbol::KeywordTrue | Symbol::KeywordFalse)
        {
            let literal = self.parse_primary();
            let id = self.new_id();
            return self.alloc_pattern(Pattern::PatLit { id, pos, literal });
        }
        let first = self.expect_ident();
        if !self.is_ok() {
            return self.dummy_pattern();
        }
        if first.name == "_" {
            let id = self.new_id();
            return self.alloc_pattern(Pattern::PatWildcard { id, pos });
        }
        let mut is_constructor = false;
        let mut enum_name = String::new();
        let mut name = first.name;
        while self.is_ok() && self.accept(Symbol::Dot) {
            is_constructor = true;
            if !enum_name.is_empty() {
                enum_name.push('.');
            }
            enum_name.push_str(&name);
            name = self.expect_ident().name;
        }
        if self.accept(Symbol::LeftParen) {
            let arguments = self.parse_pattern_list(Symbol::RightParen);
            let id = self.new_id();
            return self.alloc_pattern(Pattern::PatCtor {
                id,
                pos,
                data: Box::new(PatCtorData {
                    enum_name: SmolStr::new(enum_name),
                    name,
                    arguments,
                    bare: false,
                }),
            });
        }
        if is_constructor {
            let id = self.new_id();
            return self.alloc_pattern(Pattern::PatCtor {
                id,
                pos,
                data: Box::new(PatCtorData {
                    enum_name: SmolStr::new(enum_name),
                    name,
                    arguments: Vec::new(),
                    bare: true,
                }),
            });
        }
        let id = self.new_id();
        self.alloc_pattern(Pattern::PatName { id, pos, name })
    }

    fn parse_array_pattern(&mut self) -> PatId {
        let pos = self.advance_pos();
        self.skip_newlines();
        let mut elements = Vec::new();
        let mut rest = None;
        while self.is_ok() && !self.is_at(Symbol::RightBracket) {
            if self.is_at(Symbol::Ellipsis) {
                self.advance();
                let start_index = self.index;
                let name = self.expect_ident();
                if !self.is_ok() {
                    return self.dummy_pattern();
                }
                let rest_id = self.new_id();
                let rest_pattern = if name.name == "_" {
                    self.alloc_pattern(Pattern::PatWildcard {
                        id: rest_id,
                        pos: name.pos,
                    })
                } else {
                    self.alloc_pattern(Pattern::PatName {
                        id: rest_id,
                        pos: name.pos,
                        name: name.name,
                    })
                };
                self.note_key(TriviaKey::id(rest_id), start_index);
                rest = Some(rest_pattern);
            } else {
                elements.push(self.parse_pattern());
            }
            self.skip_newlines();
            if !self.is_at(Symbol::Comma) {
                break;
            }
            if rest.is_some() {
                self.fail_here(
                    "E0722",
                    "`...` must be the last element of an array pattern, and appear once",
                );
                return self.dummy_pattern();
            }
            self.advance();
            self.skip_newlines();
        }
        self.expect(Symbol::RightBracket);
        let id = self.new_id();
        self.alloc_pattern(Pattern::PatArray {
            id,
            pos,
            elements: elements.into_boxed_slice(),
            rest,
        })
    }

    fn parse_pattern_list(&mut self, close: Symbol) -> Vec<PatId> {
        let mut list = Vec::new();
        self.skip_newlines();
        while self.is_ok() && !self.is_at(close) {
            list.push(self.parse_pattern());
            self.skip_newlines();
            if !self.accept(Symbol::Comma) {
                break;
            }
            self.skip_newlines();
        }
        self.expect(close);
        list
    }
}

fn describe_token(token: &Token) -> String {
    if token.kind == TokenKind::TokEof {
        return String::from("end of file");
    }
    if token.kind == TokenKind::TokNewline {
        return String::from("line break");
    }
    quote_go(&token.text)
}

fn create_dummy_expr() -> Expr {
    Expr::Ident {
        id: -1,
        pos: Pos::default(),
        name: SmolStr::new_static(""),
    }
}

const fn create_dummy_pattern() -> Pattern {
    Pattern::PatWildcard {
        id: -1,
        pos: Pos { line: 0, column: 0 },
    }
}

fn create_return_block(arena: &mut AstArena, value: ExprId) -> Block {
    let pos = arena[value].pos();
    let stmt = arena.alloc_stmt(Stmt::ReturnStmt {
        pos,
        value: Some(value),
    });
    Block {
        pos,
        end: pos,
        statements: vec![stmt],
        is_unsafe: false,
        keyword_pos: None,
    }
}

const fn is_throw_operand(token: &Token) -> bool {
    matches!(
        token.kind,
        TokenKind::TokIdent
            | TokenKind::TokString
            | TokenKind::TokTemplate
            | TokenKind::TokInt
            | TokenKind::TokFloat
            | TokenKind::TokChar
    )
}

fn describe_known_attributes() -> String {
    KNOWN_ATTRIBUTES
        .iter()
        .map(|row| format!("@{}", row.name))
        .collect::<Vec<_>>()
        .join(", ")
}

fn is_library_name(name: &str) -> bool {
    !name.is_empty()
        && !name.starts_with('-')
        && name
            .chars()
            .all(|ch| ch.is_ascii_alphanumeric() || matches!(ch, '_' | '.' | '+' | '-'))
}

fn is_requires_word(token: &Token) -> bool {
    token.kind == TokenKind::TokIdent && token.text == "requires"
}

fn is_refinement_start(token: &Token) -> bool {
    is_comparison_token(token)
        || matches!(token.kind, TokenKind::TokInt | TokenKind::TokString)
        || token.symbol == Symbol::Minus
}

const fn is_comparison_token(token: &Token) -> bool {
    matches!(
        token.symbol,
        Symbol::Less
            | Symbol::LessEqual
            | Symbol::Greater
            | Symbol::GreaterEqual
            | Symbol::NotEqual
    )
}

fn create_named_type(ident: Ident) -> TypeExpr {
    TypeExpr {
        pos: ident.pos,
        name: ident.name,
        ..TypeExpr::default()
    }
}

fn find_paren_closers(tokens: &[Token]) -> Vec<Option<usize>> {
    let mut closers = vec![None; tokens.len()];
    let mut open = Vec::new();
    for (index, token) in tokens.iter().enumerate() {
        if token.symbol == Symbol::LeftParen {
            open.push(index);
        } else if token.symbol == Symbol::RightParen
            && let Some(start) = open.pop()
        {
            closers[start] = Some(index);
        }
    }
    closers
}

fn is_result_type_then_arrow(tokens: &[Token], start: usize) -> bool {
    let mut depth = 0_i32;
    for token in &tokens[start..] {
        if matches!(token.kind, TokenKind::TokNewline | TokenKind::TokEof) {
            return false;
        }
        if token.kind == TokenKind::TokPunct {
            match token.symbol {
                Symbol::LeftParen | Symbol::LeftBracket | Symbol::Less => depth += 1,
                Symbol::RightParen | Symbol::RightBracket | Symbol::Greater => depth -= 1,
                Symbol::ShiftRight => depth -= 2,
                Symbol::Arrow if depth == 0 => return true,
                Symbol::Question
                | Symbol::Colon
                | Symbol::Comma
                | Symbol::LeftBrace
                | Symbol::RightBrace
                | Symbol::Semicolon
                    if depth == 0 =>
                {
                    return false;
                }
                _ => {}
            }
            if depth < 0 {
                return false;
            }
        }
    }
    false
}

fn is_name_chain(arena: &AstArena, expression: ExprId) -> bool {
    let mut current = expression;
    loop {
        match arena[current] {
            Expr::Ident { .. } => return true,
            Expr::FieldExpr { target, .. } => current = target,
            _ => return false,
        }
    }
}

fn is_constant_name(name: &str) -> bool {
    name.len() >= 2 && !name.bytes().any(|b| b.is_ascii_lowercase())
}

fn is_primitive_type_name(text: &str) -> bool {
    matches!(text, "int" | "f64" | "bool" | "char" | "string" | "void")
}

fn starts_upper(text: &str) -> bool {
    text.as_bytes().first().is_some_and(u8::is_ascii_uppercase)
}

fn is_literal_key(arena: &AstArena, mut expression: ExprId) -> bool {
    while let Expr::UnaryExpr {
        ref operator,
        operand,
        ..
    } = arena[expression]
    {
        if operator != "-" {
            return false;
        }
        expression = operand;
    }
    matches!(
        arena[expression],
        Expr::IntLit { .. }
            | Expr::FloatLit { .. }
            | Expr::StringLit { .. }
            | Expr::CharLit { .. }
            | Expr::BoolLit { .. }
    )
}

fn find_interpolation_end(raw: &[char], start: usize) -> Option<usize> {
    // `0` entries mark nested template bodies; positive entries mark brace depth inside `${...}`
    let mut stack = vec![1_usize];
    let mut index = start;
    while let Some(depth) = stack.last_mut() {
        if index >= raw.len() {
            return None;
        }
        let character = raw[index];
        index += 1;
        if *depth > 0 {
            match character {
                '{' => *depth += 1,
                '}' => {
                    *depth -= 1;
                    if *depth == 0 {
                        stack.pop();
                        if stack.is_empty() {
                            return Some(index);
                        }
                    }
                }
                '"' | '\'' => index = find_quote_end(raw, index, character)?,
                '`' => stack.push(0),
                _ => {}
            }
        } else {
            match character {
                '`' => {
                    stack.pop();
                }
                '\\' => index += 1,
                '$' if index < raw.len() && raw[index] == '{' => {
                    index += 1;
                    stack.push(1);
                }
                _ => {}
            }
        }
    }
    None
}

const fn find_quote_end(raw: &[char], start: usize, quote: char) -> Option<usize> {
    let mut index = start;
    while index < raw.len() {
        let character = raw[index];
        index += 1;
        if character == quote {
            return Some(index);
        }
        if character == '\\' {
            index += 1;
        }
    }
    None
}

fn advance_position(raw: &[char], from_index: usize, to_index: usize, start: Pos) -> Pos {
    let mut line = start.line;
    let mut column = start.column;
    for &ch in &raw[from_index..to_index] {
        if ch == '\n' {
            line += 1;
            column = 1;
        } else {
            column += 1;
        }
    }
    Pos { line, column }
}

fn create_template_part(
    raw: &[char],
    start: usize,
    end: usize,
    text: String,
    failure: Option<TemplatePartError>,
    pos: Pos,
) -> TemplatePart {
    let raw_str: String = raw[start..end].iter().collect();
    let decoded = failure.map_or_else(|| Ok(SmolStr::new(text)), Err);
    TemplatePart {
        raw: SmolStr::new(raw_str),
        decoded,
        pos,
    }
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;

    use smol_str::SmolStr;

    use super::{parse_arc, parse_into_file};
    use crate::ast::Decl;
    use crate::idcheck;

    #[test]
    fn parse_arc_shares_caller_source_buffer() {
        let source: Arc<str> = Arc::from("function add(a: int, b: int): int { return a + b }\n");
        let parsed = parse_arc(Arc::clone(&source), 0)
            .unwrap_or_else(|err| panic!("parse_arc: {}", err.message));
        assert!(
            Arc::ptr_eq(&parsed.file.facts.source, &source),
            "SourceFacts.source must share the caller Arc<str>"
        );
    }

    #[test]
    fn parse_into_file_appends_arena_and_rolls_back_on_error() {
        let base_src: Arc<str> = Arc::from("struct Point { x: int }\n");
        let parsed = parse_arc(Arc::clone(&base_src), 0)
            .unwrap_or_else(|err| panic!("base parse: {}", err.message));
        let mut file = Arc::unwrap_or_clone(parsed.file);
        let base_arena_len = file.arena.len();
        let known = [SmolStr::new_static("Point")];

        let err = parse_into_file(&mut file, parsed.next_id, "function broken( {", &known)
            .expect_err("broken generated snippet must return Diagnostic");
        assert_ne!(err.code, "");
        assert_eq!(file.arena.len(), base_arena_len, "arena must roll back");
        assert_eq!(file.declarations.len(), 1, "declarations must roll back");
        assert!(file.imports.is_empty(), "imports must roll back");

        let generated = "\nimport { Shape } from \"std/shape\"\nfunction make(): Point { return Point { x: 1 } }\n";
        let end_id = parse_into_file(&mut file, parsed.next_id, generated, &known)
            .unwrap_or_else(|diag| panic!("parse_into_file: {}", diag.message));
        assert!(end_id > parsed.next_id, "next_id must advance");
        assert!(
            file.arena.len() > base_arena_len,
            "generated AST must live in unified arena"
        );
        assert_eq!(file.imports.len(), 1);
        assert_eq!(file.declarations.len(), 2);
        assert!(matches!(file.declarations[1], Decl::Func(_)));
        assert!(
            Arc::ptr_eq(&file.facts.source, &base_src),
            "module facts.source must remain original buffer"
        );
        let ids = idcheck::collect_ids(&file);
        assert_eq!(idcheck::check_id_list(&ids, 0, end_id), Ok(ids.len()));
    }
}
