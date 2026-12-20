//! Code completion (`textDocument/completion`) for Narra

use lsp_types::{
    CompletionItem, CompletionItemKind, CompletionResponse, CompletionTextEdit, Documentation,
    Position, Range, TextEdit,
};
use nox_check::check::check::{self, Checker};
use nox_check::check::scopes;
use nox_check::std::builtins::Registry;
use nox_check::types::Type;
use nox_db::{Analysis, Cancellable};
use nox_project::modules::Package;
use nox_project::{exports, stdtext};
use nox_syntax::arena::{AstArena, ExprId, StmtId};
use nox_syntax::ast::{Block, Decl, Expr, File, FuncDecl, MatchArm, Pos, Stmt, TypeExpr};
use nox_syntax::lexer::{self, Symbol, TokenKind};
use nox_syntax::line_index::{LineIndex, PositionEncoding};
use rustc_hash::FxHashSet;
use smol_str::SmolStr;

use crate::signature_help::{self, CursorLexState};
use crate::{query_json, signature};

const PRIMITIVE_TYPES: [&str; 13] = [
    "int", "float", "f32", "i8", "i16", "i32", "u8", "u16", "u32", "u64", "bool", "char", "string",
];

const KEYWORDS: [&str; 31] = [
    "as",
    "async",
    "await",
    "break",
    "const",
    "continue",
    "derives",
    "else",
    "enum",
    "export",
    "false",
    "for",
    "from",
    "function",
    "if",
    "implement",
    "implements",
    "import",
    "is",
    "let",
    "match",
    "mutable",
    "of",
    "return",
    "struct",
    "test",
    "trait",
    "true",
    "uses",
    "while",
    "yield",
];

/// Computes completion items at `position` in `uri` using a checked or declared `checker`
///
/// # Errors
/// Returns [`nox_db::Cancelled`] if a newer edit superseded `analysis`
pub(crate) fn completion_items(
    analysis: &Analysis,
    checker: &Checker,
    uri: &str,
    position: Position,
    encoding: PositionEncoding,
) -> Cancellable<Option<CompletionResponse>> {
    let Some(text) = analysis.document_text(uri)? else {
        return Ok(None);
    };
    let parsed_doc = analysis.parse_document(uri)?;
    let package = analysis.load_document_package(uri)?.and_then(Result::ok);
    analysis.run_cancellable(|| {
        analysis.interrupt();
        let line_index = LineIndex::new(&text);
        let offset = line_index.lsp_to_offset(&text, position.line, position.character, encoding);
        let lex_state = signature_help::scan_cursor_lex_state(&text, offset);
        let doc_ctx = signature_help::resolve_document_ast(
            checker,
            package.as_deref(),
            parsed_doc.as_deref(),
            uri,
            &text,
            offset,
        );
        let registry = signature_help::checker_registry(checker);

        let items = match lex_state {
            CursorLexState::Comment | CursorLexState::OtherLiteral => Vec::new(),
            CursorLexState::DoubleString { quote_offset } => {
                if is_import_from_string(&text, quote_offset) {
                    let prefix = &text[quote_offset + 1..offset];
                    let replace_range =
                        offset_range(&line_index, &text, quote_offset + 1, offset, encoding);
                    complete_import_paths(
                        &registry,
                        package.as_deref(),
                        doc_ctx.current_module.map(|m| m.path.as_str()),
                        prefix,
                        replace_range,
                    )
                } else {
                    Vec::new()
                }
            }
            CursorLexState::Normal => {
                let ident_start = find_ident_start(&text, offset);
                let prefix = &text[ident_start..offset];
                let replace_range = offset_range(&line_index, &text, ident_start, offset, encoding);
                let cursor = line_index.offset_to_pos(&text, offset);
                let ast_file = doc_ctx.file(parsed_doc.as_deref());

                find_preceding_dot(&text, ident_start).map_or_else(
                    || {
                        complete_scope(
                            checker,
                            &registry,
                            doc_ctx.scope_index,
                            &text,
                            ast_file,
                            cursor,
                            prefix,
                            replace_range,
                        )
                    },
                    |dot_offset| {
                        let dot_pos = line_index.offset_to_pos(&text, dot_offset);
                        complete_dot(
                            checker,
                            &registry,
                            doc_ctx.scope_index,
                            &text,
                            dot_offset,
                            dot_pos,
                            ast_file,
                            prefix,
                            replace_range,
                        )
                    },
                )
            }
        };
        Some(CompletionResponse::Array(items))
    })
}

/// Completion backed by [`Analysis::program_for_document`], falling back to declarations or empty checker on syntax errors
///
/// # Errors
/// Returns [`nox_db::Cancelled`] if a newer edit superseded `analysis`
pub fn completion(
    analysis: &Analysis,
    uri: &str,
    position: Position,
    encoding: PositionEncoding,
) -> Cancellable<Option<CompletionResponse>> {
    if let Some(Ok(program)) = analysis.program_for_document(uri)? {
        return completion_items(analysis, &program.checker, uri, position, encoding);
    }
    if let Some(Ok(declared)) = analysis.declare_document_package(uri)? {
        return completion_items(analysis, &declared.checker, uri, position, encoding);
    }
    let fallback = check::new_checker(0);
    completion_items(analysis, &fallback, uri, position, encoding)
}

fn offset_range(
    line_index: &LineIndex,
    text: &str,
    start_offset: usize,
    end_offset: usize,
    encoding: PositionEncoding,
) -> Range {
    let (start_line, start_char) = line_index.offset_to_lsp(text, start_offset, encoding);
    let (end_line, end_char) = line_index.offset_to_lsp(text, end_offset, encoding);
    Range::new(
        Position::new(start_line, start_char),
        Position::new(end_line, end_char),
    )
}

fn find_ident_start(text: &str, offset: usize) -> usize {
    let bytes = text.as_bytes();
    let mut start = offset.min(bytes.len());
    while start > 0 && is_ident_byte(bytes[start - 1]) {
        start -= 1;
    }
    start
}

const fn is_ident_byte(byte: u8) -> bool {
    byte.is_ascii_alphanumeric() || byte == b'_'
}

fn find_preceding_dot(text: &str, ident_start: usize) -> Option<usize> {
    let bytes = text.as_bytes();
    let mut idx = ident_start.min(bytes.len());
    while idx > 0 && matches!(bytes[idx - 1], b' ' | b'\t') {
        idx -= 1;
    }
    if idx > 0 && bytes[idx - 1] == b'.' && (idx < 2 || bytes[idx - 2] != b'.') {
        Some(idx - 1)
    } else {
        None
    }
}

fn is_import_from_string(text: &str, quote_offset: usize) -> bool {
    let prefix = &text[..quote_offset.min(text.len())];
    let Ok(tokens) = lexer::lex(prefix) else {
        let line_start = prefix.rfind('\n').map_or(0, |pos| pos + 1);
        let trimmed = prefix[line_start..].trim_end();
        return trimmed.starts_with("import") && trimmed.ends_with("from");
    };
    let mut iter = tokens
        .iter()
        .rev()
        .filter(|tok| !matches!(tok.kind, TokenKind::TokNewline | TokenKind::TokEof));
    let Some(last) = iter.next() else {
        return false;
    };
    if last.symbol != Symbol::KeywordFrom {
        return false;
    }
    for tok in iter {
        match tok.symbol {
            Symbol::KeywordImport => return true,
            Symbol::KeywordFunction
            | Symbol::KeywordConst
            | Symbol::KeywordStruct
            | Symbol::KeywordEnum
            | Symbol::KeywordTrait
            | Symbol::KeywordImplement
            | Symbol::KeywordTest
            | Symbol::Semicolon => return false,
            _ => {}
        }
    }
    false
}

struct CompletionList {
    prefix: String,
    replace_range: Range,
    seen: FxHashSet<String>,
    items: Vec<CompletionItem>,
}

impl CompletionList {
    fn new(prefix: &str, replace_range: Range) -> Self {
        Self {
            prefix: prefix.to_owned(),
            replace_range,
            seen: FxHashSet::default(),
            items: Vec::new(),
        }
    }

    fn push(
        &mut self,
        label: impl Into<String>,
        kind: CompletionItemKind,
        detail: Option<String>,
        doc: Option<String>,
    ) {
        let label = label.into();
        if !label.starts_with(&self.prefix) || !self.seen.insert(label.clone()) {
            return;
        }
        let documentation = doc
            .filter(|text| !text.is_empty())
            .map(Documentation::String);
        self.items.push(CompletionItem {
            label: label.clone(),
            kind: Some(kind),
            detail,
            documentation,
            text_edit: Some(CompletionTextEdit::Edit(TextEdit {
                range: self.replace_range,
                new_text: label,
            })),
            ..CompletionItem::default()
        });
    }
}

fn complete_import_paths(
    registry: &Registry,
    package: Option<&Package>,
    current_path: Option<&str>,
    prefix: &str,
    replace_range: Range,
) -> Vec<CompletionItem> {
    let mut paths: Vec<String> = Vec::new();
    let mut seen: FxHashSet<String> = FxHashSet::default();

    for path in &registry.order {
        if exports::is_std_path_exposed(path) && seen.insert(path.to_string()) {
            paths.push(path.to_string());
        }
    }
    for (path, _) in stdtext::all_std_sources() {
        if exports::is_std_path_exposed(path) && seen.insert((*path).to_owned()) {
            paths.push((*path).to_owned());
        }
    }
    if let Some(pkg) = package {
        for module in &pkg.modules {
            if !module.path.starts_with("std/")
                && current_path != Some(module.path.as_str())
                && seen.insert(module.path.clone())
            {
                paths.push(module.path.clone());
            }
        }
    }
    paths.sort();

    let mut list = CompletionList::new(prefix, replace_range);
    for path in paths {
        list.push(path, CompletionItemKind::MODULE, None, None);
    }
    list.items
}

#[expect(
    clippy::too_many_arguments,
    reason = "dot completion uses registry, checker, active scope, source slice, dot pos, AST, and edit range"
)]
fn complete_dot(
    checker: &Checker,
    registry: &Registry,
    scope_index: Option<i32>,
    text: &str,
    dot_offset: usize,
    dot_pos: Pos,
    ast_file: Option<&File>,
    prefix: &str,
    replace_range: Range,
) -> Vec<CompletionItem> {
    let mut list = CompletionList::new(prefix, replace_range);
    let chain = extract_dot_chain(&text[..dot_offset]);
    let scope = scope_index.and_then(|idx| checker.scopes.get(idx));

    if chain.len() == 1 {
        let qualifier = chain[0];
        let module_path = scope
            .and_then(|mod_scope| mod_scope.modules.get(qualifier).map(SmolStr::to_string))
            .or_else(|| signature_help::collect_live_import_aliases(text).remove(qualifier));
        if let Some(path) = module_path {
            collect_module_exports(checker, registry, &path, &mut list);
        }
        collect_enum_variants(checker, scope_index, ast_file, qualifier, &mut list);
    }

    if let Some(receiver_type) =
        resolve_receiver_type(checker, scope_index, text, ast_file, dot_pos, &chain)
    {
        collect_type_fields(checker, ast_file, &receiver_type, &mut list);
    }

    list.items
}

fn extract_dot_chain(before_dot: &str) -> Vec<&str> {
    let bytes = before_dot.as_bytes();
    let mut end = bytes.len();
    let mut parts = Vec::new();
    loop {
        while end > 0 && matches!(bytes[end - 1], b' ' | b'\t') {
            end -= 1;
        }
        let start = find_ident_start(before_dot, end);
        if start == end {
            return Vec::new();
        }
        let part = &before_dot[start..end];
        if part.as_bytes()[0].is_ascii_digit() {
            return Vec::new();
        }
        parts.push(part);
        end = start;
        while end > 0 && matches!(bytes[end - 1], b' ' | b'\t') {
            end -= 1;
        }
        if end > 0 && bytes[end - 1] == b'.' && (end < 2 || bytes[end - 2] != b'.') {
            end -= 1;
        } else {
            break;
        }
    }
    parts.reverse();
    parts
}

fn collect_module_exports(
    checker: &Checker,
    registry: &Registry,
    path: &str,
    list: &mut CompletionList,
) {
    if let Some(std_module) = registry.modules.get(path) {
        let mut names: Vec<&str> = std_module.functions.keys().map(SmolStr::as_str).collect();
        names.sort_unstable();
        for name in names {
            if let Some(&idx) = std_module.functions.get(name)
                && let Some(builtin) = registry.functions.get(idx)
            {
                let sig = signature_help::format_builtin_signature(builtin);
                list.push(
                    name,
                    CompletionItemKind::FUNCTION,
                    Some(sig.label),
                    Some(sig.doc),
                );
            }
        }
        for std_type in &std_module.types {
            let detail = format!(
                "export opaque struct {}{}",
                std_type.name, std_type.type_parameters
            );
            list.push(
                std_type.name.as_str(),
                CompletionItemKind::STRUCT,
                Some(detail),
                Some(std_type.doc.clone()),
            );
        }
    }

    let mut found_in_scopes = false;
    for target_idx in [
        scopes::source_scope(checker, path),
        scopes::extension_scope(checker, path),
    ] {
        if target_idx < 0 {
            continue;
        }
        let Some(target_scope) = checker.scopes.get(target_idx) else {
            continue;
        };
        found_in_scopes = true;
        let lines = query_json::split_lines(&target_scope.facts.source);
        let mut export_names: Vec<&str> =
            target_scope.exports.keys().map(SmolStr::as_str).collect();
        export_names.sort_unstable();
        for name in export_names {
            if let Some(&decl_idx) = target_scope.exports.get(name)
                && let Some(decl) = target_scope.declarations.get(decl_idx)
            {
                let doc = query_json::find_doc_comment(&lines, decl.pos().line);
                let detail = format_export_detail(checker, target_scope, decl);
                list.push(name, completion_kind_for_decl(decl), detail, Some(doc));
            }
        }
    }

    if !found_in_scopes && path.starts_with("std/") {
        for (_, parsed, src) in signature_help::collect_std_source_decls(path) {
            let lines = query_json::split_lines(&src);
            for decl in parsed.file.declarations.iter() {
                if let Some((name, kind, detail)) = exported_decl_info(&parsed.file.arena, decl) {
                    let doc = query_json::find_doc_comment(&lines, decl.pos().line);
                    list.push(name, kind, Some(detail), Some(doc));
                }
            }
        }
    }
}

fn format_export_detail(
    checker: &Checker,
    target_scope: &check::ModScope,
    decl: &Decl,
) -> Option<String> {
    let const_type = match decl {
        Decl::Const(const_decl) => target_scope
            .consts
            .get(&const_decl.name)
            .and_then(|&idx| {
                let info = &checker.consts[idx];
                info.value_type.as_ref().or(info.declared_type.as_ref())
            })
            .map_or_default(|ty| check::type_string(checker, ty)),
        _ => String::new(),
    };
    let text = signature::write_declaration(&target_scope.arena, decl, &const_type);
    (!text.is_empty()).then_some(text)
}

fn exported_decl_info<'a>(
    arena: &AstArena,
    decl: &'a Decl,
) -> Option<(&'a str, CompletionItemKind, String)> {
    let detail = signature::write_declaration(arena, decl, "");
    if detail.is_empty() {
        return None;
    }
    let name = decl_name(decl)?;
    Some((name, completion_kind_for_decl(decl), detail))
}

fn decl_name(decl: &Decl) -> Option<&str> {
    match decl {
        Decl::Func(d) => Some(d.name.as_str()),
        Decl::Const(d) => Some(d.name.as_str()),
        Decl::Struct(d) => Some(d.name.as_str()),
        Decl::Enum(d) => Some(d.name.as_str()),
        Decl::Distinct(d) => Some(d.name.as_str()),
        Decl::Alias(d) => Some(d.name.as_str()),
        Decl::Trait(d) => Some(d.name.as_str()),
        Decl::Test(_) | Decl::Impl(_) => None,
    }
}

const fn completion_kind_for_decl(decl: &Decl) -> CompletionItemKind {
    match signature::describe_declaration_kind(decl).as_bytes() {
        b"function" => CompletionItemKind::FUNCTION,
        b"const" => CompletionItemKind::CONSTANT,
        b"struct" => CompletionItemKind::STRUCT,
        b"enum" => CompletionItemKind::ENUM,
        b"trait" => CompletionItemKind::INTERFACE,
        _ => CompletionItemKind::CLASS,
    }
}

fn collect_enum_variants(
    checker: &Checker,
    scope_index: Option<i32>,
    ast_file: Option<&File>,
    name: &str,
    list: &mut CompletionList,
) {
    if let Some(scope) = scope_index.and_then(|idx| checker.scopes.get(idx)) {
        if let Some(ty) = scope.types.get(name)
            && let Type::TEnum(enum_idx) = *signature_help::unwrap_distinct(checker, ty)
            && let Some(enum_info) = checker.enums.get(enum_idx)
        {
            for variant in &enum_info.variants {
                let sig =
                    signature_help::format_variant_signature(checker, &enum_info.name, variant);
                list.push(
                    variant.name.as_str(),
                    CompletionItemKind::ENUM_MEMBER,
                    Some(sig.label),
                    None,
                );
            }
            return;
        }
        if let Some(&generic_idx) = scope.generics.get(name)
            && let Some(generic_info) = checker.generics.get(generic_idx)
            && !generic_info.is_struct
        {
            for variant in &generic_info.variants {
                let sig =
                    signature_help::format_variant_signature(checker, &generic_info.name, variant);
                list.push(
                    variant.name.as_str(),
                    CompletionItemKind::ENUM_MEMBER,
                    Some(sig.label),
                    None,
                );
            }
            for variant in generic_info.variant_declarations.iter() {
                let sig =
                    signature_help::format_variant_decl_signature(&generic_info.name, variant);
                list.push(
                    variant.name.as_str(),
                    CompletionItemKind::ENUM_MEMBER,
                    Some(sig.label),
                    None,
                );
            }
            return;
        }
    }
    if let Some(file) = ast_file
        && let Some(Decl::Enum(enum_decl)) = file
            .declarations
            .iter()
            .find(|decl| matches!(decl, Decl::Enum(e) if e.name == name))
    {
        for variant in &enum_decl.variants {
            let sig = signature_help::format_variant_decl_signature(&enum_decl.name, variant);
            list.push(
                variant.name.as_str(),
                CompletionItemKind::ENUM_MEMBER,
                Some(sig.label),
                None,
            );
        }
    }
}

#[derive(Clone, Debug)]
enum ResolvedType {
    Checked(Type),
    AstStruct(String),
}

fn resolve_receiver_type(
    checker: &Checker,
    scope_index: Option<i32>,
    text: &str,
    ast_file: Option<&File>,
    dot_pos: Pos,
    chain: &[&str],
) -> Option<ResolvedType> {
    let scope = scope_index.and_then(|idx| checker.scopes.get(idx));
    if let Some(file) = ast_file
        && let Some(body) = find_enclosing_body(checker, scope, dot_pos)
        && let Some(target) = find_field_target_at(file, dot_pos)
        && let Some(ty) = find_node_type_in_body(body, target.id())
    {
        return Some(ResolvedType::Checked(ty.clone()));
    }
    let &root = chain.first()?;
    let mut current = resolve_root_type(checker, scope_index, text, ast_file, dot_pos, root)?;
    for &field_name in &chain[1..] {
        current = step_field_type(checker, ast_file, &current, field_name)?;
    }
    Some(current)
}

fn resolve_root_type(
    checker: &Checker,
    scope_index: Option<i32>,
    text: &str,
    ast_file: Option<&File>,
    cursor: Pos,
    root: &str,
) -> Option<ResolvedType> {
    let scope = scope_index.and_then(|idx| checker.scopes.get(idx));
    if let Some(body) = find_enclosing_body(checker, scope, cursor) {
        let found = body
            .locals
            .iter()
            .filter(|local| local.name == root && local.pos <= cursor)
            .max_by_key(|local| local.pos);
        if let Some(local) = found {
            return Some(ResolvedType::Checked(local.local_type.clone()));
        }
    }
    if let Some(mod_scope) = scope
        && let Some(&const_idx) = mod_scope.consts.get(root)
    {
        let info = &checker.consts[const_idx];
        if let Some(ty) = info.value_type.as_ref().or(info.declared_type.as_ref()) {
            return Some(ResolvedType::Checked(ty.clone()));
        }
    }
    if let Some(file) = ast_file
        && let Some(ty) = find_ast_binding_type(scope, file, cursor, root)
    {
        return Some(ty);
    }
    find_textual_binding_type(scope, text, cursor, root)
}

fn find_ast_binding_type(
    scope: Option<&check::ModScope>,
    file: &File,
    cursor: Pos,
    name: &str,
) -> Option<ResolvedType> {
    for decl in file.declarations.iter() {
        if let Decl::Func(func) = decl
            && let Some(body) = &func.body
            && func.pos <= cursor
            && cursor <= body.end
        {
            for param in &func.parameters {
                if param.name == name
                    && let Some(ty) = &param.ty
                {
                    return resolve_type_expr(scope, ty);
                }
            }
            if let Some(ty) = find_var_type_in_block(scope, &file.arena, body, cursor, name) {
                return Some(ty);
            }
        } else if let Decl::Const(const_decl) = decl
            && const_decl.name == name
            && let Some(ty) = &const_decl.ty
        {
            return resolve_type_expr(scope, ty);
        }
    }
    None
}

fn find_var_type_in_block(
    scope: Option<&check::ModScope>,
    arena: &AstArena,
    block: &Block,
    cursor: Pos,
    name: &str,
) -> Option<ResolvedType> {
    let mut found = None;
    for &stmt_id in &block.statements {
        let stmt = &arena[stmt_id];
        if stmt.pos() > cursor {
            break;
        }
        match stmt {
            Stmt::VarStmt(data) if data.name == name => {
                if let Some(type_expr) = &data.ty {
                    found = resolve_type_expr(scope, type_expr);
                } else if let Expr::StructLit { data: lit, .. } = &arena[data.value]
                    && !lit.type_name.is_empty()
                {
                    found = Some(resolve_named_struct(scope, &lit.type_name));
                }
            }
            Stmt::BlockStmt(inner) => {
                if inner.pos <= cursor
                    && cursor <= inner.end
                    && let Some(nested) = find_var_type_in_block(scope, arena, inner, cursor, name)
                {
                    found = Some(nested);
                }
            }
            Stmt::IfStmt(data) => {
                if data.then.pos <= cursor
                    && cursor <= data.then.end
                    && let Some(nested) =
                        find_var_type_in_block(scope, arena, &data.then, cursor, name)
                {
                    found = Some(nested);
                } else if let Some(other) = data.or_else
                    && let Stmt::BlockStmt(else_block) = &arena[other]
                    && else_block.pos <= cursor
                    && cursor <= else_block.end
                    && let Some(nested) =
                        find_var_type_in_block(scope, arena, else_block, cursor, name)
                {
                    found = Some(nested);
                }
            }
            _ => {}
        }
    }
    found
}

fn find_textual_binding_type(
    scope: Option<&check::ModScope>,
    text: &str,
    cursor: Pos,
    name: &str,
) -> Option<ResolvedType> {
    let line_limit = usize::try_from(cursor.line).unwrap_or(0);
    let mut best = None;
    for (line_idx, line) in text.lines().take(line_limit).enumerate() {
        let Ok(tokens) = lexer::lex(line) else {
            continue;
        };
        let line_no = i32::try_from(line_idx + 1).unwrap_or(i32::MAX);
        for window in tokens.windows(4) {
            let tok_pos = Pos {
                line: line_no,
                column: window[0].column,
            };
            if window[0].kind == TokenKind::TokIdent
                && window[0].text == name
                && window[1].symbol == Symbol::Colon
                && window[2].kind == TokenKind::TokIdent
                && tok_pos <= cursor
            {
                best = Some(resolve_named_struct(scope, &window[2].text));
            }
        }
        for window in tokens.windows(5) {
            if matches!(window[0].symbol, Symbol::KeywordLet | Symbol::KeywordConst)
                && window[1].kind == TokenKind::TokIdent
                && window[1].text == name
                && window[2].symbol == Symbol::Equals
                && window[3].kind == TokenKind::TokIdent
                && window[4].symbol == Symbol::LeftBrace
            {
                best = Some(resolve_named_struct(scope, &window[3].text));
            }
        }
    }
    best
}

fn resolve_type_expr(scope: Option<&check::ModScope>, ty: &TypeExpr) -> Option<ResolvedType> {
    (!ty.name.is_empty()).then(|| resolve_named_struct(scope, &ty.name))
}

fn resolve_named_struct(scope: Option<&check::ModScope>, name: &str) -> ResolvedType {
    if let Some(mod_scope) = scope
        && let Some(ty) = mod_scope.types.get(name)
    {
        return ResolvedType::Checked(ty.clone());
    }
    ResolvedType::AstStruct(name.to_owned())
}

fn step_field_type(
    checker: &Checker,
    ast_file: Option<&File>,
    receiver: &ResolvedType,
    field_name: &str,
) -> Option<ResolvedType> {
    match receiver {
        ResolvedType::Checked(ty) => {
            let Type::TStruct(struct_idx) = *signature_help::unwrap_distinct(checker, ty) else {
                return None;
            };
            checker.structs[struct_idx]
                .fields
                .iter()
                .find(|field| field.name == field_name)
                .map(|field| ResolvedType::Checked(field.ty.clone()))
        }
        ResolvedType::AstStruct(struct_name) => {
            let file = ast_file?;
            let Decl::Struct(struct_decl) = file
                .declarations
                .iter()
                .find(|decl| matches!(decl, Decl::Struct(s) if s.name == struct_name))?
            else {
                return None;
            };
            let field = struct_decl.fields.iter().find(|f| f.name == field_name)?;
            if field.ty.name.is_empty() {
                None
            } else {
                Some(ResolvedType::AstStruct(field.ty.name.to_string()))
            }
        }
    }
}

fn collect_type_fields(
    checker: &Checker,
    ast_file: Option<&File>,
    receiver: &ResolvedType,
    list: &mut CompletionList,
) {
    match receiver {
        ResolvedType::Checked(ty) => {
            if let Type::TStruct(struct_idx) = *signature_help::unwrap_distinct(checker, ty) {
                for field in &checker.structs[struct_idx].fields {
                    list.push(
                        field.name.as_str(),
                        CompletionItemKind::FIELD,
                        Some(check::type_string(checker, &field.ty)),
                        None,
                    );
                }
            }
        }
        ResolvedType::AstStruct(struct_name) => {
            if let Some(file) = ast_file
                && let Some(Decl::Struct(struct_decl)) = file
                    .declarations
                    .iter()
                    .find(|decl| matches!(decl, Decl::Struct(s) if s.name == struct_name))
            {
                for field in &struct_decl.fields {
                    list.push(
                        field.name.as_str(),
                        CompletionItemKind::FIELD,
                        Some(signature::write_type(&field.ty)),
                        None,
                    );
                }
            }
        }
    }
}

fn find_enclosing_body<'a>(
    checker: &'a Checker,
    scope: Option<&check::ModScope>,
    cursor: Pos,
) -> Option<&'a check::BodyInfo> {
    let module_path = scope.map(|s| s.path.as_str());
    let mut best: Option<(&check::BodyInfo, Pos)> = None;
    for body in &checker.bodies {
        if !body.type_arguments.is_empty() {
            continue;
        }
        if let Some(path) = module_path
            && body.module != path
        {
            continue;
        }
        let body_start = match &body.root {
            check::BodyRoot::RootFunc(func) => {
                if let Some(block) = &func.body
                    && (cursor < func.pos || cursor > block.end)
                {
                    continue;
                }
                func.pos
            }
            check::BodyRoot::RootBlock(_, block) => {
                if cursor < block.pos || cursor > block.end {
                    continue;
                }
                block.pos
            }
            check::BodyRoot::RootExpr(arena, expr) => arena[*expr].pos(),
        };
        if best.is_none_or(|(_, prev)| prev <= body_start) {
            best = Some((body, body_start));
        }
    }
    best.map(|(body, _)| body)
}

fn find_node_type_in_body(body: &check::BodyInfo, node_id: i32) -> Option<&Type> {
    let slot = check::find_body_slot(body, node_id);
    if slot < 0 {
        None
    } else {
        body.types.get(slot).and_then(Option::as_ref)
    }
}

fn find_field_target_at(file: &File, dot_pos: Pos) -> Option<&Expr> {
    let mut best: Option<(ExprId, Pos)> = None;
    let arena = &file.arena;
    for decl in file.declarations.iter() {
        match decl {
            Decl::Func(func) => {
                if let Some(body) = &func.body {
                    find_field_in_block(arena, body, dot_pos, &mut best);
                }
            }
            Decl::Const(const_decl) => {
                find_field_in_expr(arena, const_decl.value, dot_pos, &mut best);
            }
            Decl::Test(test_decl) => {
                find_field_in_block(arena, &test_decl.body, dot_pos, &mut best);
            }
            Decl::Impl(impl_decl) => {
                for func in &impl_decl.functions {
                    if let Some(body) = &func.body {
                        find_field_in_block(arena, body, dot_pos, &mut best);
                    }
                }
            }
            _ => {}
        }
    }
    best.map(|(expr_id, _)| &arena[expr_id])
}

fn find_field_in_block(
    arena: &AstArena,
    block: &Block,
    dot_pos: Pos,
    best: &mut Option<(ExprId, Pos)>,
) {
    for &stmt_id in &block.statements {
        find_field_in_stmt(arena, stmt_id, dot_pos, best);
    }
}

fn find_field_in_stmt(
    arena: &AstArena,
    stmt_id: StmtId,
    dot_pos: Pos,
    best: &mut Option<(ExprId, Pos)>,
) {
    match &arena[stmt_id] {
        Stmt::VarStmt(data) => find_field_in_expr(arena, data.value, dot_pos, best),
        Stmt::YieldStmt(data) => find_field_in_expr(arena, data.value, dot_pos, best),
        Stmt::AssignStmt { target, value, .. } | Stmt::CompoundAssignStmt { target, value, .. } => {
            find_field_in_expr(arena, *target, dot_pos, best);
            find_field_in_expr(arena, *value, dot_pos, best);
        }
        Stmt::ExprStmt { expression, .. } => find_field_in_expr(arena, *expression, dot_pos, best),
        Stmt::ReturnStmt {
            value: Some(value), ..
        } => find_field_in_expr(arena, *value, dot_pos, best),
        Stmt::BlockStmt(inner) => find_field_in_block(arena, inner, dot_pos, best),
        Stmt::IfStmt(data) => {
            find_field_in_expr(arena, data.condition, dot_pos, best);
            find_field_in_block(arena, &data.then, dot_pos, best);
            if let Some(other) = data.or_else {
                find_field_in_stmt(arena, other, dot_pos, best);
            }
        }
        Stmt::WhileStmt(data) => {
            find_field_in_expr(arena, data.condition, dot_pos, best);
            find_field_in_block(arena, &data.body, dot_pos, best);
        }
        Stmt::CForStmt(data) => {
            if let Some(init_stmt) = data.init {
                find_field_in_stmt(arena, init_stmt, dot_pos, best);
            }
            if let Some(cond) = data.condition {
                find_field_in_expr(arena, cond, dot_pos, best);
            }
            if let Some(step_stmt) = data.step {
                find_field_in_stmt(arena, step_stmt, dot_pos, best);
            }
            find_field_in_block(arena, &data.body, dot_pos, best);
        }
        Stmt::ForStmt(data) => {
            find_field_in_expr(arena, data.iterable, dot_pos, best);
            find_field_in_block(arena, &data.body, dot_pos, best);
        }
        _ => {}
    }
}

fn find_field_in_expr(
    arena: &AstArena,
    expr_id: ExprId,
    dot_pos: Pos,
    best: &mut Option<(ExprId, Pos)>,
) {
    match &arena[expr_id] {
        Expr::FieldExpr { pos, target, .. } => {
            if *pos <= dot_pos && best.is_none_or(|(_, prev)| prev <= *pos) {
                *best = Some((*target, *pos));
            }
            find_field_in_expr(arena, *target, dot_pos, best);
        }
        Expr::CallExpr { data, .. } => {
            find_field_in_expr(arena, data.callee, dot_pos, best);
            for arg in &data.arguments {
                find_field_in_expr(arena, arg.value, dot_pos, best);
            }
        }
        Expr::BinaryExpr { left, right, .. } => {
            find_field_in_expr(arena, *left, dot_pos, best);
            find_field_in_expr(arena, *right, dot_pos, best);
        }
        Expr::MatchExpr { data, .. } => {
            find_field_in_expr(arena, data.subject, dot_pos, best);
            find_field_in_arms(arena, &data.arms, dot_pos, best);
        }
        Expr::IndexExpr { target, index, .. } => {
            find_field_in_expr(arena, *target, dot_pos, best);
            find_field_in_expr(arena, *index, dot_pos, best);
        }
        Expr::UnaryExpr { operand, .. }
        | Expr::AwaitExpr { operand, .. }
        | Expr::AsyncExpr { body: operand, .. } => {
            find_field_in_expr(arena, *operand, dot_pos, best);
        }
        Expr::TemplateLit { parts, .. }
        | Expr::ArrayLit {
            elements: parts, ..
        } => {
            for &part in parts {
                find_field_in_expr(arena, part, dot_pos, best);
            }
        }
        Expr::MapLit { data, .. } => {
            for &item in data.keys.iter().chain(data.values.iter()) {
                find_field_in_expr(arena, item, dot_pos, best);
            }
        }
        Expr::StructLit { data, .. } => {
            for field in &data.fields {
                find_field_in_expr(arena, field.value, dot_pos, best);
            }
            if let Some(base) = data.spread {
                find_field_in_expr(arena, base, dot_pos, best);
            }
        }
        Expr::BlockExpr { block, .. } => find_field_in_block(arena, block, dot_pos, best),
        Expr::ArrowExpr { data, .. } => {
            if let Some(expr_body) = data.body {
                find_field_in_expr(arena, expr_body, dot_pos, best);
            }
            if let Some(block_body) = &data.block {
                find_field_in_block(arena, block_body, dot_pos, best);
            }
        }
        _ => {}
    }
}

fn find_field_in_arms(
    arena: &AstArena,
    arms: &[MatchArm],
    dot_pos: Pos,
    best: &mut Option<(ExprId, Pos)>,
) {
    for arm in arms {
        if let Some(body) = arm.body {
            find_field_in_expr(arena, body, dot_pos, best);
        }
        if let Some(block) = &arm.block {
            find_field_in_block(arena, block, dot_pos, best);
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "scope completion collects locals, module declarations, prelude builtins, and keywords"
)]
fn complete_scope(
    checker: &Checker,
    registry: &Registry,
    scope_index: Option<i32>,
    text: &str,
    ast_file: Option<&File>,
    cursor: Pos,
    prefix: &str,
    replace_range: Range,
) -> Vec<CompletionItem> {
    let mut list = CompletionList::new(prefix, replace_range);
    let scope = scope_index.and_then(|idx| checker.scopes.get(idx));

    if let Some(body) = find_enclosing_body(checker, scope, cursor) {
        let mut locals: Vec<_> = body
            .locals
            .iter()
            .filter(|local| !local.name.starts_with("__for_") && local.pos <= cursor)
            .collect();
        locals.sort_by_key(|local| std::cmp::Reverse(local.pos));
        for local in locals {
            list.push(
                local.name.as_str(),
                CompletionItemKind::VARIABLE,
                Some(check::type_string(checker, &local.local_type)),
                None,
            );
        }
    }

    if let Some(file) = ast_file {
        collect_ast_locals(file, cursor, &mut list);
    }

    if let Some(mod_scope) = scope {
        for (name, &func_index) in &mod_scope.functions {
            if let Some(info) = checker.functions.get(func_index) {
                let doc = signature_help::resolve_function_doc(
                    checker,
                    info.scope,
                    info.declaration.pos.line,
                );
                list.push(
                    name.as_str(),
                    CompletionItemKind::FUNCTION,
                    Some(signature::write_function(
                        &checker.scopes[info.scope].arena,
                        &info.declaration,
                    )),
                    Some(doc),
                );
            }
        }
        for (name, &const_idx) in &mod_scope.consts {
            if let Some(info) = checker.consts.get(const_idx) {
                let detail = info
                    .value_type
                    .as_ref()
                    .or(info.declared_type.as_ref())
                    .map(|ty| format!("const {name}: {}", check::type_string(checker, ty)));
                let doc = signature_help::resolve_function_doc(
                    checker,
                    info.scope,
                    info.declaration.pos.line,
                );
                list.push(
                    name.as_str(),
                    CompletionItemKind::CONSTANT,
                    detail,
                    Some(doc),
                );
            }
        }
        for (name, ty) in &mod_scope.types {
            let (kind, detail) = match *ty {
                Type::TStruct(_) => (CompletionItemKind::STRUCT, check::type_string(checker, ty)),
                Type::TEnum(_) => (CompletionItemKind::ENUM, check::type_string(checker, ty)),
                _ => (CompletionItemKind::CLASS, check::type_string(checker, ty)),
            };
            list.push(name.as_str(), kind, Some(detail), None);
        }
        for (name, &generic_idx) in &mod_scope.generics {
            if let Some(info) = checker.generics.get(generic_idx) {
                let kind = if info.is_struct {
                    CompletionItemKind::STRUCT
                } else {
                    CompletionItemKind::ENUM
                };
                list.push(name.as_str(), kind, None, None);
            }
        }
        for (name, &alias_idx) in &mod_scope.aliases {
            if let Some(info) = checker.aliases.get(alias_idx) {
                list.push(
                    name.as_str(),
                    CompletionItemKind::CLASS,
                    Some(format!(
                        "type {name} = {}",
                        signature::write_type(&info.body)
                    )),
                    None,
                );
            }
        }
        for (name, &trait_idx) in &mod_scope.traits {
            if let Some(info) = checker.traits.get(trait_idx) {
                let arena = checker
                    .scope_index
                    .get(info.module.as_str())
                    .and_then(|&idx| checker.scopes.get(idx))
                    .map_or(&mod_scope.arena, |s| &s.arena);
                list.push(
                    name.as_str(),
                    CompletionItemKind::INTERFACE,
                    Some(signature::write_trait(arena, &info.declaration)),
                    None,
                );
            }
        }
        for (alias, path) in &mod_scope.modules {
            list.push(
                alias.as_str(),
                CompletionItemKind::MODULE,
                Some(path.to_string()),
                None,
            );
        }
        for (local, &builtin_idx) in &mod_scope.imported {
            if let Some(builtin) = registry.functions.get(builtin_idx) {
                let sig = signature_help::format_builtin_signature(builtin);
                list.push(
                    local.as_str(),
                    CompletionItemKind::FUNCTION,
                    Some(sig.label),
                    Some(sig.doc),
                );
            }
        }
    }

    if let Some(file) = ast_file {
        let lines = query_json::split_lines(text);
        for decl in file.declarations.iter() {
            if let Some(name) = decl_name(decl) {
                let doc = query_json::find_doc_comment(&lines, decl.pos().line);
                let detail = match decl {
                    Decl::Func(d) => signature::write_function(&file.arena, d),
                    Decl::Const(d) => d.ty.as_ref().map_or_else(
                        || format!("const {}", d.name),
                        |ty| format!("const {}: {}", d.name, signature::write_type(ty)),
                    ),
                    Decl::Struct(d) => signature::write_struct(d),
                    Decl::Enum(d) => signature::write_enum(d),
                    Decl::Distinct(d) => signature::write_distinct(&file.arena, d),
                    Decl::Alias(d) => signature::write_alias(d),
                    Decl::Trait(d) => signature::write_trait(&file.arena, d),
                    Decl::Test(_) | Decl::Impl(_) => String::new(),
                };
                list.push(
                    name,
                    completion_kind_for_decl(decl),
                    (!detail.is_empty()).then_some(detail),
                    Some(doc),
                );
            }
        }
        for import_decl in &file.imports {
            if !import_decl.alias.is_empty() {
                list.push(
                    import_decl.alias.as_str(),
                    CompletionItemKind::MODULE,
                    Some(import_decl.path.to_string()),
                    None,
                );
            }
            for name in &import_decl.names {
                list.push(
                    name.local.as_str(),
                    CompletionItemKind::FUNCTION,
                    None,
                    None,
                );
            }
        }
    }

    for (name, &builtin_idx) in &registry.prelude {
        if let Some(builtin) = registry.functions.get(builtin_idx) {
            let sig = signature_help::format_builtin_signature(builtin);
            list.push(
                name.as_str(),
                CompletionItemKind::FUNCTION,
                Some(sig.label),
                Some(sig.doc),
            );
        }
    }

    for ty in PRIMITIVE_TYPES {
        list.push(ty, CompletionItemKind::KEYWORD, None, None);
    }
    for kw in KEYWORDS {
        list.push(kw, CompletionItemKind::KEYWORD, None, None);
    }

    list.items
}

fn collect_ast_locals(file: &File, cursor: Pos, list: &mut CompletionList) {
    for decl in file.declarations.iter() {
        if let Decl::Func(func) = decl
            && let Some(body) = &func.body
            && func.pos <= cursor
            && cursor <= body.end
        {
            collect_func_ast_locals(&file.arena, func, body, cursor, list);
        }
    }
}

fn collect_func_ast_locals(
    arena: &AstArena,
    func: &FuncDecl,
    body: &Block,
    cursor: Pos,
    list: &mut CompletionList,
) {
    for param in &func.parameters {
        let detail = param.ty.as_ref().map(signature::write_type);
        list.push(
            param.name.as_str(),
            CompletionItemKind::VARIABLE,
            detail,
            None,
        );
    }
    collect_block_ast_locals(arena, body, cursor, list);
}

fn collect_block_ast_locals(
    arena: &AstArena,
    block: &Block,
    cursor: Pos,
    list: &mut CompletionList,
) {
    for &stmt_id in &block.statements {
        let stmt = &arena[stmt_id];
        if stmt.pos() > cursor {
            break;
        }
        match stmt {
            Stmt::VarStmt(data) if !data.name.is_empty() && data.name != "_" => {
                list.push(
                    data.name.as_str(),
                    CompletionItemKind::VARIABLE,
                    data.ty.as_ref().map(signature::write_type),
                    None,
                );
            }
            Stmt::ForStmt(data) => {
                if !data.name.starts_with("__for_") && !data.name.is_empty() {
                    list.push(data.name.as_str(), CompletionItemKind::VARIABLE, None, None);
                }
                if data.body.pos <= cursor && cursor <= data.body.end {
                    collect_block_ast_locals(arena, &data.body, cursor, list);
                }
            }
            Stmt::BlockStmt(inner) => {
                if inner.pos <= cursor && cursor <= inner.end {
                    collect_block_ast_locals(arena, inner, cursor, list);
                }
            }
            Stmt::IfStmt(data) => {
                if data.then.pos <= cursor && cursor <= data.then.end {
                    collect_block_ast_locals(arena, &data.then, cursor, list);
                } else if let Some(other) = data.or_else
                    && let Stmt::BlockStmt(else_block) = &arena[other]
                    && else_block.pos <= cursor
                    && cursor <= else_block.end
                {
                    collect_block_ast_locals(arena, else_block, cursor, list);
                }
            }
            _ => {}
        }
    }
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;

    use lsp_types::{CompletionItem, CompletionItemKind, CompletionResponse, Position};
    use nox_check::check::check::{self, BindingKind, BodyInfo, BodyRef, BodyRoot, LocalInfo};
    use nox_check::collections::{Map, Table};
    use nox_check::types::{Field, StructInfo, Type};
    use nox_db::{AnalysisHost, Cancelled, uri};
    use nox_syntax::ast::Pos;
    use nox_syntax::line_index::PositionEncoding;
    use nox_syntax::parser;
    use smol_str::SmolStr;

    use super::{completion, completion_items};

    fn item_labels(resp: CompletionResponse) -> Vec<CompletionItem> {
        match resp {
            CompletionResponse::Array(items) => items,
            CompletionResponse::List(list) => list.items,
        }
    }

    #[test]
    fn import_path_completion_lists_exposed_std_and_package_modules() {
        let narra_src = uri::clean_windows_path(&std::env::var("NARRA_SRC").expect("NARRA_SRC"));
        let pkg_dir = format!("{narra_src}/testdata/lsp/nav_definition");
        let main_path = format!("{pkg_dir}/src/main.nra");
        let main_uri = uri::path_to_uri(&main_path);

        let mut host = AnalysisHost::new();
        let src = "import * as Text from \"\"\nfunction main() {}\n";
        host.open_document(&main_uri, 1, src);
        let snap = host.snapshot();

        let resp = completion(
            &snap,
            &main_uri,
            Position::new(0, 23),
            PositionEncoding::Utf16,
        )
        .expect("ok")
        .expect("completion");
        let labels: Vec<String> = item_labels(resp).into_iter().map(|i| i.label).collect();
        assert!(labels.iter().any(|l| l == "std/string"));
        assert!(labels.iter().any(|l| l.ends_with("/text")));
        assert!(!labels.iter().any(|l| l.starts_with("std/internal/")));
        assert!(!labels.iter().any(|l| l.starts_with("std/ext/")));

        // Filtered prefix inside quotes
        let filtered_src = "import * as Str from \"std/str\n";
        host.change_document(&main_uri, 2, filtered_src);
        let snap2 = host.snapshot();
        let filtered = completion(
            &snap2,
            &main_uri,
            Position::new(0, 29),
            PositionEncoding::Utf16,
        )
        .expect("ok")
        .expect("filtered");
        let filtered_labels: Vec<String> =
            item_labels(filtered).into_iter().map(|i| i.label).collect();
        assert!(filtered_labels.iter().any(|l| l == "std/string"));
        assert!(!filtered_labels.iter().any(|l| l == "std/int"));
    }

    #[test]
    fn dot_completion_covers_module_aliases_enum_variants_and_struct_fields() {
        let mut host = AnalysisHost::new();
        let uri = "file:///tmp/comp_dot.nra";
        // Test live single-line incomplete dot contexts individually plus string suppression
        let base = "\
import * as Str from \"std/string\"
enum Color {
  Red,
  Rgb(r: int, g: int, b: int),
}
struct Point {
  x: int,
  y: int,
}
";
        let str_src = format!("{base}function test_fn(pt: Point) {{\n  let _s = Str.\n}}\n");
        host.open_document(uri, 1, str_src);
        let str_items = item_labels(
            completion(
                &host.snapshot(),
                uri,
                Position::new(10, 15),
                PositionEncoding::Utf16,
            )
            .expect("ok")
            .expect("str items"),
        );
        assert!(
            str_items.iter().any(
                |item| item.label == "slice" && item.kind == Some(CompletionItemKind::FUNCTION)
            )
        );

        let color_src = format!("{base}function test_fn(pt: Point) {{\n  let _c = Color.\n}}\n");
        host.change_document(uri, 2, color_src);
        let color_items = item_labels(
            completion(
                &host.snapshot(),
                uri,
                Position::new(10, 17),
                PositionEncoding::Utf16,
            )
            .expect("ok")
            .expect("color items"),
        );
        assert!(color_items.iter().any(|item| {
            item.label == "Red" && item.kind == Some(CompletionItemKind::ENUM_MEMBER)
        }));
        assert!(color_items.iter().any(|item| {
            item.label == "Rgb" && item.kind == Some(CompletionItemKind::ENUM_MEMBER)
        }));

        let pt_src = format!("{base}function test_fn(pt: Point) {{\n  let _p = pt.\n}}\n");
        host.change_document(uri, 3, pt_src);
        let field_items = item_labels(
            completion(
                &host.snapshot(),
                uri,
                Position::new(10, 14),
                PositionEncoding::Utf16,
            )
            .expect("ok")
            .expect("field items"),
        );
        assert!(
            field_items
                .iter()
                .any(|item| item.label == "x" && item.kind == Some(CompletionItemKind::FIELD))
        );
        assert!(
            field_items
                .iter()
                .any(|item| item.label == "y" && item.kind == Some(CompletionItemKind::FIELD))
        );

        // Non-import string literal returns no completions
        let str_lit_src = format!("{base}function test_fn() {{\n  let _t = \"hel\"\n}}\n");
        host.change_document(uri, 4, str_lit_src);
        let empty_items = item_labels(
            completion(
                &host.snapshot(),
                uri,
                Position::new(10, 15),
                PositionEncoding::Utf16,
            )
            .expect("ok")
            .expect("empty"),
        );
        assert_eq!(empty_items, []);
    }

    #[test]
    fn checker_body_locals_chained_struct_fields_prelude_and_cancellation() {
        let mut host = AnalysisHost::new();
        let uri = uri::path_to_uri("/tmp/comp_checker_body.nra");
        let valid_src = "\
struct Point { x: int, y: int }
struct Rect { origin: Point }
function demo(anchor: Point, rect: Rect): int {
  let local_val = anchor
  return rect.origin.x
}
";
        host.open_document(&uri, 1, valid_src);
        let parsed = parser::parse(valid_src, 0).expect("parse");
        let mut checker = check::new_checker(parsed.next_id);
        let point_idx = checker.structs.push(StructInfo {
            name: SmolStr::new("Point"),
            module: SmolStr::new("main"),
            scope: 0,
            pos: Pos { line: 1, column: 1 },
            opaque: false,
            tuple: false,
            arguments: Vec::new(),
            generic: -1,
            fields: vec![
                Field {
                    name: SmolStr::new("x"),
                    ty: Type::TInt,
                    default: None,
                    pos: Pos {
                        line: 1,
                        column: 16,
                    },
                },
                Field {
                    name: SmolStr::new("y"),
                    ty: Type::TInt,
                    default: None,
                    pos: Pos {
                        line: 1,
                        column: 24,
                    },
                },
            ],
        });
        let point_type = Type::TStruct(point_idx);
        let rect_idx = checker.structs.push(StructInfo {
            name: SmolStr::new("Rect"),
            module: SmolStr::new("main"),
            scope: 0,
            pos: Pos { line: 2, column: 1 },
            opaque: false,
            tuple: false,
            arguments: Vec::new(),
            generic: -1,
            fields: vec![Field {
                name: SmolStr::new("origin"),
                ty: point_type.clone(),
                default: None,
                pos: Pos {
                    line: 2,
                    column: 15,
                },
            }],
        });
        let mut locals = Table::new();
        locals.push(LocalInfo {
            name: SmolStr::new("local_val"),
            local_type: point_type.clone(),
            is_mutable: false,
            param: false,
            pos: Pos { line: 4, column: 7 },
            no_escape: false,
            used: false,
            name_pos: Pos { line: 4, column: 7 },
            shorthand: false,
            writes: Vec::new(),
            let_line: 4,
            let_column: 3,
            assigned: false,
            binding: BindingKind::Plain,
            loop_source: String::new(),
            loop_contents: false,
            number: 0,
            depth: 1,
        });
        locals.push(LocalInfo {
            name: SmolStr::new("rect"),
            local_type: Type::TStruct(rect_idx),
            is_mutable: false,
            param: true,
            pos: Pos {
                line: 3,
                column: 30,
            },
            no_escape: false,
            used: false,
            name_pos: Pos {
                line: 3,
                column: 30,
            },
            shorthand: false,
            writes: Vec::new(),
            let_line: 3,
            let_column: 30,
            assigned: false,
            binding: BindingKind::Plain,
            loop_source: String::new(),
            loop_contents: false,
            number: 1,
            depth: 0,
        });
        let mut types = Table::filled(None, parsed.next_id);
        let nox_syntax::ast::Decl::Func(func) = &parsed.file.declarations[2] else {
            panic!("expected func");
        };
        let body = func.body.as_ref().expect("func body");
        if let nox_syntax::ast::Stmt::ReturnStmt {
            value: Some(expr_id),
            ..
        } = &parsed.file.arena[body.statements[1]]
            && let nox_syntax::ast::Expr::FieldExpr { target, .. } = &parsed.file.arena[*expr_id]
        {
            types[parsed.file.arena[*target].id()] = Some(point_type);
        }
        let func_body = body.clone();
        checker.bodies.push(BodyInfo {
            module: SmolStr::new("main"),
            kind: SmolStr::new("func"),
            name: "demo".to_owned(),
            type_arguments: Vec::new(),
            arena: Arc::clone(&parsed.file.arena),
            root: BodyRoot::RootBlock(Arc::clone(&parsed.file.arena), Arc::new(func_body)),
            first: 0,
            types,
            refs: Table::filled(BodyRef::Unresolved, parsed.next_id),
            declared: Table::filled(-1, parsed.next_id),
            locals,
            error_count: 0,
            closures: Table::new(),
            closure_index: Map::default(),
            arrows: Vec::new(),
            arrow_depth: 0,
            allowed_id: -1,
            instance_refs: Map::default(),
            trait_self: Map::default(),
            tuple_indexes: Map::default(),
        });

        // BodyInfo.types on `rect.origin` resolves `x`/`y` on `rect.origin.`
        let field_items = item_labels(
            completion_items(
                &host.snapshot(),
                &checker,
                &uri,
                Position::new(4, 21),
                PositionEncoding::Utf16,
            )
            .expect("ok")
            .expect("chained fields"),
        );
        assert!(field_items.iter().any(|item| item.label == "x"));
        assert!(field_items.iter().any(|item| item.label == "y"));

        // Dot completion on `local_val.` resolves inferred `local_type` from `Checker.bodies` even on incomplete live line
        let live_dot = "\
struct Point { x: int, y: int }
struct Rect { origin: Point }
function demo(anchor: Point, rect: Rect): int {
  let local_val = anchor
  local_val.
}
";
        host.change_document(&uri, 2, live_dot);
        let dot_items = item_labels(
            completion_items(
                &host.snapshot(),
                &checker,
                &uri,
                Position::new(4, 12),
                PositionEncoding::Utf16,
            )
            .expect("ok")
            .expect("fields"),
        );
        assert!(dot_items.iter().any(|item| item.label == "x"));
        assert!(dot_items.iter().any(|item| item.label == "y"));

        // Scope completion at line 4 includes `local_val`, `anchor`, prelude `print`, and keywords
        let scope_src = "\
struct Point { x: int, y: int }
struct Rect { origin: Point }
function demo(anchor: Point, rect: Rect): int {
  let local_val = anchor
  loc
}
";
        host.change_document(&uri, 3, scope_src);
        let snap2 = host.snapshot();
        let scope_items = item_labels(
            completion_items(
                &snap2,
                &checker,
                &uri,
                Position::new(4, 5),
                PositionEncoding::Utf16,
            )
            .expect("ok")
            .expect("scope"),
        );
        assert!(scope_items.iter().any(|item| item.label == "local_val"));

        // Unfiltered scope completion includes locals, prelude, and keywords
        let all_items = item_labels(
            completion_items(
                &snap2,
                &checker,
                &uri,
                Position::new(4, 2),
                PositionEncoding::Utf16,
            )
            .expect("ok")
            .expect("all"),
        );
        assert!(all_items.iter().any(|item| item.label == "anchor"));
        assert!(all_items.iter().any(|item| item.label == "print"));
        assert!(all_items.iter().any(|item| {
            item.label == "return" && item.kind == Some(CompletionItemKind::KEYWORD)
        }));

        // Cancellation
        host.change_document(&uri, 4, "function demo() {}\n");
        let cancelled = completion_items(
            &snap2,
            &checker,
            &uri,
            Position::new(4, 2),
            PositionEncoding::Utf16,
        );
        assert_eq!(cancelled, Err(Cancelled));
    }
}
