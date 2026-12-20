//! Call signature help (`textDocument/signatureHelp`) and shared resolution helpers for `nox-ide`

use std::sync::Arc;

use lsp_types::{
    Documentation, ParameterInformation, ParameterLabel, Position, SignatureHelp,
    SignatureInformation,
};
use nox_check::check::check::{self, BodyRef, Checker};
use nox_check::check::scopes;
use nox_check::std::builtins::{Registry, StdFunc};
use nox_check::std::stdlib;
use nox_check::types::{GenericInfo, Type, Variant};
use nox_db::{Analysis, Cancellable, SyntaxParse, uri};
use nox_project::modules::{self, Package, SourceModule};
use nox_project::stdtext;
use nox_syntax::arena::{AstArena, ExprId, StmtId};
use nox_syntax::ast::{
    Arg, Block, Decl, Expr, File, FuncDecl, MatchArm, NodeId, Pos, Stmt, VariantDecl,
};
use nox_syntax::lexer::{self, Symbol, Token, TokenKind};
use nox_syntax::line_index::{LineIndex, PositionEncoding};
use nox_syntax::parser::{self, Parsed};
use rustc_hash::FxHashMap;
use smol_str::SmolStr;

use crate::{query_json, signature, symbols};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum CursorLexState {
    Normal,
    Comment,
    DoubleString { quote_offset: usize },
    OtherLiteral,
}

#[derive(Clone, Debug)]
pub(crate) struct CallableParam {
    pub name: SmolStr,
    pub label: String,
}

#[derive(Clone, Debug)]
pub(crate) struct ResolvedSignature {
    pub label: String,
    pub doc: String,
    pub params: Vec<CallableParam>,
}

/// Call signature help at `position` in `uri` using a checked or declared `checker`
///
/// # Errors
/// Returns [`nox_db::Cancelled`] if a newer edit superseded `analysis`
pub(crate) fn signature_help_with_checker(
    analysis: &Analysis,
    checker: &Checker,
    uri: &str,
    position: Position,
    encoding: PositionEncoding,
) -> Cancellable<Option<SignatureHelp>> {
    let Some(text) = analysis.document_text(uri)? else {
        return Ok(None);
    };
    let parsed_doc = analysis.parse_document(uri)?;
    let package = analysis.load_document_package(uri)?.and_then(Result::ok);
    analysis.run_cancellable(|| {
        analysis.interrupt();
        let line_index = LineIndex::new(&text);
        let offset = line_index.lsp_to_offset(&text, position.line, position.character, encoding);
        let lex_state = scan_cursor_lex_state(&text, offset);
        if lex_state == CursorLexState::Comment {
            return None;
        }
        let cursor = line_index.offset_to_pos(&text, offset);
        let doc_ctx = resolve_document_ast(
            checker,
            package.as_deref(),
            parsed_doc.as_deref(),
            uri,
            &text,
            offset,
        );

        if let Some(module) = doc_ctx.matching_module
            && let Some(help) = signature_from_ast(
                checker,
                doc_ctx.scope_index,
                &text,
                &module.parsed.ast,
                &module.parsed.tokens,
                cursor,
            )
        {
            return Some(help);
        }
        if let Some(syn) = parsed_doc.as_deref()
            && let Ok(parsed) = &syn.parsed
            && let Some(help) = signature_from_ast(
                checker,
                doc_ctx.scope_index,
                &text,
                &parsed.file,
                &parsed.tokens,
                cursor,
            )
        {
            return Some(help);
        }
        let fallback_file = doc_ctx.file(parsed_doc.as_deref());
        let scan_offset = match lex_state {
            CursorLexState::DoubleString { quote_offset } => quote_offset,
            _ => offset,
        };
        signature_from_tokens(
            checker,
            doc_ctx.scope_index,
            &text,
            scan_offset,
            fallback_file,
        )
    })
}

/// Signature help backed by [`Analysis::program_for_document`], falling back to declarations or empty checker on syntax errors
///
/// # Errors
/// Returns [`nox_db::Cancelled`] if a newer edit superseded `analysis`
pub fn signature_help(
    analysis: &Analysis,
    uri: &str,
    position: Position,
    encoding: PositionEncoding,
) -> Cancellable<Option<SignatureHelp>> {
    if let Some(Ok(program)) = analysis.program_for_document(uri)? {
        return signature_help_with_checker(analysis, &program.checker, uri, position, encoding);
    }
    if let Some(Ok(declared)) = analysis.declare_document_package(uri)? {
        return signature_help_with_checker(analysis, &declared.checker, uri, position, encoding);
    }
    let fallback = check::new_checker(0);
    signature_help_with_checker(analysis, &fallback, uri, position, encoding)
}

pub(crate) fn scan_cursor_lex_state(text: &str, offset: usize) -> CursorLexState {
    let bytes = text.as_bytes();
    let limit = offset.min(bytes.len());
    let mut index = 0_usize;
    let mut state = CursorLexState::Normal;
    let mut template_braces: Vec<usize> = Vec::new();
    let mut in_template = false;

    while index < limit {
        if in_template && template_braces.last().copied() == Some(0) {
            match bytes[index] {
                b'\\' => {
                    index = (index + 2).min(limit + 1);
                    if index > limit {
                        return CursorLexState::OtherLiteral;
                    }
                    continue;
                }
                b'`' => {
                    template_braces.pop();
                    in_template = !template_braces.is_empty();
                    index += 1;
                    state = CursorLexState::Normal;
                    continue;
                }
                b'$' if index + 1 < limit && bytes[index + 1] == b'{' => {
                    if let Some(top) = template_braces.last_mut() {
                        *top = 1;
                    }
                    index += 2;
                    state = CursorLexState::Normal;
                    continue;
                }
                _ => {
                    index += 1;
                    state = CursorLexState::OtherLiteral;
                    continue;
                }
            }
        }

        match state {
            CursorLexState::Comment => {
                if bytes[index] == b'*' && index + 1 < limit && bytes[index + 1] == b'/' {
                    index += 2;
                    state = CursorLexState::Normal;
                } else {
                    index += 1;
                }
            }
            CursorLexState::DoubleString { .. } => {
                if bytes[index] == b'\\' {
                    index = (index + 2).min(limit + 1);
                    if index > limit {
                        return state;
                    }
                } else if bytes[index] == b'"' {
                    index += 1;
                    state = CursorLexState::Normal;
                } else {
                    index += 1;
                }
            }
            CursorLexState::OtherLiteral => {
                if bytes[index] == b'\\' {
                    index = (index + 2).min(limit + 1);
                    if index > limit {
                        return CursorLexState::OtherLiteral;
                    }
                } else if bytes[index] == b'\'' {
                    index += 1;
                    state = CursorLexState::Normal;
                } else {
                    index += 1;
                }
            }
            CursorLexState::Normal => match bytes[index] {
                b'/' if index + 1 < limit && bytes[index + 1] == b'/' => {
                    let newline = bytes[index..limit].iter().position(|&byte| byte == b'\n');
                    let Some(rel) = newline else {
                        return CursorLexState::Comment;
                    };
                    index += rel + 1;
                }
                b'/' if index + 1 < limit && bytes[index + 1] == b'*' => {
                    index += 2;
                    state = CursorLexState::Comment;
                }
                b'"' => {
                    state = CursorLexState::DoubleString {
                        quote_offset: index,
                    };
                    index += 1;
                }
                b'\'' => {
                    state = CursorLexState::OtherLiteral;
                    index += 1;
                }
                b'`' => {
                    template_braces.push(0);
                    in_template = true;
                    state = CursorLexState::OtherLiteral;
                    index += 1;
                }
                b'{' if !template_braces.is_empty() => {
                    if let Some(top) = template_braces.last_mut() {
                        *top += 1;
                    }
                    index += 1;
                }
                b'}' if !template_braces.is_empty() => {
                    if let Some(top) = template_braces.last_mut() {
                        *top = top.saturating_sub(1);
                        if *top == 0 {
                            state = CursorLexState::OtherLiteral;
                        }
                    }
                    index += 1;
                }
                _ => index += 1,
            },
        }
    }
    if in_template && template_braces.last().copied() == Some(0) {
        return CursorLexState::OtherLiteral;
    }
    state
}

pub(crate) fn checker_registry(checker: &Checker) -> Arc<Registry> {
    if checker.registry.functions.is_empty() {
        stdlib::shared_std_registry()
    } else {
        Arc::clone(&checker.registry)
    }
}

pub(crate) struct DocumentAstContext<'a> {
    pub current_module: Option<&'a SourceModule>,
    pub matching_module: Option<&'a SourceModule>,
    pub scope_index: Option<i32>,
    pub masked_parsed: Option<Parsed>,
}

impl DocumentAstContext<'_> {
    pub(crate) fn file<'b>(&'b self, parsed_doc: Option<&'b SyntaxParse>) -> Option<&'b File> {
        self.matching_module
            .map(|module| &*module.parsed.ast)
            .or_else(|| parsed_doc.and_then(|syn| syn.parsed.as_ref().ok().map(|p| &*p.file)))
            .or_else(|| self.masked_parsed.as_ref().map(|parsed| &*parsed.file))
    }
}

pub(crate) fn resolve_document_ast<'a>(
    checker: &Checker,
    package: Option<&'a Package>,
    parsed_doc: Option<&SyntaxParse>,
    uri: &str,
    text: &str,
    offset: usize,
) -> DocumentAstContext<'a> {
    let doc_path = uri::uri_to_path(uri);
    let current_module = doc_path
        .as_deref()
        .and_then(|path| package.and_then(|pkg| pkg.modules.iter().find(|m| m.source == path)));
    let matching_module = current_module
        .filter(|&module| parsed_doc.is_some_and(|syn| syn.hash == module.parsed.hash));
    let scope_index = doc_path
        .as_deref()
        .and_then(|path| find_scope_index(checker, package, path));
    let masked_parsed =
        if matching_module.is_some() || parsed_doc.is_some_and(|syn| syn.parsed.is_ok()) {
            None
        } else {
            parse_masked_line(text, offset)
        };
    DocumentAstContext {
        current_module,
        matching_module,
        scope_index,
        masked_parsed,
    }
}

pub(crate) fn parse_masked_line(text: &str, offset: usize) -> Option<Parsed> {
    let clamped = offset.min(text.len());
    let line_start = text[..clamped].rfind('\n').map_or(0, |idx| idx + 1);
    let line_end = text[clamped..]
        .find('\n')
        .map_or(text.len(), |rel| clamped + rel);
    let mut masked = String::with_capacity(text.len());
    masked.push_str(&text[..line_start]);
    for byte in text[line_start..line_end].bytes() {
        masked.push(if byte == b'\r' { '\r' } else { ' ' });
    }
    masked.push_str(&text[line_end..]);
    parser::parse(&masked, 0).ok()
}

pub(crate) fn find_scope_index(
    checker: &Checker,
    package: Option<&Package>,
    path: &str,
) -> Option<i32> {
    if let Some(pkg) = package
        && let Some(module) = pkg.modules.iter().find(|m| m.source == path)
        && let Some(&scope) = checker.scope_index.get(module.path.as_str())
    {
        return Some(scope);
    }
    for (index, scope) in checker.scopes.iter().enumerate() {
        if scope.file == path || (!scope.file.is_empty() && path.ends_with(scope.file.as_str())) {
            return i32::try_from(index).ok();
        }
    }
    None
}

pub(crate) fn unwrap_distinct<'a>(checker: &'a Checker, mut ty: &'a Type) -> &'a Type {
    while let Type::TDistinct(index) = ty {
        let Some(base) = &checker.distincts[*index].base else {
            break;
        };
        ty = base;
    }
    ty
}

pub(crate) fn collect_live_import_aliases(text: &str) -> FxHashMap<String, String> {
    let mut aliases = FxHashMap::default();
    if let Ok(parsed) = parser::parse(text, 0) {
        for import_decl in &parsed.file.imports {
            if !import_decl.alias.is_empty() {
                aliases.insert(import_decl.alias.to_string(), import_decl.path.to_string());
            }
        }
        return aliases;
    }
    for line in text.lines() {
        let Ok(tokens) = lexer::lex(line) else {
            continue;
        };
        if tokens.len() >= 6
            && tokens[0].symbol == Symbol::KeywordImport
            && tokens[1].symbol == Symbol::Star
            && tokens[2].symbol == Symbol::KeywordAs
            && tokens[3].kind == TokenKind::TokIdent
            && tokens[4].symbol == Symbol::KeywordFrom
            && tokens[5].kind == TokenKind::TokString
        {
            let path = tokens[5].text.trim_matches('"');
            aliases.insert(tokens[3].text.to_string(), path.to_owned());
        }
    }
    aliases
}

pub(crate) fn resolve_function_doc(checker: &Checker, scope_index: i32, line: i32) -> String {
    let Some(scope) = checker.scopes.get(scope_index) else {
        return String::new();
    };
    if scope.facts.source.is_empty() {
        return String::new();
    }
    let lines = query_json::split_lines(&scope.facts.source);
    query_json::find_doc_comment(&lines, line)
}

pub(crate) fn collect_std_source_decls(path: &str) -> Vec<(String, Parsed, String)> {
    let extension = modules::extension_path(path);
    let mut sources = Vec::new();
    for part in [extension.as_str(), path] {
        if part.is_empty() {
            continue;
        }
        if let Some(src) = stdtext::std_source_for(part)
            && !src.is_empty()
            && let Ok(parsed) = parser::parse(src, 0)
        {
            sources.push((part.to_owned(), parsed, src.to_owned()));
        }
    }
    sources
}

pub(crate) fn format_func_signature(
    arena: &AstArena,
    func: &FuncDecl,
    doc: String,
) -> ResolvedSignature {
    let label = signature::write_function(arena, func);
    let params = func
        .parameters
        .iter()
        .map(|parameter| {
            let mut param_label = String::new();
            if parameter.is_mutable {
                param_label.push_str("mutable ");
            }
            if parameter.escaping {
                param_label.push_str("escaping ");
            }
            param_label.push_str(&parameter.name);
            if let Some(ty) = &parameter.ty {
                param_label.push_str(": ");
                param_label.push_str(&signature::write_type(ty));
            }
            CallableParam {
                name: parameter.name.clone(),
                label: param_label,
            }
        })
        .collect();
    ResolvedSignature { label, doc, params }
}

pub(crate) fn format_builtin_signature(builtin: &StdFunc) -> ResolvedSignature {
    if !builtin.signature.is_empty() {
        let label = format!("export function {}{}", builtin.key, builtin.signature);
        let params = extract_signature_params(&builtin.signature);
        return ResolvedSignature {
            label,
            doc: builtin.doc.clone(),
            params,
        };
    }
    let mut params = Vec::new();
    let mut param_texts = Vec::new();
    if !builtin.check.is_empty() && builtin.check != "fixed" {
        param_texts.push("...".to_owned());
    }
    for (index, param_ty) in builtin.parameters.iter().enumerate() {
        let flag = if builtin.mutables.get(index).copied().unwrap_or(false) {
            "mutable "
        } else {
            ""
        };
        let raw_name = builtin
            .parameter_names
            .get(index)
            .map_or("", SmolStr::as_str);
        let text = if raw_name.is_empty() {
            format!("{flag}{param_ty}")
        } else {
            format!("{flag}{raw_name}: {param_ty}")
        };
        if raw_name.is_empty() {
            params.push(CallableParam {
                name: SmolStr::default(),
                label: text.clone(),
            });
        } else {
            params.push(CallableParam {
                name: SmolStr::new(raw_name),
                label: text.clone(),
            });
        }
        param_texts.push(text);
    }
    let mut label = format!(
        "export function {}({})",
        builtin.key,
        param_texts.join(", ")
    );
    if !builtin.result.is_empty() && builtin.result != "void" {
        label.push_str(": ");
        label.push_str(&builtin.result);
    }
    if !builtin.effects.is_empty() {
        let effects: Vec<&str> = builtin.effects.iter().map(SmolStr::as_str).collect();
        label.push_str(" uses ");
        label.push_str(&effects.join(", "));
    }
    ResolvedSignature {
        label,
        doc: builtin.doc.clone(),
        params,
    }
}

pub(crate) fn format_variant_signature(
    checker: &Checker,
    enum_name: &str,
    variant: &Variant,
) -> ResolvedSignature {
    let mut params = Vec::new();
    let mut param_texts = Vec::new();
    for field in &variant.fields {
        let pretty = format!("{}: {}", field.name, check::type_string(checker, &field.ty));
        params.push(CallableParam {
            name: field.name.clone(),
            label: pretty.clone(),
        });
        param_texts.push(pretty);
    }
    let label = if param_texts.is_empty() {
        format!("{enum_name}.{}", variant.name)
    } else {
        format!(
            "{enum_name}.{}({}): {enum_name}",
            variant.name,
            param_texts.join(", ")
        )
    };
    ResolvedSignature {
        label,
        doc: String::new(),
        params,
    }
}

pub(crate) fn format_variant_decl_signature(
    enum_name: &str,
    variant: &VariantDecl,
) -> ResolvedSignature {
    let mut params = Vec::new();
    let mut param_texts = Vec::new();
    for field in &variant.fields {
        let text = format!("{}: {}", field.name, signature::write_type(&field.ty));
        params.push(CallableParam {
            name: field.name.clone(),
            label: text.clone(),
        });
        param_texts.push(text);
    }
    let label = if param_texts.is_empty() {
        format!("{enum_name}.{}", variant.name)
    } else {
        format!(
            "{enum_name}.{}({}): {enum_name}",
            variant.name,
            param_texts.join(", ")
        )
    };
    ResolvedSignature {
        label,
        doc: String::new(),
        params,
    }
}

fn extract_signature_params(signature: &str) -> Vec<CallableParam> {
    let Some(open) = signature.find('(') else {
        return Vec::new();
    };
    let mut depth = 0_usize;
    let mut close = None;
    for (rel, ch) in signature[open..].char_indices() {
        match ch {
            '(' | '<' | '[' => depth += 1,
            ')' | '>' | ']' => {
                depth = depth.saturating_sub(1);
                if depth == 0 && ch == ')' {
                    close = Some(open + rel);
                    break;
                }
            }
            _ => {}
        }
    }
    let Some(close) = close else {
        return Vec::new();
    };
    let inner = signature[open + 1..close].trim();
    if inner.is_empty() {
        return Vec::new();
    }
    let mut params = Vec::new();
    let mut start = 0_usize;
    let mut arg_depth = 0_usize;
    for (idx, ch) in inner.char_indices() {
        match ch {
            '(' | '<' | '[' => arg_depth += 1,
            ')' | '>' | ']' => arg_depth = arg_depth.saturating_sub(1),
            ',' if arg_depth == 0 => {
                push_parsed_param(&mut params, &inner[start..idx]);
                start = idx + 1;
            }
            _ => {}
        }
    }
    push_parsed_param(&mut params, &inner[start..]);
    params
}

fn push_parsed_param(params: &mut Vec<CallableParam>, chunk: &str) {
    let label = chunk.trim();
    if label.is_empty() {
        return;
    }
    let name_part = label.split(':').next().unwrap_or("");
    let raw_name = name_part
        .trim()
        .trim_start_matches("mutable ")
        .trim_start_matches("escaping ")
        .trim();
    let name = if raw_name == "..." || raw_name.contains(['(', '<', ')']) {
        SmolStr::default()
    } else {
        SmolStr::new(raw_name)
    };
    params.push(CallableParam {
        name,
        label: label.to_owned(),
    });
}

struct FoundCall<'a> {
    id: NodeId,
    pos: Pos,
    callee: ExprId,
    arguments: &'a [Arg],
}

fn signature_from_ast(
    checker: &Checker,
    scope_index: Option<i32>,
    text: &str,
    file: &File,
    tokens: &[Token],
    cursor: Pos,
) -> Option<SignatureHelp> {
    let mut best: Option<FoundCall<'_>> = None;
    find_innermost_call_in_file(file, tokens, cursor, &mut best);
    let call = best?;

    let (comma_index, token_arg_name) = scan_active_argument(tokens, call.pos, cursor);
    let written_name = call
        .arguments
        .get(comma_index)
        .and_then(|arg| arg.name.as_deref())
        .or(token_arg_name);

    let resolved = resolve_ast_callee(checker, scope_index, text, file, call.id, call.callee)?;
    Some(build_signature_help(&resolved, comma_index, written_name))
}

fn signature_from_tokens(
    checker: &Checker,
    scope_index: Option<i32>,
    text: &str,
    offset: usize,
    file: Option<&File>,
) -> Option<SignatureHelp> {
    let prefix = &text[..offset.min(text.len())];
    let tokens = lexer::lex(prefix).ok()?;
    let mut stack: Vec<(usize, usize, usize)> = Vec::new();
    for (index, token) in tokens.iter().enumerate() {
        match token.symbol {
            Symbol::LeftParen => stack.push((index, 0, index + 1)),
            Symbol::LeftBracket | Symbol::LeftBrace => stack.push((usize::MAX, 0, index + 1)),
            Symbol::Comma => {
                if let Some((open_idx, commas, arg_start)) = stack.last_mut()
                    && *open_idx != usize::MAX
                {
                    *commas += 1;
                    *arg_start = index + 1;
                }
            }
            Symbol::RightParen | Symbol::RightBracket | Symbol::RightBrace => {
                stack.pop();
            }
            _ => {}
        }
    }
    let &(open_idx, comma_index, arg_start) = stack
        .iter()
        .rev()
        .find(|(open_idx, ..)| *open_idx != usize::MAX)?;
    let written_name = find_named_arg_in_slice(&tokens[arg_start..]);
    let (qualifier, name) = extract_callee_tokens(&tokens, open_idx)?;
    let resolved = resolve_named_callee(checker, scope_index, text, file, qualifier, name)?;
    Some(build_signature_help(&resolved, comma_index, written_name))
}

fn extract_callee_tokens(tokens: &[Token], open_idx: usize) -> Option<(Option<&str>, &str)> {
    let mut idx = open_idx;
    while idx > 0 && tokens[idx - 1].kind == TokenKind::TokNewline {
        idx -= 1;
    }
    if idx > 0 && tokens[idx - 1].symbol == Symbol::Greater {
        let mut depth = 1_usize;
        idx -= 1;
        while idx > 0 && depth > 0 {
            idx -= 1;
            match tokens[idx].symbol {
                Symbol::Greater | Symbol::ShiftRight => depth += 1,
                Symbol::Less => depth -= 1,
                _ => {}
            }
        }
    }
    while idx > 0 && tokens[idx - 1].kind == TokenKind::TokNewline {
        idx -= 1;
    }
    if idx == 0 {
        return None;
    }
    let member_tok = &tokens[idx - 1];
    if member_tok.kind != TokenKind::TokIdent {
        return None;
    }
    if idx >= 3
        && tokens[idx - 2].symbol == Symbol::Dot
        && tokens[idx - 3].kind == TokenKind::TokIdent
    {
        return Some((
            Some(tokens[idx - 3].text.as_str()),
            member_tok.text.as_str(),
        ));
    }
    Some((None, member_tok.text.as_str()))
}

fn find_innermost_call_in_file<'a>(
    file: &'a File,
    tokens: &[Token],
    cursor: Pos,
    best: &mut Option<FoundCall<'a>>,
) {
    for decl in file.declarations.iter() {
        match decl {
            Decl::Func(func) => {
                for &req in &func.requires {
                    find_call_in_expr(file, tokens, req, cursor, best);
                }
                if let Some(body) = &func.body {
                    find_call_in_block(file, tokens, body, cursor, best);
                }
            }
            Decl::Const(const_decl) => {
                find_call_in_expr(file, tokens, const_decl.value, cursor, best);
            }
            Decl::Test(test_decl) => {
                find_call_in_block(file, tokens, &test_decl.body, cursor, best);
            }
            Decl::Impl(impl_decl) => {
                for func in &impl_decl.functions {
                    if let Some(body) = &func.body {
                        find_call_in_block(file, tokens, body, cursor, best);
                    }
                }
            }
            Decl::Struct(struct_decl) => {
                for field in &struct_decl.fields {
                    if let Some(default) = field.default {
                        find_call_in_expr(file, tokens, default, cursor, best);
                    }
                }
            }
            _ => {}
        }
    }
}

fn find_call_in_block<'a>(
    file: &'a File,
    tokens: &[Token],
    block: &'a Block,
    cursor: Pos,
    best: &mut Option<FoundCall<'a>>,
) {
    for &stmt_id in &block.statements {
        find_call_in_stmt(file, tokens, stmt_id, cursor, best);
    }
}

fn find_call_in_stmt<'a>(
    file: &'a File,
    tokens: &[Token],
    stmt_id: StmtId,
    cursor: Pos,
    best: &mut Option<FoundCall<'a>>,
) {
    match &file.arena[stmt_id] {
        Stmt::BlockStmt(block) => find_call_in_block(file, tokens, block, cursor, best),
        Stmt::VarStmt(data) => find_call_in_expr(file, tokens, data.value, cursor, best),
        Stmt::YieldStmt(data) => find_call_in_expr(file, tokens, data.value, cursor, best),
        Stmt::AssignStmt { target, value, .. } | Stmt::CompoundAssignStmt { target, value, .. } => {
            find_call_in_expr(file, tokens, *target, cursor, best);
            find_call_in_expr(file, tokens, *value, cursor, best);
        }
        Stmt::ExprStmt { expression, .. } => {
            find_call_in_expr(file, tokens, *expression, cursor, best);
        }
        Stmt::ReturnStmt {
            value: Some(expression),
            ..
        } => find_call_in_expr(file, tokens, *expression, cursor, best),
        Stmt::IfStmt(data) => {
            find_call_in_expr(file, tokens, data.condition, cursor, best);
            find_call_in_block(file, tokens, &data.then, cursor, best);
            if let Some(other) = data.or_else {
                find_call_in_stmt(file, tokens, other, cursor, best);
            }
        }
        Stmt::WhileStmt(data) => {
            find_call_in_expr(file, tokens, data.condition, cursor, best);
            find_call_in_block(file, tokens, &data.body, cursor, best);
        }
        Stmt::CForStmt(data) => {
            if let Some(init_stmt) = data.init {
                find_call_in_stmt(file, tokens, init_stmt, cursor, best);
            }
            if let Some(cond) = data.condition {
                find_call_in_expr(file, tokens, cond, cursor, best);
            }
            if let Some(step_stmt) = data.step {
                find_call_in_stmt(file, tokens, step_stmt, cursor, best);
            }
            find_call_in_block(file, tokens, &data.body, cursor, best);
        }
        Stmt::ForStmt(data) => {
            find_call_in_expr(file, tokens, data.iterable, cursor, best);
            find_call_in_block(file, tokens, &data.body, cursor, best);
        }
        _ => {}
    }
}

fn find_call_in_expr<'a>(
    file: &'a File,
    tokens: &[Token],
    expr_id: ExprId,
    cursor: Pos,
    best: &mut Option<FoundCall<'a>>,
) {
    match &file.arena[expr_id] {
        Expr::CallExpr { id, pos, data } => {
            if !file.facts.tagged_calls.contains(id)
                && *pos < cursor
                && find_call_end(file, tokens, *id, *pos).is_some_and(|end| cursor < end)
                && best.as_ref().is_none_or(|prev| prev.pos < *pos)
            {
                *best = Some(FoundCall {
                    id: *id,
                    pos: *pos,
                    callee: data.callee,
                    arguments: &data.arguments,
                });
            }
            find_call_in_expr(file, tokens, data.callee, cursor, best);
            for arg in &data.arguments {
                find_call_in_expr(file, tokens, arg.value, cursor, best);
            }
        }
        Expr::TemplateLit { parts, .. } => {
            for &part in parts {
                find_call_in_expr(file, tokens, part, cursor, best);
            }
        }
        Expr::FieldExpr { target, .. } => find_call_in_expr(file, tokens, *target, cursor, best),
        Expr::IsExpr { subject, .. } => find_call_in_expr(file, tokens, *subject, cursor, best),
        Expr::IndexExpr { target, index, .. } => {
            find_call_in_expr(file, tokens, *target, cursor, best);
            find_call_in_expr(file, tokens, *index, cursor, best);
        }
        Expr::MapLit { data, .. } => {
            for &item in data.keys.iter().chain(data.values.iter()) {
                find_call_in_expr(file, tokens, item, cursor, best);
            }
        }
        Expr::UnaryExpr { operand, .. }
        | Expr::AwaitExpr { operand, .. }
        | Expr::AsyncExpr { body: operand, .. } => {
            find_call_in_expr(file, tokens, *operand, cursor, best);
        }
        Expr::BinaryExpr { left, right, .. } => {
            find_call_in_expr(file, tokens, *left, cursor, best);
            find_call_in_expr(file, tokens, *right, cursor, best);
        }
        Expr::StructLit { data, .. } => {
            for field in &data.fields {
                find_call_in_expr(file, tokens, field.value, cursor, best);
            }
            if let Some(base) = data.spread {
                find_call_in_expr(file, tokens, base, cursor, best);
            }
        }
        Expr::ArrayLit { elements, .. } => {
            for &item in elements {
                find_call_in_expr(file, tokens, item, cursor, best);
            }
        }
        Expr::MatchExpr { data, .. } => {
            find_call_in_expr(file, tokens, data.subject, cursor, best);
            find_call_in_arms(file, tokens, &data.arms, cursor, best);
        }
        Expr::BlockExpr { block, .. } => find_call_in_block(file, tokens, block, cursor, best),
        Expr::ArrowExpr { data, .. } => {
            if let Some(expr_body) = data.body {
                find_call_in_expr(file, tokens, expr_body, cursor, best);
            }
            if let Some(block_body) = &data.block {
                find_call_in_block(file, tokens, block_body, cursor, best);
            }
        }
        _ => {}
    }
}

fn find_call_in_arms<'a>(
    file: &'a File,
    tokens: &[Token],
    arms: &'a [MatchArm],
    cursor: Pos,
    best: &mut Option<FoundCall<'a>>,
) {
    for arm in arms {
        if let Some(guard) = arm.guard {
            find_call_in_expr(file, tokens, guard, cursor, best);
        }
        if let Some(body) = arm.body {
            find_call_in_expr(file, tokens, body, cursor, best);
        }
        if let Some(block) = &arm.block {
            find_call_in_block(file, tokens, block, cursor, best);
        }
    }
}

fn find_call_end(file: &File, tokens: &[Token], id: NodeId, open_pos: Pos) -> Option<Pos> {
    if let Some(&end) = file.facts.call_ends.get(&id) {
        return Some(end);
    }
    let start_idx = symbols::find_token_index(tokens, open_pos);
    let mut depth = 0_usize;
    for token in tokens.get(start_idx..)? {
        match token.symbol {
            Symbol::LeftParen => depth += 1,
            Symbol::RightParen => {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    return Some(Pos {
                        line: token.end_line,
                        column: token.end_column,
                    });
                }
            }
            _ => {}
        }
    }
    None
}

fn scan_active_argument(tokens: &[Token], open_pos: Pos, cursor: Pos) -> (usize, Option<&str>) {
    let start_idx = symbols::find_token_index(tokens, open_pos);
    let mut depth = 0_usize;
    let mut comma_index = 0_usize;
    let mut arg_start = start_idx + 1;
    let mut arg_end = start_idx + 1;

    for (rel, token) in tokens.get(start_idx..).unwrap_or(&[]).iter().enumerate() {
        let tok_pos = Pos {
            line: token.line,
            column: token.column,
        };
        if tok_pos >= cursor {
            break;
        }
        let abs = start_idx + rel;
        arg_end = abs + 1;
        match token.symbol {
            Symbol::LeftParen | Symbol::LeftBracket | Symbol::LeftBrace => depth += 1,
            Symbol::RightParen | Symbol::RightBracket | Symbol::RightBrace => {
                depth = depth.saturating_sub(1);
            }
            Symbol::Comma if depth == 1 => {
                comma_index += 1;
                arg_start = abs + 1;
            }
            _ => {}
        }
    }
    let slice = tokens.get(arg_start..arg_end.max(arg_start)).unwrap_or(&[]);
    (comma_index, find_named_arg_in_slice(slice))
}

fn find_named_arg_in_slice(tokens: &[Token]) -> Option<&str> {
    let mut iter = tokens
        .iter()
        .filter(|tok| tok.kind != TokenKind::TokNewline);
    let first = iter.next()?;
    let second = iter.next()?;
    if first.kind == TokenKind::TokIdent && second.symbol == Symbol::Colon {
        Some(first.text.as_str())
    } else {
        None
    }
}

fn resolve_ast_callee(
    checker: &Checker,
    scope_index: Option<i32>,
    text: &str,
    file: &File,
    call_id: NodeId,
    callee: ExprId,
) -> Option<ResolvedSignature> {
    if let Some(body_ref) = find_checked_body_ref(checker, scope_index, call_id)
        && let Some(sig) = resolve_body_ref_signature(checker, body_ref)
    {
        return Some(sig);
    }
    match &file.arena[callee] {
        Expr::Ident { name, .. } => {
            resolve_named_callee(checker, scope_index, text, Some(file), None, name)
        }
        Expr::FieldExpr { target, name, .. } => {
            if let Expr::Ident {
                name: qualifier, ..
            } = &file.arena[*target]
            {
                return resolve_named_callee(
                    checker,
                    scope_index,
                    text,
                    Some(file),
                    Some(qualifier),
                    name,
                );
            }
            None
        }
        _ => None,
    }
}

fn find_checked_body_ref(
    checker: &Checker,
    scope_index: Option<i32>,
    node_id: NodeId,
) -> Option<&BodyRef> {
    let module_path = scope_index
        .and_then(|idx| checker.scopes.get(idx))
        .map(|s| s.path.as_str());
    for body in &checker.bodies {
        if !body.type_arguments.is_empty() {
            continue;
        }
        if let Some(path) = module_path
            && body.module != path
        {
            continue;
        }
        let slot = check::find_body_slot(body, node_id);
        if slot >= 0
            && let Some(body_ref) = body.refs.get(slot)
            && !matches!(body_ref, BodyRef::Unresolved)
        {
            return Some(body_ref);
        }
    }
    None
}

fn resolve_body_ref_signature(checker: &Checker, body_ref: &BodyRef) -> Option<ResolvedSignature> {
    match *body_ref {
        BodyRef::Function(func_index) => {
            let info = checker.functions.get(func_index)?;
            let scope = checker.scopes.get(info.scope)?;
            let doc = resolve_function_doc(checker, info.scope, info.declaration.pos.line);
            Some(format_func_signature(&scope.arena, &info.declaration, doc))
        }
        BodyRef::Implementation(impl_index, method_index) => {
            let impl_info = checker.implementations.get(impl_index)?;
            let scope = checker.scopes.get(impl_info.scope)?;
            let slot = usize::try_from(method_index).ok()?;
            let func = impl_info.functions.get(slot)?;
            let doc = resolve_function_doc(checker, impl_info.scope, func.declaration.pos.line);
            Some(format_func_signature(&scope.arena, &func.declaration, doc))
        }
        BodyRef::Builtin(builtin_index) => checker
            .registry
            .functions
            .get(builtin_index)
            .map(format_builtin_signature),
        BodyRef::Constructor(enum_index, variant_index) => {
            let enum_info = checker.enums.get(enum_index)?;
            let slot = usize::try_from(variant_index).ok()?;
            let variant = enum_info.variants.get(slot)?;
            Some(format_variant_signature(checker, &enum_info.name, variant))
        }
        BodyRef::TraitFunction(trait_index, ref member) => {
            let trait_info = checker.traits.get(trait_index)?;
            let func = trait_info.functions.iter().find(|f| f.name == **member)?;
            let scope_index = *checker.scope_index.get(trait_info.module.as_str())?;
            let scope = checker.scopes.get(scope_index)?;
            Some(format_func_signature(
                &scope.arena,
                &func.declaration,
                String::new(),
            ))
        }
        _ => None,
    }
}

fn resolve_named_callee(
    checker: &Checker,
    scope_index: Option<i32>,
    text: &str,
    file: Option<&File>,
    qualifier: Option<&str>,
    name: &str,
) -> Option<ResolvedSignature> {
    let scope = scope_index.and_then(|idx| checker.scopes.get(idx));
    let registry = checker_registry(checker);

    if let Some(qualifier_name) = qualifier {
        let module_path = scope
            .and_then(|mod_scope| {
                mod_scope
                    .modules
                    .get(qualifier_name)
                    .map(SmolStr::to_string)
            })
            .or_else(|| collect_live_import_aliases(text).remove(qualifier_name));
        if let Some(path) = module_path {
            if let Some(std_module) = registry.modules.get(path.as_str())
                && let Some(&builtin_index) = std_module.functions.get(name)
                && let Some(builtin) = registry.functions.get(builtin_index)
            {
                return Some(format_builtin_signature(builtin));
            }
            for target_idx in [
                scopes::source_scope(checker, &path),
                scopes::extension_scope(checker, &path),
            ] {
                if target_idx >= 0
                    && let Some(target_scope) = checker.scopes.get(target_idx)
                    && let Some(&decl_idx) = target_scope.exports.get(name)
                    && let Some(Decl::Func(func)) = target_scope.declarations.get(decl_idx)
                {
                    let doc = resolve_function_doc(checker, target_idx, func.pos.line);
                    return Some(format_func_signature(&target_scope.arena, func, doc));
                }
            }
            if path.starts_with("std/") {
                for (_, parsed, src) in collect_std_source_decls(&path) {
                    if let Some(Decl::Func(func)) =
                        parsed.file.declarations.iter().find(
                            |decl| matches!(decl, Decl::Func(f) if f.exported && f.name == name),
                        )
                    {
                        let lines = query_json::split_lines(&src);
                        let doc = query_json::find_doc_comment(&lines, func.pos.line);
                        return Some(format_func_signature(&parsed.file.arena, func, doc));
                    }
                }
            }
        }
        if let Some(mod_scope) = scope {
            if let Some(ty) = mod_scope.types.get(qualifier_name)
                && let Type::TEnum(enum_idx) = *unwrap_distinct(checker, ty)
                && let Some(enum_info) = checker.enums.get(enum_idx)
                && let Some(variant) = enum_info.variants.iter().find(|v| v.name == name)
            {
                return Some(format_variant_signature(checker, &enum_info.name, variant));
            }
            if let Some(&generic_idx) = mod_scope.generics.get(qualifier_name)
                && let Some(generic_info) = checker.generics.get(generic_idx)
                && !generic_info.is_struct
                && let Some(sig) = find_generic_variant_signature(checker, generic_info, name)
            {
                return Some(sig);
            }
        }
        if let Some(parsed_file) = file
            && let Some(Decl::Enum(enum_decl)) = parsed_file
                .declarations
                .iter()
                .find(|decl| matches!(decl, Decl::Enum(e) if e.name == qualifier_name))
            && let Some(variant) = enum_decl.variants.iter().find(|v| v.name == name)
        {
            return Some(format_variant_decl_signature(&enum_decl.name, variant));
        }
        return None;
    }

    if let Some(mod_scope) = scope {
        if let Some(&func_index) = mod_scope.functions.get(name)
            && let Some(func_info) = checker.functions.get(func_index)
            && let Some(func_scope) = checker.scopes.get(func_info.scope)
        {
            let doc =
                resolve_function_doc(checker, func_info.scope, func_info.declaration.pos.line);
            return Some(format_func_signature(
                &func_scope.arena,
                &func_info.declaration,
                doc,
            ));
        }
        if let Some(&builtin_index) = mod_scope.imported.get(name)
            && let Some(builtin) = registry.functions.get(builtin_index)
        {
            return Some(format_builtin_signature(builtin));
        }
    }
    if let Some(&prelude_index) = registry.prelude.get(name)
        && let Some(builtin) = registry.functions.get(prelude_index)
    {
        return Some(format_builtin_signature(builtin));
    }
    if let Some(parsed_file) = file {
        if let Some(Decl::Func(func)) = parsed_file
            .declarations
            .iter()
            .find(|decl| matches!(decl, Decl::Func(f) if f.name == name))
        {
            let lines = query_json::split_lines(text);
            let doc = query_json::find_doc_comment(&lines, func.pos.line);
            return Some(format_func_signature(&parsed_file.arena, func, doc));
        }
        for decl in parsed_file.declarations.iter() {
            if let Decl::Enum(enum_decl) = decl
                && let Some(variant) = enum_decl.variants.iter().find(|v| v.name == name)
            {
                return Some(format_variant_decl_signature(&enum_decl.name, variant));
            }
        }
    }
    if let Some(mod_scope) = scope {
        for ty in mod_scope.types.values() {
            if let Type::TEnum(enum_idx) = *unwrap_distinct(checker, ty)
                && let Some(enum_info) = checker.enums.get(enum_idx)
                && let Some(variant) = enum_info.variants.iter().find(|v| v.name == name)
            {
                return Some(format_variant_signature(checker, &enum_info.name, variant));
            }
        }
        for &generic_idx in mod_scope.generics.values() {
            if let Some(generic_info) = checker.generics.get(generic_idx)
                && !generic_info.is_struct
                && let Some(sig) = find_generic_variant_signature(checker, generic_info, name)
            {
                return Some(sig);
            }
        }
    }
    for generic_info in &checker.generics {
        if !generic_info.is_struct
            && matches!(generic_info.name.as_str(), "Option" | "Result")
            && let Some(sig) = find_generic_variant_signature(checker, generic_info, name)
        {
            return Some(sig);
        }
    }
    None
}

fn find_generic_variant_signature(
    checker: &Checker,
    generic_info: &GenericInfo,
    name: &str,
) -> Option<ResolvedSignature> {
    if let Some(variant) = generic_info.variants.iter().find(|v| v.name == name) {
        return Some(format_variant_signature(
            checker,
            &generic_info.name,
            variant,
        ));
    }
    generic_info
        .variant_declarations
        .iter()
        .find(|v| v.name == name)
        .map(|variant| format_variant_decl_signature(&generic_info.name, variant))
}

fn build_signature_help(
    resolved: &ResolvedSignature,
    comma_index: usize,
    written_name: Option<&str>,
) -> SignatureHelp {
    let parameters: Vec<ParameterInformation> = resolved
        .params
        .iter()
        .scan(0_usize, |search_from, param| {
            let start_byte = resolved.label[*search_from..]
                .find(&param.label)
                .map_or(0, |rel| *search_from + rel);
            let end_byte = start_byte + param.label.len();
            *search_from = end_byte;
            let start = u32::try_from(resolved.label[..start_byte].encode_utf16().count())
                .unwrap_or(u32::MAX);
            let end = u32::try_from(resolved.label[..end_byte].encode_utf16().count())
                .unwrap_or(u32::MAX);
            Some(ParameterInformation {
                label: ParameterLabel::LabelOffsets([start, end]),
                documentation: None,
            })
        })
        .collect();

    let active_parameter = if resolved.params.is_empty() {
        None
    } else if let Some(name) = written_name {
        resolved
            .params
            .iter()
            .position(|param| param.name == name)
            .and_then(|idx| u32::try_from(idx).ok())
    } else if comma_index < resolved.params.len() {
        u32::try_from(comma_index).ok()
    } else {
        None
    };

    SignatureHelp {
        signatures: vec![SignatureInformation {
            label: resolved.label.clone(),
            documentation: (!resolved.doc.is_empty())
                .then(|| Documentation::String(resolved.doc.clone())),
            parameters: Some(parameters),
            active_parameter,
        }],
        active_signature: Some(0),
        active_parameter,
    }
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;

    use lsp_types::{ParameterLabel, Position};
    use nox_check::check::check::{self, BodyInfo, BodyRef, BodyRoot};
    use nox_check::collections::{Map, Table};
    use nox_db::{AnalysisHost, Cancelled, uri};
    use nox_syntax::line_index::PositionEncoding;
    use nox_syntax::parser;
    use smol_str::SmolStr;

    use super::{signature_help, signature_help_with_checker};

    #[test]
    fn regular_named_and_nested_calls_compute_active_parameter() {
        let mut host = AnalysisHost::new();
        let src = "\
/// Adds two integers
function add(left: int, right: int): int {
  return left + right
}
function outer(first: int, second: int): int {
  return first + second
}
function main(): int {
  let x = add(1, 2)
  let y = add(right: 2, left: 1)
  return outer(add(3, 4), 5)
}
";
        let uri = "file:///tmp/sig_regular.nra";
        host.open_document(uri, 1, src);
        let snap = host.snapshot();

        let help_second = signature_help(&snap, uri, Position::new(8, 17), PositionEncoding::Utf16)
            .expect("ok")
            .expect("sig");
        assert_eq!(
            help_second.signatures[0].label,
            "function add(left: int, right: int): int"
        );
        assert_eq!(help_second.active_parameter, Some(1));
        assert_eq!(
            help_second.signatures[0]
                .parameters
                .as_ref()
                .expect("params")
                .len(),
            2
        );
        if let Some(params) = &help_second.signatures[0].parameters {
            assert_eq!(params[0].label, ParameterLabel::LabelOffsets([13, 22]));
        }

        // Named arg `left: 1` at col 26 is second argument written, binds parameter index 0
        let help_named = signature_help(&snap, uri, Position::new(9, 26), PositionEncoding::Utf16)
            .expect("ok")
            .expect("sig");
        assert_eq!(help_named.active_parameter, Some(0));

        // Nested call: inside `add(3, 4)` selects inner `add`, not `outer`
        let help_inner = signature_help(&snap, uri, Position::new(10, 22), PositionEncoding::Utf16)
            .expect("ok")
            .expect("sig inner");
        assert!(help_inner.signatures[0].label.contains("function add"));
        assert_eq!(help_inner.active_parameter, Some(1));

        // Nested call: after `add(3, 4), ` selects `outer` at parameter 1
        let help_outer = signature_help(&snap, uri, Position::new(10, 26), PositionEncoding::Utf16)
            .expect("ok")
            .expect("sig outer");
        assert!(help_outer.signatures[0].label.contains("function outer"));
        assert_eq!(help_outer.active_parameter, Some(1));
    }

    #[test]
    fn std_builtins_enum_variants_and_body_ref_work() {
        let mut host = AnalysisHost::new();
        let src = "\
import * as Str from \"std/string\"
enum Shape {
  Circle(radius: int),
  Rect(width: int, height: int),
}
function main() {
  let _a = Str.slice(\"abc\", 0, 2)
  let _b = Shape.Rect(10, 20)
  let _c = Some(42)
}
";
        let uri = "file:///tmp/sig_builtins.nra";
        host.open_document(uri, 1, src);
        let snap = host.snapshot();

        let std_sig = signature_help(&snap, uri, Position::new(6, 28), PositionEncoding::Utf16)
            .expect("ok")
            .expect("std sig");
        assert_eq!(
            std_sig.signatures[0].label,
            "export function slice(text: string, start: int, end: int): Option<string> uses alloc"
        );
        assert_eq!(std_sig.active_parameter, Some(1));

        let variant_sig = signature_help(&snap, uri, Position::new(7, 27), PositionEncoding::Utf16)
            .expect("ok")
            .expect("variant sig");
        assert_eq!(
            variant_sig.signatures[0].label,
            "Shape.Rect(width: int, height: int): Shape"
        );
        assert_eq!(variant_sig.active_parameter, Some(1));

        let opt_sig = signature_help(&snap, uri, Position::new(8, 17), PositionEncoding::Utf16)
            .expect("ok")
            .expect("option sig");
        assert!(opt_sig.signatures[0].label.starts_with("Option.Some("));
        assert_eq!(opt_sig.active_parameter, Some(0));
    }

    #[test]
    fn checker_body_ref_and_unclosed_call_and_cancellation() {
        let mut host = AnalysisHost::new();
        let path = "/tmp/sig_checker_test.nra";
        let uri = uri::path_to_uri(path);
        let src = "function main() {\n  print(\"hi\")\n}\n";
        host.open_document(&uri, 1, src);

        let parsed = parser::parse(src, 0).expect("parse");
        let print_call_id = if let nox_syntax::ast::Decl::Func(func) = &parsed.file.declarations[0]
            && let Some(body) = &func.body
            && let nox_syntax::ast::Stmt::ExprStmt { expression, .. } =
                &parsed.file.arena[body.statements[0]]
            && let nox_syntax::ast::Expr::CallExpr { id, .. } = &parsed.file.arena[*expression]
        {
            *id
        } else {
            panic!("expected call stmt");
        };
        let mut checker = check::new_checker(parsed.next_id);
        let print_idx = *checker.registry.prelude.get("print").expect("print");
        let mut refs = Table::filled(BodyRef::Unresolved, parsed.next_id);
        refs[print_call_id] = BodyRef::Builtin(print_idx);
        checker.bodies.push(BodyInfo {
            module: SmolStr::new("main"),
            kind: SmolStr::new("func"),
            name: "main".to_owned(),
            type_arguments: Vec::new(),
            arena: Arc::clone(&parsed.file.arena),
            root: BodyRoot::RootBlock(Arc::clone(&parsed.file.arena), Arc::default()),
            first: 0,
            types: Table::filled(None, parsed.next_id),
            refs,
            declared: Table::filled(-1, parsed.next_id),
            locals: Table::new(),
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

        let snap = host.snapshot();
        let sig = signature_help_with_checker(
            &snap,
            &checker,
            &uri,
            Position::new(1, 9),
            PositionEncoding::Utf16,
        )
        .expect("ok")
        .expect("sig");
        assert!(sig.signatures[0].label.contains("export function print"));
        assert_eq!(sig.active_parameter, Some(0));

        // Unclosed call token fallback
        let incomplete = "\
import * as Str from \"std/string\"
function main() {
  Str.repeat(\"x\", ";
        host.change_document(&uri, 2, incomplete);
        let snap2 = host.snapshot();
        let incomplete_sig =
            signature_help(&snap2, &uri, Position::new(2, 18), PositionEncoding::Utf16)
                .expect("ok")
                .expect("incomplete sig");
        assert!(
            incomplete_sig.signatures[0]
                .label
                .contains("function repeat")
        );
        assert_eq!(incomplete_sig.active_parameter, Some(1));

        // Superseded snapshot returns Cancelled
        host.change_document(&uri, 3, "function main() { let _x = Pos { line: 1 } }\n");
        let cancelled = signature_help(&snap2, &uri, Position::new(2, 18), PositionEncoding::Utf16);
        assert_eq!(cancelled, Err(Cancelled));
    }
}
