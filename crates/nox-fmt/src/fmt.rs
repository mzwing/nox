//! File, import, declaration and statement printer, ported from `tools/fmt.nra`

use std::sync::Arc;

use nox_syntax::arena::StmtId;
use nox_syntax::ast::{
    AliasDecl, Attribute, Block, CForStmtData, ConstDecl, Decl, DistinctDecl, EnumDecl, Expr,
    ExternBlock, FieldDecl, File, ForStmtData, FuncDecl, ImplDecl, ImportDecl, Param, Pattern, Pos,
    Stmt, StructDecl, TestDecl, TraitDecl, TypeExpr, VariantDecl, YieldBinding,
};
use nox_syntax::lexer::{self, TokenKind};
use nox_syntax::parser;
use nox_syntax::trivia::{CommentKind, FOR_AWAIT_PAREN_TAG, Placement, Trivia, TriviaKey};
use smol_str::SmolStr;

use crate::config::FmtConfig;
use crate::doc::{self, DocArena, DocId};
use crate::printer::{self, HeaderComments, PrintContext, Printer};
use crate::{exprs, imports};

const MAX_PASSES: usize = 5;

/// Formats Narra source text to a fixed point using `config`
///
/// # Errors
/// Returns `line:column: message` on syntax errors, lost comments, or non-convergence
#[expect(
    clippy::needless_pass_by_value,
    reason = "matches existing by-value FmtConfig API"
)]
pub fn format_source(text: &str, config: FmtConfig) -> Result<String, String> {
    format_with_range(text, &config, None)
}

pub(crate) fn format_with_range(
    text: &str,
    config: &FmtConfig,
    range_lines: Option<(u32, u32)>,
) -> Result<String, String> {
    let mut current = text.to_owned();
    for _ in 0..MAX_PASSES {
        let formatted = format_pass(&current, config, range_lines)?;
        if formatted == current {
            return Ok(current);
        }
        current = formatted;
    }
    Err(String::from("1:1: the formatted text does not settle"))
}

fn format_pass(
    text: &str,
    config: &FmtConfig,
    range_lines: Option<(u32, u32)>,
) -> Result<String, String> {
    let source = normalize_line_ends(text);
    let (parsed, trivia) =
        parser::parse_with_trivia(&source, 0).map_err(|diag| parser::format_diagnostic(&diag))?;
    let settings = config.settings();
    let mut ctx = PrintContext::new(&source, &parsed.file.arena, &trivia, settings);
    if let Some((start_line, end_line)) = range_lines {
        ctx = ctx.with_range(start_line, end_line);
    }
    let printer = Printer::new(&ctx);
    let formatted = doc::with_pooled_arena(|docs| {
        let document = print_file(docs, &printer, &parsed.file, config);
        doc::print_arena(docs, document, settings.options)
    });
    find_lost_comment(&trivia, &formatted, config.sort_imports.enable)?;
    Ok(formatted)
}

pub(crate) fn normalize_line_ends(text: &str) -> String {
    if !text.contains("\r\n") {
        return text.to_owned();
    }
    let Ok(tokens) = lexer::lex(text) else {
        return text.replace("\r\n", "\n");
    };
    let mut builder = String::with_capacity(text.len());
    let mut copied = 0_usize;
    for token in tokens {
        if !matches!(
            token.kind,
            TokenKind::TokString | TokenKind::TokChar | TokenKind::TokTemplate
        ) {
            continue;
        }
        if token.start > copied {
            builder.push_str(&text[copied..token.start].replace("\r\n", "\n"));
        }
        builder.push_str(&text[token.start..token.end]);
        copied = token.end;
    }
    builder.push_str(&text[copied..].replace("\r\n", "\n"));
    builder
}

pub(crate) fn find_lost_comment(
    trivia: &Trivia,
    formatted: &str,
    allow_reorder: bool,
) -> Result<(), String> {
    let (_, after) = parser::parse_with_trivia(formatted, 0).map_err(|diag| {
        format!(
            "1:1: the formatted text does not parse: {}",
            parser::format_diagnostic(&diag)
        )
    })?;
    if !allow_reorder {
        for (index, comment) in trivia.comments.iter().enumerate() {
            let matches = after
                .comments
                .get(index)
                .is_some_and(|next| is_same_comment(&comment.text, &next.text));
            if !matches {
                return Err(format!(
                    "{}:{}: comment not printed: {}",
                    comment.pos.line, comment.pos.column, comment.text
                ));
            }
        }
        if after.comments.len() > trivia.comments.len() {
            return Err(String::from("1:1: a comment was printed twice"));
        }
        return Ok(());
    }
    let mut after_texts: Vec<&str> = after.comments.iter().map(|c| c.text.trim()).collect();
    for comment in &trivia.comments {
        let want = comment.text.trim();
        let Some(pos) = after_texts.iter().position(|&next| next == want) else {
            return Err(format!(
                "{}:{}: comment not printed: {}",
                comment.pos.line, comment.pos.column, comment.text
            ));
        };
        after_texts.swap_remove(pos);
    }
    if !after_texts.is_empty() {
        return Err(String::from("1:1: a comment was printed twice"));
    }
    Ok(())
}

fn is_same_comment(before: &str, after: &str) -> bool {
    before.trim() == after.trim()
}

// Helpers

fn quote_string(value: &str) -> String {
    let escaped = lexer::escape_text(value);
    if !escaped.contains('"') {
        return format!("\"{escaped}\"");
    }
    format!("\"{}\"", escaped.replace('"', "\\\""))
}

fn print_assigned(
    docs: &mut DocArena,
    printer: &Printer<'_>,
    assign_operator: &str,
    value: &Expr,
) -> DocId {
    let ast = printer.ctx.ast;
    let mut active = printer.clone();
    let mut inlines = Vec::new();
    let mut suffixes = Vec::new();
    let mut current = value;
    loop {
        let hoisted = active.hoist_trailing_comments(docs, TriviaKey::id(current.id()));
        active = hoisted.printer;
        if hoisted.count > 0 {
            inlines.push(hoisted.inline);
            suffixes.push(hoisted.suffix);
        }
        if let Expr::BinaryExpr { right, .. } = current {
            current = &ast[*right];
        } else {
            break;
        }
    }
    inlines.reverse();
    suffixes.reverse();
    let mut ending = inlines;
    ending.extend(suffixes);
    let ending_doc = docs.concat(ending);
    let document = exprs::print_expression(docs, &active, value);
    let can_break = matches!(value, Expr::BinaryExpr { .. } | Expr::IsExpr { .. })
        || printer.has_leading(TriviaKey::id(value.id()));
    if can_break {
        let chain = if exprs::ends_with_block(&active, value) {
            exprs::print_level_chain(docs, &active, value)
        } else {
            document
        };
        let op_doc = docs.text(format!(" {assign_operator}"));
        let broken = docs.concat([DocId::LINE, chain]);
        let indented = docs.indent(broken);
        let grp_inner = docs.concat([op_doc, indented]);
        let grp = docs.group(grp_inner);
        return docs.concat([grp, ending_doc]);
    }
    let op_doc = docs.text(format!(" {assign_operator} "));
    docs.concat([op_doc, document, ending_doc])
}

pub(crate) fn comma_line(docs: &mut DocArena) -> DocId {
    let comma = docs.static_text(",");
    docs.concat([comma, DocId::LINE])
}

fn print_list(
    docs: &mut DocArena,
    printer: &Printer<'_>,
    open: &'static str,
    close: &'static str,
    items: Vec<DocId>,
    has_trailing_comma: bool,
) -> DocId {
    if items.is_empty() {
        return docs.text(format!("{open}{close}"));
    }
    let last_comma = if has_trailing_comma {
        printer.trailing_comma(docs)
    } else {
        DocId::EMPTY
    };
    let sep = comma_line(docs);
    let joined = docs.join(sep, items);
    let body_inner = docs.concat([DocId::SOFT_LINE, joined]);
    let indented = docs.indent(body_inner);
    let open_id = docs.static_text(open);
    let close_id = docs.static_text(close);
    let all = docs.concat([open_id, indented, last_comma, DocId::SOFT_LINE, close_id]);
    docs.group(all)
}

fn join_items(
    docs: &mut DocArena,
    printer: &Printer<'_>,
    keys: &[TriviaKey],
    documents: Vec<DocId>,
) -> DocId {
    let mut parts = Vec::with_capacity(documents.len() * 3);
    for (index, doc_item) in documents.into_iter().enumerate() {
        if index > 0 {
            parts.push(DocId::HARD_LINE);
            if printer.has_blank_before(keys[index]) {
                parts.push(DocId::HARD_LINE);
            }
        }
        parts.push(doc_item);
    }
    docs.concat(parts)
}

fn print_braces(
    docs: &mut DocArena,
    printer: &Printer<'_>,
    anchor: TriviaKey,
    keys: &[TriviaKey],
    documents: Vec<DocId>,
) -> DocId {
    let body = if documents.is_empty() {
        if !printer.has_dangling(anchor) {
            return docs.static_text("{}");
        }
        printer.print_dangling(docs, anchor)
    } else {
        join_items(docs, printer, keys, documents)
    };
    let open = docs.static_text("{");
    let inner = docs.concat([DocId::OPEN_LINE, body]);
    let indented = docs.indent(inner);
    let close = docs.static_text("}");
    docs.concat([open, indented, DocId::HARD_LINE, close])
}

// Files and imports

fn decl_start_offset_and_line(printer: &Printer<'_>, declaration: &Decl) -> (usize, i32) {
    if let Decl::Func(func) = declaration
        && let Some(first_attr) = func.attributes.first()
    {
        return (printer.offset(first_attr.pos), first_attr.pos.line);
    }
    let start_offset = printer::get_header_start(printer, printer.offset(declaration.pos()));
    let start_line = printer
        .ctx
        .line_index
        .offset_to_pos(printer.ctx.source, start_offset)
        .line;
    (start_offset, start_line)
}

fn print_file(
    docs: &mut DocArena,
    printer: &Printer<'_>,
    file: &File,
    config: &FmtConfig,
) -> DocId {
    let (imports_doc, has_imports) =
        imports::print_imports_section(docs, printer, &file.imports, config);
    let mut keys = Vec::new();
    let mut documents = Vec::new();
    let mut index = 0_usize;
    let count = file.declarations.len();
    while index < count {
        let declaration = &file.declarations[index];
        if let Decl::Func(func_decl) = declaration
            && let Some(ref block) = func_decl.extern_block
        {
            let mut members = Vec::new();
            while index < count && is_member_of(&file.declarations[index], block) {
                if let Decl::Func(member) = &file.declarations[index] {
                    members.push(member);
                }
                index += 1;
            }
            let block_key = TriviaKey::pos(b'x', block.pos);
            let start_pos = block.attributes.first().map_or(block.pos, |a| a.pos);
            let block_doc = printer
                .preserved_span_doc(docs, block_key, printer.offset(start_pos), start_pos.line)
                .unwrap_or_else(|| {
                    let body = print_extern_block(docs, printer, block, &members);
                    printer.with_comments(docs, block_key, body)
                });
            documents.push(block_doc);
            keys.push(block_key);
            continue;
        }
        let key = TriviaKey::pos(b'd', declaration.pos());
        let (start_offset, start_line) = decl_start_offset_and_line(printer, declaration);
        let decl_doc = printer
            .preserved_span_doc(docs, key, start_offset, start_line)
            .unwrap_or_else(|| {
                let body = print_declaration(docs, printer, declaration);
                printer.with_comments(docs, key, body)
            });
        documents.push(decl_doc);
        keys.push(key);
        index += 1;
    }
    if !has_imports && documents.is_empty() {
        if printer.has_dangling(TriviaKey::FILE) {
            let dangling = printer.print_dangling(docs, TriviaKey::FILE);
            return docs.concat([dangling, DocId::HARD_LINE]);
        }
        return DocId::EMPTY;
    }
    let mut parts = Vec::new();
    if has_imports {
        parts.push(imports_doc);
    }
    if !documents.is_empty() {
        if has_imports {
            parts.push(DocId::HARD_LINE);
            if printer.has_blank_before(keys[0]) {
                parts.push(DocId::HARD_LINE);
            }
        }
        parts.push(join_items(docs, printer, &keys, documents));
    }
    parts.push(DocId::HARD_LINE);
    docs.concat(parts)
}

fn is_member_of(declaration: &Decl, block: &ExternBlock) -> bool {
    if let Decl::Func(func_decl) = declaration
        && let Some(ref found) = func_decl.extern_block
    {
        return found.pos == block.pos;
    }
    false
}

fn print_extern_block(
    docs: &mut DocArena,
    printer: &Printer<'_>,
    block: &ExternBlock,
    members: &[&Arc<FuncDecl>],
) -> DocId {
    let mut lines = Vec::with_capacity(block.attributes.len());
    for attribute in &block.attributes {
        lines.push(print_attribute(docs, printer, attribute, true));
    }
    let lib_key_k = TriviaKey::pos(b'k', block.library_pos);
    let lib_key_l = TriviaKey::pos(b'l', block.library_pos);
    let joined = if printer.has_trailing(lib_key_k) && printer.has_leading(lib_key_l) {
        printer.adopt_trailing_comments(lib_key_k, lib_key_l, 0, Placement::Leading)
    } else {
        printer.clone()
    };
    let mut keys = Vec::with_capacity(members.len());
    let mut documents = Vec::with_capacity(members.len());
    for member in members {
        let key = TriviaKey::pos(b'd', member.pos);
        let own_attributes: Vec<&Attribute> = member
            .attributes
            .iter()
            .filter(|attr| !has_block_attribute(block, attr))
            .collect();
        let attr_doc = print_attribute_slice(docs, printer, &own_attributes);
        let fn_doc = print_function_with_header(docs, printer, member, true);
        let member_doc = docs.concat([attr_doc, fn_doc]);
        documents.push(printer.with_comments(docs, key, member_doc));
        keys.push(key);
    }
    let lines_doc = docs.concat(lines);
    let body_raw = print_braces(
        docs,
        printer,
        TriviaKey::pos(b'x', block.pos),
        &keys,
        documents,
    );
    let body_doc = printer.with_comments(docs, TriviaKey::pos(b'r', block.end), body_raw);
    let extern_kw = docs.static_text("extern ");
    let space1 = docs.static_text(" ");
    let from_kw = docs.static_text("from");
    let from_doc = joined.with_comments(docs, lib_key_k, from_kw);
    let space2 = docs.static_text(" ");
    let lib_text = docs.text(quote_string(&block.library));
    let lib_doc = joined
        .move_line_comments_to_trailing(lib_key_l)
        .with_comments(docs, lib_key_l, lib_text);
    docs.concat([
        lines_doc, extern_kw, body_doc, space1, from_doc, space2, lib_doc,
    ])
}

fn has_block_attribute(block: &ExternBlock, attribute: &Attribute) -> bool {
    block
        .attributes
        .iter()
        .any(|block_attr| block_attr.pos == attribute.pos)
}

pub(crate) fn print_import_decl(
    docs: &mut DocArena,
    printer: &Printer<'_>,
    import_decl: &ImportDecl,
) -> DocId {
    let path = quote_string(&import_decl.path);
    let import_key = TriviaKey::pos(b'i', import_decl.pos);
    if !import_decl.alias.is_empty() {
        if printer.has_line_comment_before_last(import_key)
            || (printer.has_trailing(import_key) && printer.has_dangling_line_comment(import_key))
        {
            let dangling = printer.print_dangling(docs, import_key);
            let stmt = docs.text(format!("import * as {} from {path}", import_decl.alias));
            return docs.concat([dangling, DocId::HARD_LINE, stmt]);
        }
        let head = docs.text(format!("import * as {}", import_decl.alias));
        let beside = printer.print_dangling_beside(docs, import_key);
        let tail = docs.text(format!(" from {path}"));
        return docs.concat([head, beside, tail]);
    }
    if import_decl.names.is_empty() && !printer.has_dangling(import_key) {
        return docs.text(format!("import {{}} from {path}"));
    }
    let names: Vec<DocId> = import_decl
        .names
        .iter()
        .map(|import_name| {
            if import_name.local == import_name.name {
                docs.text(import_name.name.as_str().to_owned())
            } else {
                docs.text(format!("{} as {}", import_name.name, import_name.local))
            }
        })
        .collect();
    let mut inside = vec![DocId::LINE];
    if printer.has_dangling(import_key) {
        inside.push(printer.print_dangling(docs, import_key));
        if !names.is_empty() {
            inside.push(DocId::HARD_LINE);
        }
    }
    let has_names = !names.is_empty();
    let sep = comma_line(docs);
    inside.push(docs.join(sep, names));
    let last_comma = if has_names {
        printer.trailing_comma(docs)
    } else {
        DocId::EMPTY
    };
    let open = docs.static_text("import {");
    let inside_doc = docs.concat(inside);
    let indented = docs.indent(inside_doc);
    let close = docs.text(format!("}} from {path}"));
    let all = docs.concat([open, indented, last_comma, DocId::LINE, close]);
    docs.group(all)
}

// Declarations

fn print_declaration(docs: &mut DocArena, printer: &Printer<'_>, declaration: &Decl) -> DocId {
    match declaration {
        Decl::Func(inner) => {
            let attrs = print_attributes(docs, printer, inner);
            let func = print_function_with_header(docs, printer, inner, false);
            docs.concat([attrs, func])
        }
        Decl::Const(inner) => print_const(docs, printer, inner),
        Decl::Struct(inner) => print_struct(docs, printer, inner),
        Decl::Enum(inner) => print_enum(docs, printer, inner),
        Decl::Distinct(inner) => print_distinct(docs, printer, inner),
        Decl::Alias(inner) => print_alias(docs, printer, inner),
        Decl::Test(inner) => print_test(docs, printer, inner),
        Decl::Trait(inner) => print_trait(docs, printer, inner),
        Decl::Impl(inner) => print_impl(docs, printer, inner),
    }
}

fn print_test(docs: &mut DocArena, printer: &Printer<'_>, declaration: &TestDecl) -> DocId {
    let header = printer.take_header_comments(docs, declaration.pos, &["test"]);
    let head = docs.text(format!("test {} ", quote_string(&declaration.name)));
    let body = print_block(docs, &header.printer, &declaration.body);
    docs.concat([header.document, head, body])
}

fn print_function_with_header(
    docs: &mut DocArena,
    printer: &Printer<'_>,
    declaration: &FuncDecl,
    skip_effects: bool,
) -> DocId {
    let header =
        printer.take_header_comments(docs, declaration.pos, &["export", "async", "function"]);
    let inner = if declaration.parameters.is_empty() {
        header.printer.move_empty_parentheses_comments(
            header.name_offset,
            TriviaKey::pos(b'd', declaration.pos),
        )
    } else {
        header.printer
    };
    let func = print_function(docs, &inner, declaration, skip_effects);
    docs.concat([header.document, func])
}

fn print_attributes(docs: &mut DocArena, printer: &Printer<'_>, declaration: &FuncDecl) -> DocId {
    let mut lines = Vec::with_capacity(declaration.attributes.len());
    for attribute in &declaration.attributes {
        lines.push(print_attribute(docs, printer, attribute, false));
    }
    docs.concat(lines)
}

fn print_attribute_slice(
    docs: &mut DocArena,
    printer: &Printer<'_>,
    attributes: &[&Attribute],
) -> DocId {
    let mut lines = Vec::with_capacity(attributes.len());
    for attribute in attributes {
        lines.push(print_attribute(docs, printer, attribute, false));
    }
    docs.concat(lines)
}

fn print_attribute(
    docs: &mut DocArena,
    printer: &Printer<'_>,
    attribute: &Attribute,
    keep_trailing: bool,
) -> DocId {
    let anchor = TriviaKey::pos(b'@', attribute.pos);
    let active = if keep_trailing && printer.has_dangling(anchor) {
        printer.move_trailing_to_dangling(anchor)
    } else {
        printer.clone()
    };
    let mut written = format!("@{}", attribute.name);
    if attribute.has_parentheses {
        let names: Vec<String> = attribute
            .arguments
            .iter()
            .map(|argument| {
                argument.text.as_ref().map_or_else(
                    || {
                        format!(
                            "{} = {}.{}",
                            argument.name, argument.type_name, argument.variant
                        )
                    },
                    |t| quote_string(t),
                )
            })
            .collect();
        written = format!("{written}({})", names.join(", "));
    }
    let written_doc = docs.text(written);
    let mut parts = if keep_trailing {
        vec![active.with_comments(docs, anchor, written_doc)]
    } else {
        vec![written_doc]
    };
    if active.has_dangling(anchor) {
        if is_first_dangling_on_own_line(&active, anchor) {
            parts.push(DocId::HARD_LINE);
        } else {
            parts.push(docs.static_text(" "));
        }
        parts.push(active.print_dangling(docs, anchor));
    }
    parts.push(DocId::HARD_LINE);
    docs.concat(parts)
}

fn is_first_dangling_on_own_line(printer: &Printer<'_>, anchor: TriviaKey) -> bool {
    printer
        .get_attached(anchor)
        .iter()
        .find(|attached| attached.placement == Placement::Dangling)
        .is_some_and(|attached| printer.ctx.trivia.comments[attached.comment].own_line)
}

const fn get_export_prefix(exported: bool) -> &'static str {
    if exported { "export " } else { "" }
}

fn print_type_list(docs: &mut DocArena, printer: &Printer<'_>, types: &[TypeExpr]) -> DocId {
    let documents: Vec<DocId> = types
        .iter()
        .map(|ty| exprs::print_type(docs, printer, ty))
        .collect();
    let sep = docs.static_text(", ");
    docs.join(sep, documents)
}

fn print_trait_lists(
    docs: &mut DocArena,
    printer: &Printer<'_>,
    implementations: &[TypeExpr],
    derived: &[TypeExpr],
) -> DocId {
    let mut parts = Vec::new();
    if !implementations.is_empty() {
        parts.push(docs.static_text(" implements "));
        parts.push(print_type_list(docs, printer, implementations));
    }
    if !derived.is_empty() {
        parts.push(docs.static_text(" derives "));
        parts.push(print_type_list(docs, printer, derived));
    }
    docs.concat(parts)
}

fn print_type_parameters(
    docs: &mut DocArena,
    names: &[SmolStr],
    bounds: &[Vec<TypeExpr>],
    effects: &[SmolStr],
    constants: &[SmolStr],
) -> DocId {
    let mut items = Vec::with_capacity(names.len() + effects.len());
    for (index, name) in names.iter().enumerate() {
        let mut item = if constants.iter().any(|c| c == name) {
            format!("const {name}: int")
        } else {
            name.as_str().to_owned()
        };
        if let Some(bound_list) = bounds.get(index)
            && !bound_list.is_empty()
        {
            let bound_names: Vec<&str> = bound_list.iter().map(|b| b.name.as_str()).collect();
            item = format!("{item}: {}", bound_names.join(" & "));
        }
        items.push(docs.text(item));
    }
    for effect in effects {
        items.push(docs.text(format!("effect {effect}")));
    }
    if items.is_empty() {
        return DocId::EMPTY;
    }
    let sep = docs.static_text(", ");
    let joined = docs.join(sep, items);
    docs.wrap("<", joined, ">")
}

fn print_parameter(docs: &mut DocArena, printer: &Printer<'_>, parameter: &Param) -> DocId {
    let mut parts = Vec::new();
    if parameter.is_mutable {
        parts.push(docs.static_text("mutable "));
    }
    if parameter.escaping {
        parts.push(docs.static_text("escaping "));
    }
    parts.push(docs.text(parameter.name.as_str().to_owned()));
    if let Some(ref ty) = parameter.ty {
        parts.push(docs.static_text(": "));
        parts.push(exprs::print_type(docs, printer, ty));
    }
    if let Some(value_id) = parameter.default {
        parts.push(docs.static_text(" = "));
        parts.push(exprs::print_expression(
            docs,
            printer,
            &printer.ctx.ast[value_id],
        ));
    }
    let inner = docs.concat(parts);
    printer.with_comments(docs, TriviaKey::id(parameter.id), inner)
}

fn print_parameter_list(
    docs: &mut DocArena,
    printer: &Printer<'_>,
    anchor: TriviaKey,
    parameters: Vec<DocId>,
) -> DocId {
    if parameters.is_empty() && printer.has_dangling(anchor) {
        let open = docs.static_text("(");
        let dangling = printer.print_dangling(docs, anchor);
        let inner = docs.concat([DocId::HARD_LINE, dangling]);
        let indented = docs.indent(inner);
        let close = docs.static_text(")");
        return docs.concat([open, indented, DocId::HARD_LINE, close]);
    }
    print_list(docs, printer, "(", ")", parameters, true)
}

fn print_function(
    docs: &mut DocArena,
    printer: &Printer<'_>,
    declaration: &FuncDecl,
    skip_effects: bool,
) -> DocId {
    let ast = printer.ctx.ast;
    let parameters: Vec<DocId> = declaration
        .parameters
        .iter()
        .map(|parameter| print_parameter(docs, printer, parameter))
        .collect();
    let mut parts = vec![
        docs.text(format!(
            "{}{}function{} {}",
            get_export_prefix(declaration.exported),
            if declaration.is_async { "async " } else { "" },
            if declaration.generator { "*" } else { "" },
            declaration.name
        )),
        print_type_parameters(
            docs,
            &declaration.type_parameters,
            &declaration.bounds,
            &declaration.effect_parameters,
            &declaration.constant_parameters,
        ),
        print_parameter_list(
            docs,
            printer,
            TriviaKey::pos(b'd', declaration.pos),
            parameters,
        ),
    ];
    if let Some(ref result) = declaration.result {
        parts.push(docs.static_text(": "));
        parts.push(exprs::print_type(docs, printer, result));
    }
    if !skip_effects && !declaration.effects.is_empty() {
        parts.push(printer.print_uses(docs, declaration.pos, &declaration.effects, true));
    }
    for &condition_id in &declaration.requires {
        let condition = &ast[condition_id];
        let key = TriviaKey::requires(condition.id());
        let kw = docs.static_text("requires ");
        let ret = print_returned(docs, printer, condition, true);
        let clause = docs.concat([kw, ret]);
        let commented = printer.with_comments(docs, key, clause);
        let line = docs.concat([DocId::HARD_LINE, commented]);
        parts.push(docs.indent(line));
    }
    for &pattern_id in &declaration.ensures {
        let pattern = &ast[pattern_id];
        let key = TriviaKey::ensures(pattern.id());
        let kw = docs.static_text("ensures ");
        let pat_doc = exprs::print_pattern(docs, printer, pattern);
        let clause = docs.concat([kw, pat_doc]);
        let commented = printer.with_comments(docs, key, clause);
        let line = docs.concat([DocId::HARD_LINE, commented]);
        parts.push(docs.indent(line));
    }
    if let Some(ref body) = declaration.body {
        let has_contracts = !declaration.requires.is_empty() || !declaration.ensures.is_empty();
        if has_contracts {
            parts.push(DocId::HARD_LINE);
        } else {
            parts.push(docs.static_text(" "));
        }
        let active = if has_contracts {
            printer.clone()
        } else {
            let taken = printer.take_leading_as_suffixes(docs, TriviaKey::pos(b'b', body.pos));
            parts.push(taken.document);
            taken.printer
        };
        parts.push(print_block(docs, &active, body));
    }
    docs.concat(parts)
}

fn print_const(docs: &mut DocArena, printer: &Printer<'_>, declaration: &ConstDecl) -> DocId {
    let mut parts = vec![docs.text(format!(
        "{}const {}",
        get_export_prefix(declaration.exported),
        declaration.name
    ))];
    if let Some(ref ty) = declaration.ty {
        parts.push(docs.static_text(": "));
        parts.push(exprs::print_type(docs, printer, ty));
    }
    parts.push(print_assigned(
        docs,
        printer,
        "=",
        &printer.ctx.ast[declaration.value],
    ));
    docs.concat(parts)
}

fn print_field(docs: &mut DocArena, printer: &Printer<'_>, field: &FieldDecl) -> DocId {
    let mut parts = vec![
        docs.text(format!("{}: ", field.name)),
        exprs::print_type(docs, printer, &field.ty),
    ];
    if let Some(value_id) = field.default {
        parts.push(docs.static_text(" = "));
        parts.push(exprs::print_expression(
            docs,
            printer,
            &printer.ctx.ast[value_id],
        ));
    }
    let inner = docs.concat(parts);
    printer.with_comments(docs, TriviaKey::pos(b'f', field.pos), inner)
}

fn print_struct(docs: &mut DocArena, printer: &Printer<'_>, declaration: &StructDecl) -> DocId {
    let opaque = if declaration.opaque { "opaque " } else { "" };
    let mut keys = Vec::with_capacity(declaration.fields.len());
    let mut fields = Vec::with_capacity(declaration.fields.len());
    for field in &declaration.fields {
        keys.push(TriviaKey::pos(b'f', field.pos));
        fields.push(print_field(docs, printer, field));
    }
    let head = docs.text(format!(
        "{}{opaque}struct {}",
        get_export_prefix(declaration.exported),
        declaration.name
    ));
    let tparams = print_type_parameters(
        docs,
        &declaration.type_parameters,
        &declaration.bounds,
        &[],
        &declaration.constant_parameters,
    );
    let traits = print_trait_lists(
        docs,
        printer,
        &declaration.implementations,
        &declaration.derived,
    );
    let space = docs.static_text(" ");
    let braces = print_braces(
        docs,
        printer,
        TriviaKey::pos(b'd', declaration.pos),
        &keys,
        fields,
    );
    docs.concat([head, tparams, traits, space, braces])
}

fn print_variant(docs: &mut DocArena, printer: &Printer<'_>, variant: &VariantDecl) -> DocId {
    let fields: Vec<DocId> = variant
        .fields
        .iter()
        .map(|field| print_field(docs, printer, field))
        .collect();
    let mut parts = vec![docs.text(variant.name.as_str().to_owned())];
    if !fields.is_empty() {
        parts.push(print_list(docs, printer, "(", ")", fields, true));
    }
    let inner = docs.concat(parts);
    printer.with_comments(docs, TriviaKey::pos(b'v', variant.pos), inner)
}

fn print_enum(docs: &mut DocArena, printer: &Printer<'_>, declaration: &EnumDecl) -> DocId {
    let mut keys = Vec::with_capacity(declaration.variants.len());
    let mut variants = Vec::with_capacity(declaration.variants.len());
    for variant in &declaration.variants {
        keys.push(TriviaKey::pos(b'v', variant.pos));
        variants.push(print_variant(docs, printer, variant));
    }
    let head = docs.text(format!(
        "{}enum {}",
        get_export_prefix(declaration.exported),
        declaration.name
    ));
    let tparams = print_type_parameters(
        docs,
        &declaration.type_parameters,
        &declaration.bounds,
        &[],
        &[],
    );
    let traits = print_trait_lists(
        docs,
        printer,
        &declaration.implementations,
        &declaration.derived,
    );
    let space = docs.static_text(" ");
    let braces = print_braces(
        docs,
        printer,
        TriviaKey::pos(b'd', declaration.pos),
        &keys,
        variants,
    );
    docs.concat([head, tparams, traits, space, braces])
}

fn print_distinct(docs: &mut DocArena, printer: &Printer<'_>, declaration: &DistinctDecl) -> DocId {
    let opaque = if declaration.opaque { "opaque " } else { "" };
    let head = docs.text(format!(
        "{}{opaque}distinct type {} = ",
        get_export_prefix(declaration.exported),
        declaration.name
    ));
    let base = exprs::print_type(docs, printer, &declaration.base);
    let traits = print_trait_lists(
        docs,
        printer,
        &declaration.implementations,
        &declaration.derived,
    );
    let refinement = print_refinement(docs, printer, declaration);
    docs.concat([head, base, traits, refinement])
}

fn print_refinement(
    docs: &mut DocArena,
    printer: &Printer<'_>,
    declaration: &DistinctDecl,
) -> DocId {
    let ast = printer.ctx.ast;
    let Some(&first_id) = declaration.refinement.first() else {
        return DocId::EMPTY;
    };
    let mut items = Vec::with_capacity(declaration.refinement.len() * 2);
    for (index, &pat_id) in declaration.refinement.iter().enumerate() {
        if index > 0 {
            items.push(docs.static_text(" && "));
        }
        items.push(exprs::print_pattern(docs, printer, &ast[pat_id]));
    }
    let first = &ast[first_id];
    let key = TriviaKey::ensures(first.id());
    let kw = docs.static_text("requires ");
    let joined = docs.concat(items);
    let req_doc = docs.concat([kw, joined]);
    let list = printer.with_comments(docs, key, req_doc);
    if first.pos().line > declaration.pos.line {
        let line = docs.concat([DocId::HARD_LINE, list]);
        docs.indent(line)
    } else {
        let space = docs.static_text(" ");
        docs.concat([space, list])
    }
}

fn print_alias(docs: &mut DocArena, printer: &Printer<'_>, declaration: &AliasDecl) -> DocId {
    let head = docs.text(format!(
        "{}type {}",
        get_export_prefix(declaration.exported),
        declaration.name
    ));
    let tparams = print_type_parameters(docs, &declaration.type_parameters, &[], &[], &[]);
    let eq = docs.static_text(" = ");
    let body = exprs::print_type(docs, printer, &declaration.body);
    docs.concat([head, tparams, eq, body])
}

fn print_members(
    docs: &mut DocArena,
    printer: &Printer<'_>,
    anchor: TriviaKey,
    functions: &[Arc<FuncDecl>],
) -> DocId {
    let mut keys = Vec::with_capacity(functions.len());
    let mut documents = Vec::with_capacity(functions.len());
    for member in functions {
        let key = TriviaKey::pos(b'd', member.pos);
        let attrs = print_attributes(docs, printer, member);
        let func = print_function_with_header(docs, printer, member, false);
        let member_doc = docs.concat([attrs, func]);
        documents.push(printer.with_comments(docs, key, member_doc));
        keys.push(key);
    }
    print_braces(docs, printer, anchor, &keys, documents)
}

fn print_trait(docs: &mut DocArena, printer: &Printer<'_>, declaration: &TraitDecl) -> DocId {
    let head = docs.text(format!(
        "{}trait {} ",
        get_export_prefix(declaration.exported),
        declaration.name
    ));
    let members = print_members(
        docs,
        printer,
        TriviaKey::pos(b'd', declaration.pos),
        &declaration.functions,
    );
    docs.concat([head, members])
}

fn print_impl(docs: &mut DocArena, printer: &Printer<'_>, declaration: &ImplDecl) -> DocId {
    let kw = docs.static_text("implement ");
    let trait_ty = exprs::print_type(docs, printer, &declaration.trait_type);
    let for_kw = docs.static_text(" for ");
    let target_ty = exprs::print_type(docs, printer, &declaration.ty);
    let space = docs.static_text(" ");
    let members = print_members(
        docs,
        printer,
        TriviaKey::pos(b'd', declaration.pos),
        &declaration.functions,
    );
    docs.concat([kw, trait_ty, for_kw, target_ty, space, members])
}

// Blocks and statements

#[must_use]
pub(crate) fn print_block(docs: &mut DocArena, printer: &Printer<'_>, block: &Block) -> DocId {
    stacker::maybe_grow(64 * 1024, 1024 * 1024, || {
        let stmts_doc = print_block_statements(docs, printer, block.pos, &block.statements);
        printer.with_comments(docs, TriviaKey::pos(b'b', block.pos), stmts_doc)
    })
}

fn print_block_statement(docs: &mut DocArena, printer: &Printer<'_>, block: &Block) -> DocId {
    let block_doc = print_block(docs, printer, block);
    if block.is_unsafe {
        let unsafe_kw = docs.static_text("unsafe ");
        docs.concat([unsafe_kw, block_doc])
    } else {
        block_doc
    }
}

fn print_block_statements(
    docs: &mut DocArena,
    printer: &Printer<'_>,
    pos: Pos,
    statement_ids: &[StmtId],
) -> DocId {
    let ast = printer.ctx.ast;
    let mut keys = Vec::with_capacity(statement_ids.len());
    let mut documents = Vec::with_capacity(statement_ids.len());
    for &stmt_id in statement_ids {
        let statement = &ast[stmt_id];
        keys.push(TriviaKey::pos(b's', statement.pos()));
        documents.push(print_statement(docs, printer, statement));
    }
    print_braces(docs, printer, TriviaKey::pos(b'b', pos), &keys, documents)
}

fn print_condition(docs: &mut DocArena, printer: &Printer<'_>, condition: &Expr) -> DocId {
    let expr_doc = exprs::print_expression(docs, printer, condition);
    let inner = docs.concat([DocId::SOFT_LINE, expr_doc]);
    let indented = docs.indent(inner);
    let grp_inner = docs.concat([indented, DocId::SOFT_LINE]);
    let grp = docs.group(grp_inner);
    docs.wrap("(", grp, ")")
}

fn back_up_over_keyword(printer: &Printer<'_>, offset: usize, keyword: &str) -> Option<usize> {
    let idx = printer.skip_trivia_backward(offset);
    let bytes = printer.ctx.source.as_bytes();
    if idx >= keyword.len() && &printer.ctx.source[idx - keyword.len()..idx] == keyword {
        let kw_start = idx - keyword.len();
        if kw_start == 0 || !is_word_byte(bytes[kw_start - 1]) {
            return Some(kw_start);
        }
    }
    None
}

fn stmt_start_offset_and_line(printer: &Printer<'_>, statement: &Stmt) -> (usize, i32) {
    let ast = printer.ctx.ast;
    let start_offset = match statement {
        Stmt::ExprStmt { expression, .. } => printer.start_offset(&ast[*expression]),
        Stmt::BlockStmt(block) if block.is_unsafe => {
            let brace_offset = printer.offset(block.pos);
            back_up_over_keyword(printer, brace_offset, "unsafe").unwrap_or(brace_offset)
        }
        Stmt::IfStmt(data) if is_ternary_return(printer, statement) => {
            let mut before_cond =
                printer.skip_trivia_backward(printer.start_offset(&ast[data.condition]));
            let bytes = printer.ctx.source.as_bytes();
            while before_cond > 0 && bytes[before_cond - 1] == b'(' {
                before_cond = printer.skip_trivia_backward(before_cond - 1);
            }
            back_up_over_keyword(printer, before_cond, "return").unwrap_or(before_cond)
        }
        _ => printer.offset(statement.pos()),
    };
    let start_line = printer
        .ctx
        .line_index
        .offset_to_pos(printer.ctx.source, start_offset)
        .line;
    (start_offset, start_line)
}

fn print_statement(docs: &mut DocArena, printer: &Printer<'_>, statement: &Stmt) -> DocId {
    stacker::maybe_grow(64 * 1024, 1024 * 1024, || {
        let key = TriviaKey::pos(b's', statement.pos());
        let (start_offset, start_line) = stmt_start_offset_and_line(printer, statement);
        if let Some(raw) = printer.preserved_span_doc(docs, key, start_offset, start_line) {
            return raw;
        }
        let body = print_statement_body(docs, printer, statement);
        printer.with_comments(docs, key, body)
    })
}

fn print_statement_body(docs: &mut DocArena, printer: &Printer<'_>, statement: &Stmt) -> DocId {
    let ast = printer.ctx.ast;
    if is_ternary_return(printer, statement)
        && let Stmt::IfStmt(data) = statement
    {
        let condition = &ast[data.condition];
        if is_after_open_parenthesis(printer, printer.start_offset(condition)) {
            let kw = docs.static_text("return ");
            let chain = print_ternary_chain(docs, printer, statement);
            let bracketed = printer::print_bracketed(docs, "(", chain, ")");
            return docs.concat([kw, bracketed]);
        }
        let taken = take_ternary_comments(docs, printer, data.pos, condition);
        let kw = docs.static_text("return ");
        let chain = print_ternary_chain(docs, &taken.printer, statement);
        return docs.concat([taken.document, kw, chain]);
    }
    match statement {
        Stmt::BlockStmt(block) => print_block_statement(docs, printer, block),
        Stmt::VarStmt(data) => print_variable(
            docs,
            printer,
            data.is_mutable,
            &data.name,
            data.pattern.map(|id| &ast[id]),
            data.ty.as_ref(),
            &ast[data.value],
        ),
        Stmt::AssignStmt { target, value, .. } => {
            let lhs = exprs::print_expression(docs, printer, &ast[*target]);
            let rhs = print_assigned(docs, printer, "=", &ast[*value]);
            docs.concat([lhs, rhs])
        }
        Stmt::CompoundAssignStmt {
            target,
            operator,
            value,
            ..
        } => print_compound_assign(docs, printer, &ast[*target], operator, &ast[*value]),
        Stmt::ExprStmt { expression, .. } => {
            exprs::print_expression(docs, printer, &ast[*expression])
        }
        Stmt::ReturnStmt { value, .. } => print_return(docs, printer, value.map(|id| &ast[id])),
        Stmt::IfStmt(data) => print_if(
            docs,
            printer,
            &ast[data.condition],
            &data.then,
            data.or_else.map(|id| &ast[id]),
        ),
        Stmt::WhileStmt(data) => print_while(
            docs,
            printer,
            data.pos,
            &data.label,
            &ast[data.condition],
            &data.body,
        ),
        Stmt::CForStmt(data) => print_c_for(docs, printer, data),
        Stmt::ForStmt(data) => print_for(docs, printer, data),
        Stmt::YieldStmt(data) => print_yield(
            docs,
            printer,
            &ast[data.value],
            data.delegate,
            data.binding.as_ref(),
        ),
        Stmt::BreakStmt { pos, label } => print_jump(docs, printer, *pos, "break", label),
        Stmt::ContinueStmt { pos, label } => print_jump(docs, printer, *pos, "continue", label),
    }
}

fn print_jump(
    docs: &mut DocArena,
    printer: &Printer<'_>,
    pos: Pos,
    keyword: &str,
    label: &str,
) -> DocId {
    let text = if label.is_empty() {
        keyword.to_owned()
    } else {
        format!("{keyword} {label}")
    };
    let mut parts = vec![docs.text(text)];
    for item in printer.get_attached(TriviaKey::pos(b's', pos)) {
        if item.placement != Placement::Dangling {
            continue;
        }
        let comment = &printer.ctx.trivia.comments[item.comment];
        let space = docs.static_text(" ");
        let body = docs.text(comment.text.trim().to_owned());
        let suffix_inner = docs.concat([space, body]);
        parts.push(docs.line_suffix(suffix_inner));
        if comment.kind != CommentKind::Block {
            parts.push(DocId::BREAK_PARENT);
        }
    }
    docs.concat(parts)
}

fn print_variable(
    docs: &mut DocArena,
    printer: &Printer<'_>,
    is_mutable: bool,
    name: &str,
    pattern: Option<&Pattern>,
    ty: Option<&TypeExpr>,
    value: &Expr,
) -> DocId {
    let keyword = if is_mutable { "let " } else { "const " };
    let mut parts = vec![docs.static_text(keyword)];
    if let Some(inner) = pattern {
        parts.push(exprs::print_pattern(docs, printer, inner));
    } else {
        parts.push(docs.text(name.to_owned()));
    }
    if let Some(declared) = ty {
        parts.push(docs.static_text(": "));
        parts.push(exprs::print_type(docs, printer, declared));
    }
    parts.push(print_assigned(docs, printer, "=", value));
    docs.concat(parts)
}

fn print_yield(
    docs: &mut DocArena,
    printer: &Printer<'_>,
    value: &Expr,
    delegate: bool,
    binding: Option<&YieldBinding>,
) -> DocId {
    if let Some(bound) = binding {
        let decl = if bound.is_mutable { "let " } else { "const " };
        let head = docs.text(format!("{decl}{} = yield ", bound.name));
        let val_doc = print_returned(docs, printer, value, false);
        return docs.concat([head, val_doc]);
    }
    let keyword = docs.static_text(if delegate { "yield* " } else { "yield " });
    let val_doc = print_returned(docs, printer, value, false);
    docs.concat([keyword, val_doc])
}

fn print_compound_assign(
    docs: &mut DocArena,
    printer: &Printer<'_>,
    target: &Expr,
    operator: &str,
    value: &Expr,
) -> DocId {
    let target_doc = exprs::print_expression(docs, printer, target);
    if operator == "++" || operator == "--" {
        let op_doc = docs.text(operator.to_owned());
        return docs.concat([target_doc, op_doc]);
    }
    let assigned = print_assigned(docs, printer, operator, value);
    docs.concat([target_doc, assigned])
}

fn print_returned(
    docs: &mut DocArena,
    printer: &Printer<'_>,
    value: &Expr,
    ends_on_newline: bool,
) -> DocId {
    let document = exprs::print_expression(docs, printer, value);
    if printer.has_comment_in_parens(value)
        || (ends_on_newline && printer.has_leading_line_comment(value))
    {
        return printer::print_bracketed(docs, "(", document, ")");
    }
    document
}

fn print_return(docs: &mut DocArena, printer: &Printer<'_>, value: Option<&Expr>) -> DocId {
    if let Some(returned) = value {
        let kw = docs.static_text("return ");
        let ret = print_returned(docs, printer, returned, true);
        docs.concat([kw, ret])
    } else {
        docs.static_text("return")
    }
}

fn print_if(
    docs: &mut DocArena,
    printer: &Printer<'_>,
    condition: &Expr,
    then_block: &Block,
    or_else: Option<&Stmt>,
) -> DocId {
    let ast = printer.ctx.ast;
    let mut parts = vec![
        docs.static_text("if "),
        print_condition(docs, printer, condition),
        docs.static_text(" "),
        print_block(docs, printer, then_block),
    ];
    let mut current_then_key = TriviaKey::pos(b'b', then_block.pos);
    let mut current_else = or_else;
    while let Some(branch) = current_else {
        let branch_key = match branch {
            Stmt::IfStmt(data) => TriviaKey::pos(b's', data.pos),
            Stmt::BlockStmt(else_block) => TriviaKey::pos(b'b', else_block.pos),
            _ => TriviaKey::pos(0, Pos::default()),
        };
        if printer.has_trailing(current_then_key) || printer.has_leading(branch_key) {
            parts.push(DocId::HARD_LINE);
        } else {
            parts.push(docs.static_text(" "));
        }
        if let Stmt::IfStmt(data) = branch
            && !is_ternary_return(printer, branch)
            && !printer.has_attached_comments(branch_key)
        {
            parts.push(docs.static_text("else if "));
            parts.push(print_condition(docs, printer, &ast[data.condition]));
            parts.push(docs.static_text(" "));
            parts.push(print_block(docs, printer, &data.then));
            current_then_key = TriviaKey::pos(b'b', data.then.pos);
            current_else = data.or_else.map(|id| &ast[id]);
            continue;
        }
        let branch_body = match branch {
            Stmt::IfStmt(_) => print_statement_body(docs, printer, branch),
            Stmt::BlockStmt(else_block) => {
                print_block_statements(docs, printer, else_block.pos, &else_block.statements)
            }
            _ => DocId::EMPTY,
        };
        let else_kw = docs.static_text("else ");
        let else_doc = docs.concat([else_kw, branch_body]);
        parts.push(printer.with_comments(docs, branch_key, else_doc));
        break;
    }
    docs.concat(parts)
}

fn find_keyword_offset(source: &str, start: usize) -> usize {
    let bytes = source.as_bytes();
    let mut index = start.min(bytes.len());
    while index < bytes.len() {
        if bytes[index] == b'/' && bytes.get(index + 1) == Some(&b'/') {
            while index < bytes.len() && bytes[index] != b'\n' {
                index += 1;
            }
        } else if bytes[index] == b'/' && bytes.get(index + 1) == Some(&b'*') {
            index += 2;
            while index < bytes.len()
                && !(bytes[index] == b'*' && bytes.get(index + 1) == Some(&b'/'))
            {
                index += 1;
            }
            index = (index + 2).min(bytes.len());
        } else if is_word_at(source, index, "for") || is_word_at(source, index, "while") {
            return index;
        } else {
            index += 1;
        }
    }
    bytes.len()
}

fn is_word_at(source: &str, index: usize, word: &str) -> bool {
    let bytes = source.as_bytes();
    let end = index + word.len();
    if end > bytes.len() || &bytes[index..end] != word.as_bytes() {
        return false;
    }
    let before_word = index > 0 && is_word_byte(bytes[index - 1]);
    let after_word = end < bytes.len() && is_word_byte(bytes[end]);
    !before_word && !after_word
}

const fn is_word_byte(byte: u8) -> bool {
    byte.is_ascii_alphanumeric() || byte == b'_'
}

struct LabelComments<'a> {
    prefix: DocId,
    printer: Printer<'a>,
}

fn take_label_comments<'a>(
    docs: &mut DocArena,
    printer: &Printer<'a>,
    pos: Pos,
    label: &str,
    anchors: &[TriviaKey],
) -> LabelComments<'a> {
    if label.is_empty() {
        return LabelComments {
            prefix: DocId::EMPTY,
            printer: printer.clone(),
        };
    }
    let mut active = printer.clone();
    let keyword_offset = find_keyword_offset(printer.ctx.source, printer.offset(pos) + label.len());
    let mut parts = vec![docs.text(format!("{label}: "))];
    for &anchor in anchors {
        let indexes = printer.leading_before(anchor, keyword_offset);
        if indexes.is_empty() {
            continue;
        }
        active = active.remove_comments(anchor, &indexes);
        for index in indexes {
            let comment = &printer.ctx.trivia.comments[index];
            parts.push(docs.text(comment.text.trim().to_owned()));
            if comment.kind == CommentKind::Block {
                parts.push(docs.static_text(" "));
            } else {
                parts.push(DocId::HARD_LINE);
            }
        }
    }
    LabelComments {
        prefix: docs.concat(parts),
        printer: active,
    }
}

fn print_while(
    docs: &mut DocArena,
    printer: &Printer<'_>,
    pos: Pos,
    label: &str,
    condition: &Expr,
    body: &Block,
) -> DocId {
    let anchors = [TriviaKey::id(condition.id())];
    let taken = take_label_comments(docs, printer, pos, label, &anchors);
    let kw = docs.static_text("while ");
    let cond = print_condition(docs, &taken.printer, condition);
    let space = docs.static_text(" ");
    let block = print_block(docs, &taken.printer, body);
    docs.concat([taken.prefix, kw, cond, space, block])
}

fn has_line_comment_between(printer: &Printer<'_>, start: Pos, end: Pos) -> bool {
    let start_offset = printer.offset(start);
    let end_offset = printer.offset(end);
    let starts = &printer.ctx.comment_starts;
    let first = starts.partition_point(|&s| s <= start_offset);
    for (idx, &offset) in starts.iter().enumerate().skip(first) {
        if offset >= end_offset {
            break;
        }
        if printer.ctx.trivia.comments[idx].kind != CommentKind::Block {
            return true;
        }
    }
    false
}

fn print_c_for(docs: &mut DocArena, printer: &Printer<'_>, data: &CForStmtData) -> DocId {
    let ast = printer.ctx.ast;
    let init = data.init.map(|id| &ast[id]);
    let condition = data.condition.map(|id| &ast[id]);
    let step = data.step.map(|id| &ast[id]);
    let body = &data.body;
    let taken = take_label_comments(docs, printer, data.pos, &data.label, &[]);
    let statement_key = TriviaKey::pos(b's', data.pos);
    let mut active = taken.printer;
    let all_empty = init.is_none() && condition.is_none() && step.is_none();
    if all_empty {
        active = active.move_leading_to_dangling(TriviaKey::pos(b'b', body.pos), statement_key);
    }
    let above = if active.has_dangling(statement_key) {
        let dangling = active.print_dangling(docs, statement_key);
        docs.concat([dangling, DocId::HARD_LINE])
    } else {
        DocId::EMPTY
    };
    if all_empty {
        let kw = docs.static_text("for (;;) ");
        let body_doc = print_block(docs, &active, body);
        return docs.concat([above, taken.prefix, kw, body_doc]);
    }
    let init_doc = init.map_or(DocId::EMPTY, |decl| {
        print_statement_body(docs, &active, decl)
    });
    let condition_doc = condition.map_or(DocId::EMPTY, |cond| {
        exprs::print_expression(docs, &active, cond)
    });
    let step_doc = step.map_or(DocId::EMPTY, |s| print_statement_body(docs, &active, s));
    let head_break = if has_line_comment_between(printer, data.pos, body.pos) {
        DocId::BREAK_PARENT
    } else {
        DocId::EMPTY
    };
    let semi1 = docs.static_text(";");
    let semi2 = docs.static_text(";");
    let clauses = docs.concat([
        DocId::SOFT_LINE,
        init_doc,
        semi1,
        DocId::LINE,
        condition_doc,
        semi2,
        DocId::LINE,
        step_doc,
    ]);
    let indented = docs.indent(clauses);
    let open = docs.static_text("for (");
    let close = docs.static_text(") ");
    let header_inner = docs.concat([head_break, open, indented, DocId::SOFT_LINE, close]);
    let header = docs.group(header_inner);
    let body_doc = print_block(docs, &active, body);
    docs.concat([above, taken.prefix, header, body_doc])
}

fn print_for(docs: &mut DocArena, printer: &Printer<'_>, data: &ForStmtData) -> DocId {
    let ast = printer.ctx.ast;
    let iterable = &ast[data.iterable];
    let body = &data.body;
    let reference = data.reference.as_ref();
    let mut keyword = String::from("const ");
    if let Some(marker) = reference {
        if marker.index_name.is_empty() {
            keyword = String::from("mutable ");
        } else {
            keyword = format!("const #[{}, mutable ", marker.index_name);
        }
    }
    let (declared_name, declared_pattern, body_start) = if data.name.starts_with("__for_")
        && let Some(&first_id) = body.statements.first()
        && let Stmt::VarStmt(var_data) = &ast[first_id]
        && let Expr::Ident {
            name: hidden_name, ..
        } = &ast[var_data.value]
        && hidden_name == &data.name
    {
        if var_data.is_mutable {
            keyword = String::from("let ");
        }
        (
            var_data.name.as_str(),
            var_data.pattern.map(|id| &ast[id]),
            1_usize,
        )
    } else {
        (data.name.as_str(), None, 0_usize)
    };

    let mut anchors = Vec::with_capacity(2);
    if let Some(head_pattern) = declared_pattern {
        anchors.push(TriviaKey::id(head_pattern.id()));
    }
    anchors.push(TriviaKey::id(iterable.id()));
    let taken = take_label_comments(docs, printer, data.pos, &data.label, &anchors);
    let active = &taken.printer;

    let head = if let Some(head_pattern) = declared_pattern {
        let kw = docs.text(keyword);
        let pat_doc = exprs::print_pattern(docs, active, head_pattern);
        docs.concat([kw, pat_doc])
    } else if let Some(marker) = reference
        && !marker.index_name.is_empty()
    {
        docs.text(format!("{keyword}{declared_name}]"))
    } else {
        docs.text(format!("{keyword}{declared_name}"))
    };

    let opening = if let Some(written) = data.await_pos {
        let for_kw = docs.static_text("for ");
        let await_kw = docs.static_text("await");
        let await_doc = active.with_comments(docs, TriviaKey::pos(b'k', written), await_kw);
        let space = docs.static_text(" ");
        let paren = docs.static_text("(");
        let paren_doc =
            active.with_comments(docs, TriviaKey::pos(FOR_AWAIT_PAREN_TAG, written), paren);
        docs.concat([for_kw, await_doc, space, paren_doc])
    } else {
        docs.static_text("for (")
    };

    let stmt_key = TriviaKey::pos(b's', data.pos);
    let above = if active.has_dangling(stmt_key) {
        let dangling = active.print_dangling(docs, stmt_key);
        docs.concat([dangling, DocId::HARD_LINE])
    } else {
        DocId::EMPTY
    };
    let iterable_doc = exprs::print_expression(docs, active, iterable);
    let stmts_doc = print_block_statements(docs, active, body.pos, &body.statements[body_start..]);
    let body_doc = active.with_comments(docs, TriviaKey::pos(b'b', body.pos), stmts_doc);
    let of_kw = docs.static_text(" of ");
    let close = docs.static_text(") ");
    if !active.has_trailing(TriviaKey::id(iterable.id())) {
        return docs.concat([
            above,
            taken.prefix,
            opening,
            head,
            of_kw,
            iterable_doc,
            close,
            body_doc,
        ]);
    }
    let indented_iter = docs.indent(iterable_doc);
    let header_inner = docs.concat([opening, head, of_kw, indented_iter, DocId::SOFT_LINE, close]);
    let header = docs.group(header_inner);
    docs.concat([above, taken.prefix, header, body_doc])
}

fn take_ternary_comments<'a>(
    docs: &mut DocArena,
    printer: &Printer<'a>,
    pos: Pos,
    condition: &Expr,
) -> HeaderComments<'a> {
    let Some(end_offset) = printer.end_offset(TriviaKey::pos(b's', pos)) else {
        return HeaderComments {
            printer: printer.clone(),
            document: DocId::EMPTY,
            name_offset: None,
        };
    };
    let start_offset = printer.skip_trivia_backward(printer.start_offset(condition));
    let first = printer
        .ctx
        .comment_starts
        .partition_point(|&s| s < start_offset);
    let mut taken = Vec::new();
    let mut has_line = false;
    for (index, &comment_start) in printer.ctx.comment_starts.iter().enumerate().skip(first) {
        if comment_start >= end_offset {
            break;
        }
        taken.push(index);
        if printer.ctx.trivia.comments[index].kind != CommentKind::Block {
            has_line = true;
        }
    }
    if !has_line {
        return HeaderComments {
            printer: printer.clone(),
            document: DocId::EMPTY,
            name_offset: None,
        };
    }
    let mut lines = Vec::with_capacity(taken.len() * 2);
    for &index in &taken {
        lines.push(docs.text(printer.ctx.trivia.comments[index].text.trim().to_owned()));
        lines.push(DocId::HARD_LINE);
    }
    HeaderComments {
        printer: printer.remove_comments_everywhere(&taken),
        document: docs.concat(lines),
        name_offset: None,
    }
}

fn is_ternary_return(printer: &Printer<'_>, statement: &Stmt) -> bool {
    let ast = printer.ctx.ast;
    if let Stmt::IfStmt(data) = statement
        && let Some(else_id) = data.or_else
        && let Stmt::BlockStmt(else_block) = &ast[else_id]
        && data.then.statements.len() == 1
        && else_block.statements.len() == 1
    {
        return printer.ctx.source.as_bytes().get(printer.offset(data.pos)) == Some(&b'?');
    }
    false
}

fn print_ternary_chain(docs: &mut DocArena, printer: &Printer<'_>, statement: &Stmt) -> DocId {
    let ast = printer.ctx.ast;
    let Stmt::IfStmt(data) = statement else {
        return DocId::EMPTY;
    };
    let Some(else_id) = data.or_else else {
        return DocId::EMPTY;
    };
    let Stmt::BlockStmt(else_block) = &ast[else_id] else {
        return DocId::EMPTY;
    };
    let cond_doc = exprs::print_expression(docs, printer, &ast[data.condition]);
    let q_doc = docs.static_text(" ? ");
    let then_doc = print_ternary_branch(docs, printer, &data.then);
    let c_doc = docs.static_text(" : ");
    let else_doc = print_ternary_branch(docs, printer, else_block);
    let chain = docs.concat([cond_doc, q_doc, then_doc, c_doc, else_doc]);
    printer.with_comments(docs, TriviaKey::pos(b'w', data.pos), chain)
}

fn print_ternary_branch(docs: &mut DocArena, printer: &Printer<'_>, block: &Block) -> DocId {
    let ast = printer.ctx.ast;
    let Some(&stmt_id) = block.statements.first() else {
        return DocId::EMPTY;
    };
    let statement = &ast[stmt_id];
    if let Stmt::ReturnStmt {
        value: Some(value_id),
        ..
    } = statement
    {
        return exprs::print_expression(docs, printer, &ast[*value_id]);
    }
    let chain = print_ternary_chain(docs, printer, statement);
    if is_after_open_parenthesis(printer, printer.offset(block.pos)) {
        return docs.wrap("(", chain, ")");
    }
    chain
}

fn is_after_open_parenthesis(printer: &Printer<'_>, offset: usize) -> bool {
    let index = printer.skip_trivia_backward(offset);
    index > 0 && printer.ctx.source.as_bytes()[index - 1] == b'('
}
