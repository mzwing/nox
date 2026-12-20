//! Expression, pattern and type printers, ported from `tools/fmtexprs.nra`

use nox_syntax::arena::{AstArena, ExprId, PatId};
use nox_syntax::ast::{
    self, Arg, Block, CallExprData, Expr, FieldPattern, MatchArm, NodeId, Param, Pattern, Pos,
    Stmt, StructLitData, TypeExpr,
};
use nox_syntax::lexer::{self, TokenKind};
use nox_syntax::trivia::{Placement, TriviaKey};

use crate::doc::{DocArena, DocId};
use crate::fmt;
use crate::printer::{self, Printer};

const BINARY_LEVELS: &[&[&str]] = &[
    &["||"],
    &["&&"],
    &["==", "!="],
    &["<", "<=", ">", ">="],
    &["|"],
    &["^"],
    &["&"],
    &["<<", ">>"],
    &["+", "-"],
    &["*", "/", "%"],
];

const IS_PRECEDENCE: usize = 3;
const UNARY_PRECEDENCE: usize = 11;
const PRIMARY_PRECEDENCE: usize = 12;

// Long unannotated chains print flat to avoid exceeding stack or line limits
const FLAT_CHAIN_LINKS: usize = 64;
const BROKEN_CHAIN_LINKS: usize = 1600;

fn drops_parentheses(printer: &Printer<'_>, expression: &Expr) -> bool {
    // Keep `<`/`>` parens so `f((a < b), c > (d))` does not parse as type arguments
    if let Expr::BinaryExpr { operator, .. } = expression
        && (operator == "<" || operator == ">")
    {
        return false;
    }
    !printer::is_conditional(expression) && printer.has_comment_in_parens(expression)
}

fn get_source_text<'a>(printer: &'a Printer<'a>, start: Pos, end: Pos) -> &'a str {
    let s = printer.offset(start);
    let e = printer.offset(end);
    if s < e && e <= printer.ctx.source.len() {
        &printer.ctx.source[s..e]
    } else {
        ""
    }
}

fn get_binary_precedence(operator: &str) -> usize {
    for (index, level) in BINARY_LEVELS.iter().enumerate() {
        if level.contains(&operator) {
            return index + 1;
        }
    }
    1
}

fn get_precedence(ast: &AstArena, expression: &Expr) -> usize {
    match expression {
        Expr::BinaryExpr { operator, .. } => get_binary_precedence(operator),
        Expr::IsExpr { .. } => IS_PRECEDENCE,
        Expr::UnaryExpr { .. } | Expr::AwaitExpr { .. } => UNARY_PRECEDENCE,
        Expr::AsyncExpr { body, .. } => get_precedence(ast, &ast[*body]),
        Expr::ArrowExpr { .. } => 0,
        Expr::BlockExpr { .. } => {
            if printer::is_conditional(expression) {
                0
            } else {
                PRIMARY_PRECEDENCE
            }
        }
        _ => PRIMARY_PRECEDENCE,
    }
}

fn print_with_minimum(
    docs: &mut DocArena,
    printer: &Printer<'_>,
    expression: &Expr,
    minimum: usize,
) -> DocId {
    let ast = printer.ctx.ast;
    let document = print_expression(docs, printer, expression);
    let dropped = drops_parentheses(printer, expression);
    if get_precedence(ast, expression) < minimum
        && (!printer.is_parenthesized(expression.id()) || dropped)
    {
        if let Expr::BlockExpr {
            id: conditional_id,
            block: conditional_block,
            ..
        } = expression
            && printer::is_conditional(expression)
        {
            let cond_doc = print_conditional(docs, printer, conditional_block, true, false);
            return printer.with_comments(docs, TriviaKey::id(*conditional_id), cond_doc);
        }
        if dropped {
            return printer::print_bracketed(docs, "(", document, ")");
        }
        return docs.wrap("(", document, ")");
    }
    document
}

fn get_returned_value<'a>(ast: &'a AstArena, block: &Block) -> Option<&'a Expr> {
    if let Some(&stmt_id) = block.statements.first()
        && let Stmt::ReturnStmt {
            value: Some(value_id),
            ..
        } = &ast[stmt_id]
    {
        Some(&ast[*value_id])
    } else {
        None
    }
}

fn print_element(docs: &mut DocArena, printer: &Printer<'_>, expression: &Expr) -> DocId {
    if let Expr::BlockExpr { id, block, .. } = expression
        && printer::is_conditional(expression)
        && !printer.is_parenthesized(*id)
    {
        let cond_doc = print_conditional(docs, printer, block, false, true);
        return printer.with_comments(docs, TriviaKey::id(*id), cond_doc);
    }
    print_expression(docs, printer, expression)
}

#[derive(Clone, Copy)]
struct ListStyle<'a> {
    open: &'static str,
    close: &'static str,
    blanks: &'a [bool],
    spaced: bool,
    trailing_comma: bool,
    force_break: bool,
}

impl ListStyle<'_> {
    const fn compact(open: &'static str, close: &'static str) -> Self {
        Self {
            open,
            close,
            blanks: &[],
            spaced: false,
            trailing_comma: true,
            force_break: false,
        }
    }

    const fn spaced(open: &'static str, close: &'static str) -> Self {
        Self {
            spaced: true,
            ..Self::compact(open, close)
        }
    }
}

fn print_list(
    docs: &mut DocArena,
    printer: &Printer<'_>,
    items: Vec<DocId>,
    style: ListStyle<'_>,
) -> DocId {
    if items.is_empty() {
        return docs.text(format!("{}{}", style.open, style.close));
    }
    let edge = if style.spaced {
        DocId::LINE
    } else {
        DocId::SOFT_LINE
    };
    let mut inner = vec![edge];
    let mut forced = style.force_break;
    for (index, item) in items.into_iter().enumerate() {
        if index > 0 {
            inner.push(docs.static_text(","));
            inner.push(DocId::LINE);
            if style.blanks.get(index).copied().unwrap_or(false) {
                inner.push(DocId::SOFT_LINE);
                forced = true;
            }
        }
        inner.push(item);
    }
    let inner_doc = docs.concat(inner);
    let mut parts = vec![docs.static_text(style.open), docs.indent(inner_doc)];
    if style.trailing_comma {
        let trailing = printer.trailing_comma(docs);
        if trailing != DocId::EMPTY {
            parts.push(trailing);
        }
    }
    parts.push(edge);
    parts.push(docs.static_text(style.close));
    if forced {
        parts.push(DocId::BREAK_PARENT);
    }
    let all = docs.concat(parts);
    docs.group(all)
}

fn print_type_arguments(
    docs: &mut DocArena,
    printer: &Printer<'_>,
    type_arguments: &[TypeExpr],
) -> DocId {
    let Some(last_type) = type_arguments.last() else {
        return DocId::EMPTY;
    };
    let last_key = TriviaKey::pos(b't', last_type.pos);
    let (active, after) = get_closing_bracket_end(printer, last_key).map_or_else(
        || (printer.clone(), DocId::EMPTY),
        |closing| {
            let hoisted =
                printer.hoist_trailing_comments_between(docs, last_key, Some(closing), usize::MAX);
            (
                hoisted.printer,
                docs.concat([hoisted.inline, hoisted.suffix]),
            )
        },
    );
    let mut parts = vec![docs.static_text("<")];
    for (index, arg) in type_arguments.iter().enumerate() {
        if index > 0 {
            parts.push(docs.static_text(", "));
        }
        parts.push(print_type(docs, &active, arg));
    }
    parts.push(docs.static_text(">"));
    parts.push(after);
    docs.concat(parts)
}

fn get_closing_bracket_end(printer: &Printer<'_>, anchor: TriviaKey) -> Option<usize> {
    let mut offset = printer.end_offset(anchor)?;
    let bytes = printer.ctx.source.as_bytes();
    while offset < bytes.len() {
        let byte = bytes[offset];
        if byte == b'>' {
            return Some(offset + 1);
        }
        if !matches!(byte, b' ' | b'\t' | b'\r') {
            return None;
        }
        offset += 1;
    }
    None
}

fn print_empty_braces(
    docs: &mut DocArena,
    printer: &Printer<'_>,
    anchor: TriviaKey,
    open: &'static str,
    close: &'static str,
) -> DocId {
    if printer.has_attached_entry(anchor) {
        let open_id = docs.static_text(open);
        let dangling = printer.print_dangling(docs, anchor);
        let inner = docs.concat([DocId::OPEN_LINE, dangling]);
        let indented = docs.indent(inner);
        let close_id = docs.static_text(close);
        return docs.concat([open_id, indented, DocId::HARD_LINE, close_id]);
    }
    docs.text(format!("{open}{close}"))
}

// Expressions

#[must_use]
pub(crate) fn print_expression(
    docs: &mut DocArena,
    printer: &Printer<'_>,
    expression: &Expr,
) -> DocId {
    stacker::maybe_grow(64 * 1024, 1024 * 1024, || {
        let id = expression.id();
        let key = TriviaKey::id(id);
        let start_offset = printer.start_offset(expression);
        let start_line = printer
            .ctx
            .line_index
            .offset_to_pos(printer.ctx.source, start_offset)
            .line;
        if printer.has_fmt_ignore(key, start_line)
            && let Some(end_offset) = printer.end_offset(key)
            && start_offset < end_offset
            && end_offset <= printer.ctx.source.len()
        {
            let raw = docs.verbatim(&printer.ctx.source[start_offset..end_offset]);
            return printer.with_comments(docs, key, raw);
        }
        if printer::is_conditional(expression) && printer.has_comment_in_parens(expression) {
            return print_kept_parentheses(docs, printer, expression);
        }
        let mut document =
            print_expression_body(docs, printer, expression, printer.is_parenthesized(id));
        if printer.is_parenthesized(id)
            && !printer::is_conditional(expression)
            && !drops_parentheses(printer, expression)
        {
            document = docs.wrap("(", document, ")");
        }
        printer.with_comments(docs, key, document)
    })
}

fn print_kept_parentheses(docs: &mut DocArena, printer: &Printer<'_>, expression: &Expr) -> DocId {
    let body = if let Expr::BlockExpr { block, .. } = expression
        && printer::is_conditional(expression)
    {
        print_conditional(docs, printer, block, true, true)
    } else {
        print_expression_body(docs, printer, expression, true)
    };
    let key = TriviaKey::id(expression.id());
    let outside = printer.leading_before(key, printer.start_offset(expression));
    if outside.is_empty() {
        let commented = printer.with_comments(docs, key, body);
        return printer::print_bracketed(docs, "(", commented, ")");
    }
    let inside: Vec<usize> = printer
        .leading_before(key, usize::MAX)
        .into_iter()
        .filter(|comment| !outside.contains(comment))
        .collect();
    let outside_doc = printer
        .remove_comments(key, &inside)
        .print_leading_comments(docs, key);
    let inside_doc = printer
        .remove_comments(key, &outside)
        .with_comments(docs, key, body);
    let bracketed = printer::print_bracketed(docs, "(", inside_doc, ")");
    docs.concat([outside_doc, bracketed])
}

fn print_operand(docs: &mut DocArena, printer: &Printer<'_>, expression: &Expr) -> DocId {
    if printer.is_parenthesized(expression.id()) && printer.has_comment_in_parens(expression) {
        return print_kept_parentheses(docs, printer, expression);
    }
    print_expression(docs, printer, expression)
}

fn print_expression_body(
    docs: &mut DocArena,
    printer: &Printer<'_>,
    expression: &Expr,
    written: bool,
) -> DocId {
    if is_plain_chain(printer, expression) {
        return print_flat_chain(docs, printer, expression);
    }
    let ast = printer.ctx.ast;
    match expression {
        Expr::IntLit { id, pos, text } | Expr::FloatLit { id, pos, text } => {
            docs.text(get_ended_text(printer, *id, *pos, text.as_str()).to_owned())
        }
        Expr::StringLit {
            pos, value, end, ..
        } => {
            let text = get_literal_text(printer, *pos, *end);
            if text.is_empty() {
                docs.text(format!("\"{value}\""))
            } else {
                docs.text(text.to_owned())
            }
        }
        Expr::CharLit { id, pos, value } => {
            let fallback = format!("'{value}'");
            let text = get_ended_text(printer, *id, *pos, &fallback);
            docs.text(text.to_owned())
        }
        Expr::BoolLit { value, .. } => docs.static_text(if *value { "true" } else { "false" }),
        Expr::TemplateLit { id, pos, .. } => {
            docs.text(get_ended_text(printer, *id, *pos, "``").to_owned())
        }
        Expr::Ident { name, .. } => docs.text(name.as_str().to_owned()),
        Expr::FieldExpr { target, name, .. } => {
            let target_doc = print_with_minimum(docs, printer, &ast[*target], PRIMARY_PRECEDENCE);
            let field = docs.text(format!(".{name}"));
            docs.concat([target_doc, field])
        }
        Expr::IsExpr {
            subject, pattern, ..
        } => print_is(docs, printer, &ast[*subject], &ast[*pattern]),
        Expr::IndexExpr { target, index, .. } => {
            let target_doc = print_with_minimum(docs, printer, &ast[*target], PRIMARY_PRECEDENCE);
            let idx_doc = print_index(docs, printer, &ast[*index]);
            docs.concat([target_doc, idx_doc])
        }
        Expr::MapLit { id, data, .. } => print_map_literal(
            docs,
            printer,
            *id,
            &data.type_arguments,
            &data.keys,
            &data.values,
        ),
        Expr::CallExpr { id, pos, data } => print_call(docs, printer, expression, *id, *pos, data),
        Expr::TemplateParts { .. } => docs.static_text("``"),
        Expr::UnaryExpr {
            operator, operand, ..
        } => print_unary(docs, printer, operator, &ast[*operand]),
        Expr::BinaryExpr { .. } => print_binary(docs, printer, expression),
        Expr::StructLit { id, pos, data } => print_struct_literal(docs, printer, *id, *pos, data),
        Expr::ArrayLit {
            id,
            elements,
            is_tuple,
            ..
        } => print_array_literal(docs, printer, *id, elements, *is_tuple),
        Expr::MatchExpr { data, .. } => print_match(docs, printer, &ast[data.subject], &data.arms),
        Expr::BlockExpr { block, .. } => {
            print_block_expression(docs, printer, expression, block, written)
        }
        Expr::ArrowExpr { id, data, .. } => print_arrow(
            docs,
            printer,
            *id,
            &data.parameters,
            data.result.as_ref(),
            data.body.map(|body_id| &ast[body_id]),
            data.block.as_ref(),
        ),
        Expr::AwaitExpr { operand, .. } => {
            let kw = docs.static_text("await ");
            let op_doc = print_with_minimum(docs, printer, &ast[*operand], UNARY_PRECEDENCE);
            docs.concat([kw, op_doc])
        }
        Expr::AsyncExpr { body, .. } => {
            let kw = docs.static_text("async ");
            let body_doc = print_expression(docs, printer, &ast[*body]);
            docs.concat([kw, body_doc])
        }
    }
}

fn get_literal_text<'a>(printer: &'a Printer<'a>, start: Pos, end: Pos) -> &'a str {
    if end.line < start.line || (end.line == start.line && end.column <= start.column) {
        ""
    } else {
        get_source_text(printer, start, end)
    }
}

fn print_call(
    docs: &mut DocArena,
    printer: &Printer<'_>,
    call: &Expr,
    call_id: NodeId,
    open_pos: Pos,
    data: &CallExprData,
) -> DocId {
    let ast = printer.ctx.ast;
    let callee = &ast[data.callee];
    if ast::is_tagged_arguments(ast, &data.arguments) {
        return print_tagged_template(docs, printer, call_id, callee, data.arguments[0].pos);
    }
    let callee_key = TriviaKey::id(callee.id());
    let open_offset = printer.offset(open_pos);
    let adopted = data.arguments.first().map_or_else(
        || {
            printer.adopt_trailing_comments(
                callee_key,
                TriviaKey::id(call_id),
                open_offset,
                Placement::Dangling,
            )
        },
        |first| {
            printer.adopt_trailing_comments(
                callee_key,
                TriviaKey::id(ast[first.value].id()),
                open_offset,
                Placement::Leading,
            )
        },
    );
    print_call_parts(docs, &adopted, call, call_id, data)
}

fn print_call_parts(
    docs: &mut DocArena,
    printer: &Printer<'_>,
    call: &Expr,
    call_id: NodeId,
    data: &CallExprData,
) -> DocId {
    let ast = printer.ctx.ast;
    let callee = &ast[data.callee];
    let active = if has_spine_line_comment(printer, call) {
        let hoisted = hoist_spine_comments(docs, printer, call);
        if ends_with_hoisted(printer, call, hoisted.start, hoisted.count) {
            let callee_doc = print_with_minimum(docs, &hoisted.printer, callee, PRIMARY_PRECEDENCE);
            let targs_doc = print_type_arguments(docs, &hoisted.printer, &data.type_arguments);
            let args_doc = print_arguments(docs, &hoisted.printer, &data.arguments);
            return docs.concat([
                callee_doc,
                targs_doc,
                args_doc,
                hoisted.inline,
                hoisted.suffix,
                DocId::BREAK_PARENT,
            ]);
        }
        data.arguments.first().map_or_else(
            || {
                move_spine_comments_inside(
                    printer,
                    call,
                    TriviaKey::id(call_id),
                    Placement::Dangling,
                )
            },
            |first| {
                move_spine_comments_inside(
                    printer,
                    call,
                    TriviaKey::id(ast[first.value].id()),
                    Placement::Leading,
                )
            },
        )
    } else {
        printer.clone()
    };
    let call_key = TriviaKey::id(call_id);
    let arguments_doc = if data.arguments.is_empty() && active.has_dangling(call_key) {
        let dangling = active.print_dangling(docs, call_key);
        printer::print_bracketed(docs, "(", dangling, ")")
    } else {
        print_arguments(docs, &active, &data.arguments)
    };
    let callee_doc = print_with_minimum(docs, &active, callee, PRIMARY_PRECEDENCE);
    let targs_doc = print_type_arguments(docs, &active, &data.type_arguments);
    docs.concat([callee_doc, targs_doc, arguments_doc])
}

fn print_tagged_template(
    docs: &mut DocArena,
    printer: &Printer<'_>,
    call_id: NodeId,
    tag: &Expr,
    template_pos: Pos,
) -> DocId {
    let tag_doc = print_with_minimum(docs, printer, tag, PRIMARY_PRECEDENCE);
    let tpl_doc = docs.text(get_ended_text(printer, call_id, template_pos, "``").to_owned());
    docs.concat([tag_doc, tpl_doc])
}

fn get_ended_text<'a>(
    printer: &'a Printer<'a>,
    id: NodeId,
    start: Pos,
    fallback: &'a str,
) -> &'a str {
    let Some(end_pos) = printer.ctx.trivia.ends.get(&TriviaKey::id(id)).copied() else {
        return fallback;
    };
    let text = get_literal_text(printer, start, end_pos);
    if text.is_empty() {
        return fallback;
    }
    if printer.is_parenthesized(id) {
        cut_closing_parens(text, fallback)
    } else {
        text
    }
}

fn cut_closing_parens<'a>(text: &'a str, fallback: &'a str) -> &'a str {
    let Ok(tokens) = lexer::lex(text) else {
        return fallback;
    };
    let last = tokens.iter().rev().find(|token| {
        token.kind != TokenKind::TokNewline && token.kind != TokenKind::TokEof && token.text != ")"
    });
    last.map_or(fallback, |token| &text[..token.end])
}

fn print_index(docs: &mut DocArena, printer: &Printer<'_>, index: &Expr) -> DocId {
    let key = TriviaKey::id(index.id());
    let elem = print_element(docs, printer, index);
    if printer.has_leading(key) || printer.has_trailing(key) {
        return printer::print_bracketed(docs, "[", elem, "]");
    }
    docs.wrap("[", elem, "]")
}

fn print_is(
    docs: &mut DocArena,
    printer: &Printer<'_>,
    subject: &Expr,
    pattern: &Pattern,
) -> DocId {
    let subject_key = TriviaKey::id(subject.id());
    let pattern_key = TriviaKey::id(pattern.id());
    let source = printer.trailing_line_end(subject_key).map_or_else(
        || printer.clone(),
        |line_end| {
            printer.adopt_trailing_comments(subject_key, pattern_key, line_end, Placement::Leading)
        },
    );
    let hoisted = source.hoist_trailing_comments(docs, subject_key);
    let left = print_with_minimum(docs, &hoisted.printer, subject, IS_PRECEDENCE);
    if hoisted.count == 0 && !source.has_leading(pattern_key) {
        let is_kw = docs.static_text(" is ");
        let pat_doc = print_pattern(docs, &source, pattern);
        return docs.concat([left, is_kw, pat_doc]);
    }
    let is_kw = docs.static_text(" is");
    let mut parts = vec![left, is_kw];
    if hoisted.has_line {
        parts.push(DocId::BREAK_PARENT);
    }
    let pattern_doc = print_pattern(docs, &hoisted.printer, pattern);
    if !hoisted.has_line && !source.has_leading_line_anchor(pattern_key) {
        let group_id = pattern.id();
        let line_grp = docs.group_with_id(DocId::LINE, group_id);
        let inline_and_line = docs.concat([hoisted.inline, line_grp]);
        parts.push(docs.indent(inline_and_line));
        let indented_pat = docs.indent(pattern_doc);
        parts.push(docs.if_break(indented_pat, pattern_doc, group_id));
        return docs.concat(parts);
    }
    let inner = docs.concat([hoisted.inline, hoisted.suffix, DocId::LINE, pattern_doc]);
    parts.push(docs.indent(inner));
    let all = docs.concat(parts);
    docs.group(all)
}

fn print_unary(
    docs: &mut DocArena,
    printer: &Printer<'_>,
    operator: &str,
    operand: &Expr,
) -> DocId {
    let ast = printer.ctx.ast;
    let double_minus = matches!(
        operand,
        Expr::UnaryExpr {
            id: operand_id,
            operator: operand_operator,
            ..
        } if operator == "-"
            && operand_operator == "-"
            && (!printer.is_parenthesized(*operand_id) || drops_parentheses(printer, operand))
    );
    let needs_space = double_minus
        || (printer.has_leading(TriviaKey::id(operand.id()))
            && get_precedence(ast, operand) >= UNARY_PRECEDENCE);
    let separator = if needs_space { " " } else { "" };
    let operator_doc = docs.text(operator.to_owned());
    let sep_doc = docs.static_text(separator);
    let operand_doc = print_with_minimum(docs, printer, operand, UNARY_PRECEDENCE);
    docs.concat([operator_doc, sep_doc, operand_doc])
}

fn print_binary(docs: &mut DocArena, printer: &Printer<'_>, expression: &Expr) -> DocId {
    print_binary_chain(docs, printer, expression, true)
}

fn is_plain_chain(printer: &Printer<'_>, expression: &Expr) -> bool {
    let ast = printer.ctx.ast;
    let mut count = 0_usize;
    let mut current = expression;
    loop {
        let id = current.id();
        if count > 0
            && (printer.is_parenthesized(id) || printer.has_attached_entry(TriviaKey::id(id)))
        {
            return false;
        }
        if let Expr::CallExpr {
            id: call_id, data, ..
        } = current
        {
            if ast::is_tagged_arguments(ast, &data.arguments) {
                return false;
            }
            if count == 0 && printer.has_dangling(TriviaKey::id(*call_id)) {
                return false;
            }
        }
        let Some(child_id) = get_spine_child_id(current) else {
            break;
        };
        count += 1;
        current = &ast[child_id];
    }
    count >= FLAT_CHAIN_LINKS
}

fn print_flat_chain(docs: &mut DocArena, printer: &Printer<'_>, expression: &Expr) -> DocId {
    let ast = printer.ctx.ast;
    let mut links = Vec::new();
    let mut current = expression;
    while let Some(child_id) = get_spine_child_id(current) {
        links.push(current);
        current = &ast[child_id];
    }
    let is_broken = links.len() > BROKEN_CHAIN_LINKS;
    let mut after_call = false;
    let mut parts = vec![print_with_minimum(
        docs,
        printer,
        current,
        PRIMARY_PRECEDENCE,
    )];
    for link in links.into_iter().rev() {
        match link {
            Expr::FieldExpr { name, .. } => {
                if is_broken && !after_call {
                    parts.push(docs.static_text("."));
                    let name_doc = docs.text(name.as_str().to_owned());
                    let broken = docs.concat([DocId::HARD_LINE, name_doc]);
                    parts.push(docs.indent(broken));
                } else {
                    parts.push(docs.text(format!(".{name}")));
                }
            }
            Expr::IndexExpr { index, .. } => {
                parts.push(print_index(docs, printer, &ast[*index]));
            }
            Expr::CallExpr { data, .. } => {
                parts.push(print_type_arguments(docs, printer, &data.type_arguments));
                parts.push(print_arguments(docs, printer, &data.arguments));
            }
            _ => {}
        }
        after_call = matches!(link, Expr::CallExpr { .. });
    }
    docs.concat(parts)
}

fn print_binary_chain(
    docs: &mut DocArena,
    printer: &Printer<'_>,
    expression: &Expr,
    indent_rest: bool,
) -> DocId {
    let ast = printer.ctx.ast;
    let mut operators: Vec<&str> = Vec::new();
    let mut rights: Vec<&Expr> = Vec::new();
    let mut first = expression;
    let precedence = if let Expr::BinaryExpr { operator, .. } = expression {
        get_binary_precedence(operator)
    } else {
        1
    };
    let mut current = expression;
    while let Expr::BinaryExpr {
        operator,
        left,
        right,
        ..
    } = current
    {
        operators.push(operator.as_str());
        rights.push(&ast[*right]);
        let left_expr = &ast[*left];
        first = left_expr;
        if let Expr::BinaryExpr {
            id: left_id,
            operator: left_operator,
            ..
        } = left_expr
            && get_binary_precedence(left_operator) == precedence
            && (!printer.is_parenthesized(*left_id) || drops_parentheses(printer, left_expr))
            && !printer.has_attached_entry(TriviaKey::id(*left_id))
        {
            current = left_expr;
            continue;
        }
        break;
    }

    let mut active = printer.clone();
    let mut inlines = Vec::new();
    let mut suffixes = Vec::new();
    let mut has_line = false;
    let mut hoisted_count = 0_usize;
    let mut hoisted_start = usize::MAX;
    for &operand in std::iter::once(&first).chain(rights.iter().rev()) {
        if !has_spine_line_comment(&active, operand) {
            continue;
        }
        let spine = hoist_spine_comments(docs, &active, operand);
        if spine.count > 0 {
            active = spine.printer;
            inlines.push(spine.inline);
            suffixes.push(spine.suffix);
            hoisted_count += spine.count;
            hoisted_start = hoisted_start.min(spine.start);
            has_line = true;
        }
    }
    if has_line && !ends_with_hoisted(printer, expression, hoisted_start, hoisted_count) {
        active = printer.clone();
        inlines.clear();
        suffixes.clear();
        has_line = false;
    }

    let mut rest = Vec::with_capacity(operators.len() * 4);
    for (&op, &right) in operators.iter().rev().zip(rights.iter().rev()) {
        rest.push(docs.static_text(" "));
        rest.push(docs.text(op.to_owned()));
        rest.push(DocId::LINE);
        rest.push(print_with_minimum(docs, &active, right, precedence + 1));
    }
    let rest_doc = docs.concat(rest);
    let indented = if indent_rest {
        docs.indent(rest_doc)
    } else {
        rest_doc
    };
    let first_doc = print_with_minimum(docs, &active, first, precedence);
    let chain_inner = docs.concat([first_doc, indented]);
    let chain = docs.group(chain_inner);
    if !has_line {
        return chain;
    }
    let inlines_doc = docs.concat(inlines);
    let suffixes_doc = docs.concat(suffixes);
    docs.concat([chain, inlines_doc, suffixes_doc, DocId::BREAK_PARENT])
}

fn ends_with_hoisted(printer: &Printer<'_>, expression: &Expr, start: usize, count: usize) -> bool {
    let Some(end) = printer.end_offset(TriviaKey::id(expression.id())) else {
        return false;
    };
    count_comments_between(printer, start, end) == count
}

struct SpineHoist<'a> {
    printer: Printer<'a>,
    inline: DocId,
    suffix: DocId,
    count: usize,
    start: usize,
}

fn hoist_spine_comments<'a>(
    docs: &mut DocArena,
    printer: &Printer<'a>,
    operand: &Expr,
) -> SpineHoist<'a> {
    let ast = printer.ctx.ast;
    let mut active = printer.clone();
    let mut inlines = Vec::new();
    let mut suffixes = Vec::new();
    let mut count = 0_usize;
    let mut start = usize::MAX;
    let mut spine_node = operand;
    while let Some(child_id) = get_spine_child_id(spine_node) {
        let limit = match spine_node {
            Expr::CallExpr { pos, .. } | Expr::IndexExpr { pos, .. } => printer.offset(*pos),
            _ => usize::MAX,
        };
        spine_node = &ast[child_id];
        let key = TriviaKey::id(spine_node.id());
        if active.has_trailing_line_comment_before(key, limit) {
            let hoisted = active.hoist_trailing_comments_before(docs, key, limit);
            active = hoisted.printer;
            inlines.push(hoisted.inline);
            suffixes.push(hoisted.suffix);
            count += hoisted.count;
            if let Some(s) = hoisted.start {
                start = start.min(s);
            }
        }
    }
    inlines.reverse();
    suffixes.reverse();
    SpineHoist {
        printer: active,
        inline: docs.concat(inlines),
        suffix: docs.concat(suffixes),
        count,
        start,
    }
}

fn move_spine_comments_inside<'a>(
    printer: &Printer<'a>,
    operand: &Expr,
    target_key: TriviaKey,
    placement: Placement,
) -> Printer<'a> {
    let ast = printer.ctx.ast;
    let mut active = printer.clone();
    let mut spine_node = operand;
    while let Some(child_id) = get_spine_child_id(spine_node) {
        let limit = match spine_node {
            Expr::CallExpr { pos, .. } | Expr::IndexExpr { pos, .. } => printer.offset(*pos),
            _ => usize::MAX,
        };
        spine_node = &ast[child_id];
        let key = TriviaKey::id(spine_node.id());
        if let Some(start) = active.trailing_line_start(key, limit) {
            active = active.adopt_trailing_comments(key, target_key, start, placement);
        }
    }
    active
}

fn has_spine_line_comment(printer: &Printer<'_>, operand: &Expr) -> bool {
    if printer.ctx.comment_starts.is_empty() {
        return false;
    }
    let ast = printer.ctx.ast;
    let mut spine_node = operand;
    while let Some(child_id) = get_spine_child_id(spine_node) {
        let limit = match spine_node {
            Expr::CallExpr { pos, .. } | Expr::IndexExpr { pos, .. } => printer.offset(*pos),
            _ => usize::MAX,
        };
        spine_node = &ast[child_id];
        if printer.has_trailing_line_comment_before(TriviaKey::id(spine_node.id()), limit) {
            return true;
        }
    }
    false
}

fn count_comments_between(printer: &Printer<'_>, start_offset: usize, end_offset: usize) -> usize {
    let starts = &printer.ctx.comment_starts;
    let first = starts.partition_point(|&s| s < start_offset);
    let end = starts.partition_point(|&s| s < end_offset);
    end.saturating_sub(first)
}

const fn get_spine_child_id(expression: &Expr) -> Option<ExprId> {
    match expression {
        Expr::CallExpr { data, .. } => Some(data.callee),
        Expr::FieldExpr { target, .. } | Expr::IndexExpr { target, .. } => Some(*target),
        _ => None,
    }
}

#[must_use]
pub(crate) fn ends_with_block(printer: &Printer<'_>, expression: &Expr) -> bool {
    let ast = printer.ctx.ast;
    let Expr::BinaryExpr { id, operator, .. } = expression else {
        return false;
    };
    if printer.is_parenthesized(*id) {
        return false;
    }
    let precedence = get_binary_precedence(operator);
    let mut current = expression;
    while let Expr::BinaryExpr { left, right, .. } = current {
        let left_expr = &ast[*left];
        let right_expr = &ast[*right];
        if printer::is_plain_block_expr(ast, right_expr)
            || printer::is_plain_block_expr(ast, left_expr)
        {
            return true;
        }
        if let Expr::BinaryExpr {
            id: left_id,
            operator: left_operator,
            ..
        } = left_expr
            && get_binary_precedence(left_operator) == precedence
            && !printer.is_parenthesized(*left_id)
            && !printer.has_attached_entry(TriviaKey::id(*left_id))
        {
            current = left_expr;
            continue;
        }
        break;
    }
    false
}

#[must_use]
pub(crate) fn print_level_chain(
    docs: &mut DocArena,
    printer: &Printer<'_>,
    expression: &Expr,
) -> DocId {
    let chain = print_binary_chain(docs, printer, expression, false);
    printer.with_comments(docs, TriviaKey::id(expression.id()), chain)
}

fn is_huggable(ast: &AstArena, expression: &Expr) -> bool {
    match expression {
        Expr::ArrowExpr { data, .. } => is_compact_arrow_body(data.body.map(|id| &ast[id])),
        Expr::AsyncExpr { body, .. } => {
            if let Expr::ArrowExpr { data, .. } = &ast[*body] {
                is_compact_arrow_body(data.body.map(|id| &ast[id]))
            } else {
                false
            }
        }
        Expr::StructLit { data, .. } => !data.fields.is_empty() || data.spread.is_some(),
        Expr::ArrayLit { elements, .. } => !elements.is_empty(),
        Expr::MapLit { data, .. } => !data.keys.is_empty(),
        Expr::BlockExpr { .. } => printer::is_plain_block_expr(ast, expression),
        _ => false,
    }
}

fn is_compact_arrow_body(body: Option<&Expr>) -> bool {
    body.is_none_or(is_compact_body)
}

fn print_arguments(docs: &mut DocArena, printer: &Printer<'_>, arguments: &[Arg]) -> DocId {
    let ast = printer.ctx.ast;
    let count = arguments.len();
    if count == 0 {
        return docs.static_text("()");
    }
    let mut items = Vec::with_capacity(count);
    for argument in arguments {
        let arg_val = &ast[argument.value];
        let value_key = TriviaKey::id(arg_val.id());
        let mut source = printer.clone();
        let mut moved = DocId::EMPTY;
        if (argument.is_mutable || argument.name.is_some())
            && printer.has_leading_ending_line(value_key)
        {
            moved = printer.print_leading_comments(docs, value_key);
            let leading = printer.leading_before(value_key, usize::MAX);
            source = printer.remove_comments(value_key, &leading);
        }
        let mut value = print_element(docs, &source, arg_val);
        if argument.is_mutable {
            let mut_kw = docs.static_text("mutable ");
            value = docs.concat([mut_kw, value]);
        }
        if let Some(ref argument_name) = argument.name {
            let label = docs.text(format!("{argument_name}: "));
            value = docs.concat([label, value]);
        }
        items.push(docs.concat([moved, value]));
    }
    let last = &ast[arguments[count - 1].value];
    let mut hug = is_huggable(ast, last);
    if hug && count > 1 && is_huggable(ast, &ast[arguments[count - 2].value]) {
        hug = false;
    }
    if hug && printer.has_attached_entry(TriviaKey::id(last.id())) {
        hug = false;
    }
    if hug
        && count > 1
        && printer.has_attached_entry(TriviaKey::id(ast[arguments[count - 2].value].id()))
    {
        hug = false;
    }
    if hug && count > 1 {
        let mut head_width = 0_i32;
        let limit = printer.ctx.settings.options.print_width / 3;
        for &item in &items[..count - 1] {
            head_width = head_width + docs.flat_width(item, limit) + 2;
        }
        if head_width > limit {
            hug = false;
        }
    }
    if hug {
        let sep = docs.static_text(", ");
        let joined = docs.join(sep, items);
        return docs.wrap("(", joined, ")");
    }
    print_list(docs, printer, items, ListStyle::compact("(", ")"))
}

fn print_block_expression(
    docs: &mut DocArena,
    printer: &Printer<'_>,
    expression: &Expr,
    block: &Block,
    written: bool,
) -> DocId {
    if printer::is_conditional(expression) {
        return print_conditional(docs, printer, block, written, false);
    }
    if printer::is_if_value(printer.ctx.ast, expression) {
        return print_if_value(docs, printer, block);
    }
    fmt::print_block(docs, printer, block)
}

fn print_conditional(
    docs: &mut DocArena,
    printer: &Printer<'_>,
    block: &Block,
    written: bool,
    bare: bool,
) -> DocId {
    let ast = printer.ctx.ast;
    let mut parts = Vec::new();
    let mut current = block;
    while let Some(&stmt_id) = current.statements.first()
        && let Stmt::IfStmt(data) = &ast[stmt_id]
        && let Some(else_id) = data.or_else
    {
        let Stmt::BlockStmt(else_block) = &ast[else_id] else {
            break;
        };
        let Some(then_val) = get_returned_value(ast, &data.then) else {
            break;
        };
        let Some(else_val) = get_returned_value(ast, else_block) else {
            break;
        };
        parts.push(print_condition_operand(docs, printer, &ast[data.condition]));
        parts.push(DocId::LINE);
        parts.push(docs.static_text("? "));
        parts.push(print_operand(docs, printer, then_val));
        parts.push(DocId::LINE);
        parts.push(docs.static_text(": "));
        if let Expr::BlockExpr {
            id: else_expr_id,
            block: else_inner,
            ..
        } = else_val
            && printer::is_conditional(else_val)
            && !printer.is_parenthesized(*else_expr_id)
            && !printer.has_attached_entry(TriviaKey::id(*else_expr_id))
        {
            current = else_inner;
            continue;
        }
        parts.push(print_operand(docs, printer, else_val));
        break;
    }
    if parts.is_empty() {
        return DocId::EMPTY;
    }
    let mut iter = parts.into_iter();
    let head = iter.next().unwrap_or(DocId::EMPTY);
    let tail_doc = docs.concat(iter);
    let indented_tail = docs.indent(tail_doc);
    let body = docs.concat([head, indented_tail]);
    if bare {
        return docs.group(body);
    }
    let (open, close) = if written {
        (docs.static_text("("), docs.static_text(")"))
    } else {
        let lparen = docs.static_text("(");
        let rparen = docs.static_text(")");
        (
            docs.if_break(lparen, DocId::EMPTY, -1),
            docs.if_break(rparen, DocId::EMPTY, -1),
        )
    };
    let inner = docs.concat([DocId::SOFT_LINE, body]);
    let indented = docs.indent(inner);
    let all = docs.concat([open, indented, DocId::SOFT_LINE, close]);
    docs.group(all)
}

fn print_condition_operand(docs: &mut DocArena, printer: &Printer<'_>, condition: &Expr) -> DocId {
    if printer.is_parenthesized(condition.id()) && printer.has_comment_in_parens(condition) {
        return print_kept_parentheses(docs, printer, condition);
    }
    print_with_minimum(docs, printer, condition, 1)
}

fn print_if_value(docs: &mut DocArena, printer: &Printer<'_>, block: &Block) -> DocId {
    let ast = printer.ctx.ast;
    let mut parts = Vec::new();
    let mut current = block;
    while let Some(&stmt_id) = current.statements.first()
        && let Stmt::IfStmt(data) = &ast[stmt_id]
        && let Some(else_id) = data.or_else
    {
        let Stmt::BlockStmt(else_block) = &ast[else_id] else {
            break;
        };
        let Some(then_val) = get_returned_value(ast, &data.then) else {
            break;
        };
        let Some(else_val) = get_returned_value(ast, else_block) else {
            break;
        };
        let then_key = TriviaKey::pos(b'b', data.then.pos);
        let comments =
            printer.move_leading_to_trailing(TriviaKey::pos(b'b', else_block.pos), then_key);
        parts.push(docs.static_text("if "));
        let cond_doc = print_expression(docs, &comments, &ast[data.condition]);
        parts.push(printer::print_bracketed(docs, "(", cond_doc, ")"));
        parts.push(docs.static_text(" "));
        parts.push(print_branch(docs, &comments, then_val));
        if comments.has_trailing_line_comment_before(then_key, usize::MAX) {
            parts.push(DocId::HARD_LINE);
            parts.push(docs.static_text("else "));
        } else {
            parts.push(docs.static_text(" else "));
        }
        if let Expr::BlockExpr {
            block: else_inner, ..
        } = else_val
            && printer::is_if_value(ast, else_val)
        {
            current = else_inner;
            continue;
        }
        parts.push(print_branch(docs, &comments, else_val));
        break;
    }
    docs.concat(parts)
}

fn print_branch(docs: &mut DocArena, printer: &Printer<'_>, branch: &Expr) -> DocId {
    if let Expr::BlockExpr { block, .. } = branch {
        return fmt::print_block(docs, printer, block);
    }
    print_expression(docs, printer, branch)
}

fn print_array_literal(
    docs: &mut DocArena,
    printer: &Printer<'_>,
    id: NodeId,
    elements: &[ExprId],
    is_tuple: bool,
) -> DocId {
    let ast = printer.ctx.ast;
    let open = if is_tuple { "#[" } else { "[" };
    if elements.is_empty() {
        return print_empty_braces(docs, printer, TriviaKey::id(id), open, "]");
    }
    let items: Vec<DocId> = elements
        .iter()
        .map(|&element_id| print_element(docs, printer, &ast[element_id]))
        .collect();
    print_list(docs, printer, items, ListStyle::compact(open, "]"))
}

fn print_struct_literal(
    docs: &mut DocArena,
    printer: &Printer<'_>,
    id: NodeId,
    pos: Pos,
    data: &StructLitData,
) -> DocId {
    let ast = printer.ctx.ast;
    let fields = &data.fields;
    let spread = data.spread.map(|spread_id| &ast[spread_id]);
    let mut head = Vec::new();
    if !data.type_name.is_empty() {
        head.push(docs.text(data.type_name.to_string()));
        head.push(print_type_arguments(docs, printer, &data.type_arguments));
        head.push(docs.static_text(" "));
    }
    if fields.is_empty() && spread.is_none() {
        head.push(print_empty_braces(
            docs,
            printer,
            TriviaKey::id(id),
            "{",
            "}",
        ));
        return docs.concat(head);
    }
    let mut items = Vec::with_capacity(fields.len() + usize::from(spread.is_some()));
    let mut blanks = Vec::with_capacity(fields.len() + usize::from(spread.is_some()));
    if let Some(spread_value) = spread {
        let ellipsis = docs.static_text("...");
        let expr_doc = print_expression(docs, printer, spread_value);
        items.push(docs.concat([ellipsis, expr_doc]));
        blanks.push(false);
    }
    for field in fields {
        let key = TriviaKey::pos(b'f', field.pos);
        let value_expr = &ast[field.value];
        let value_key = TriviaKey::id(value_expr.id());
        let hoisted = printer.hoist_trailing_comments(docs, value_key);
        let active = &hoisted.printer;
        let mut field_doc = if field.is_shorthand {
            docs.text(field.name.as_str().to_owned())
        } else if active.has_leading(value_key) {
            let label = docs.text(format!("{}:", field.name));
            let val_doc = print_expression(docs, active, value_expr);
            let line_val = docs.concat([DocId::LINE, val_doc]);
            let indented = docs.indent(line_val);
            let grp_inner = docs.concat([label, indented]);
            docs.group(grp_inner)
        } else {
            let label = docs.text(format!("{}: ", field.name));
            let val_doc = print_expression(docs, active, value_expr);
            docs.concat([label, val_doc])
        };
        if hoisted.has_line {
            field_doc = docs.concat([
                field_doc,
                hoisted.inline,
                hoisted.suffix,
                DocId::BREAK_PARENT,
            ]);
        } else if hoisted.count > 0 {
            field_doc = docs.concat([field_doc, hoisted.inline]);
        }
        items.push(printer.with_comments(docs, key, field_doc));
        blanks.push(printer.blank_before().contains(&key));
    }
    let keep_broken = spread.is_none() && fields.first().is_some_and(|f| f.pos.line > pos.line);
    head.push(print_list(
        docs,
        printer,
        items,
        ListStyle {
            blanks: &blanks,
            force_break: keep_broken,
            ..ListStyle::spaced("{", "}")
        },
    ));
    docs.concat(head)
}

const fn get_literal_pos(expression: &Expr) -> Option<Pos> {
    match expression {
        Expr::IntLit { pos, .. }
        | Expr::FloatLit { pos, .. }
        | Expr::StringLit { pos, .. }
        | Expr::CharLit { pos, .. }
        | Expr::BoolLit { pos, .. }
        | Expr::UnaryExpr { pos, .. } => Some(*pos),
        _ => None,
    }
}

fn is_bracketed(printer: &Printer<'_>, expression: &Expr) -> bool {
    let Some(pos) = get_literal_pos(expression) else {
        return false;
    };
    let index = printer.skip_trivia_backward(printer.offset(pos));
    index > 0 && printer.ctx.source.as_bytes()[index - 1] == b'['
}

fn is_literal_key(ast: &AstArena, expression: &Expr) -> bool {
    match expression {
        Expr::IntLit { .. }
        | Expr::FloatLit { .. }
        | Expr::StringLit { .. }
        | Expr::CharLit { .. }
        | Expr::BoolLit { .. } => true,
        Expr::UnaryExpr {
            operator, operand, ..
        } => operator == "-" && is_literal_key(ast, &ast[*operand]),
        _ => false,
    }
}

fn print_map_literal(
    docs: &mut DocArena,
    printer: &Printer<'_>,
    id: NodeId,
    type_arguments: &[TypeExpr],
    keys: &[ExprId],
    values: &[ExprId],
) -> DocId {
    let ast = printer.ctx.ast;
    let mut head = vec![
        docs.static_text("Map"),
        print_type_arguments(docs, printer, type_arguments),
        docs.static_text(" "),
    ];
    if keys.is_empty() {
        head.push(print_empty_braces(
            docs,
            printer,
            TriviaKey::id(id),
            "{",
            "}",
        ));
        return docs.concat(head);
    }
    let mut items = Vec::with_capacity(keys.len());
    for (&k_id, &v_id) in keys.iter().zip(values.iter()) {
        let k = &ast[k_id];
        let v = &ast[v_id];
        let key_doc = if !is_literal_key(ast, k) || is_bracketed(printer, k) {
            let elem = print_element(docs, printer, k);
            docs.wrap("[", elem, "]")
        } else {
            print_expression(docs, printer, k)
        };
        let colon = docs.static_text(": ");
        let val_doc = print_expression(docs, printer, v);
        items.push(docs.concat([key_doc, colon, val_doc]));
    }
    head.push(print_list(
        docs,
        printer,
        items,
        ListStyle::spaced("{", "}"),
    ));
    docs.concat(head)
}

const fn is_compact_body(expression: &Expr) -> bool {
    matches!(
        expression,
        Expr::StructLit { .. }
            | Expr::MapLit { .. }
            | Expr::ArrayLit { .. }
            | Expr::MatchExpr { .. }
            | Expr::ArrowExpr { .. }
            | Expr::TemplateLit { .. }
            | Expr::CallExpr { .. }
            | Expr::BlockExpr { .. }
    )
}

fn print_body(docs: &mut DocArena, printer: &Printer<'_>, body: &Expr) -> DocId {
    let body_key = TriviaKey::id(body.id());
    let is_led = printer.has_leading(body_key) && !printer::is_conditional(body);
    if is_compact_body(body) && !is_led {
        let space = docs.static_text(" ");
        let expr_doc = print_expression(docs, printer, body);
        return docs.concat([space, expr_doc]);
    }
    if let Expr::BinaryExpr { id: body_id, .. } = body
        && !printer.is_parenthesized(*body_id)
        && !printer.has_attached_entry(body_key)
    {
        let chain = print_binary_chain(docs, printer, body, false);
        let line = docs.concat([DocId::LINE, chain]);
        let indented = docs.indent(line);
        return docs.group(indented);
    }
    let hoisted = printer.hoist_trailing_comments(docs, body_key);
    if hoisted.count == 0 {
        let expr_doc = print_expression(docs, printer, body);
        let line = docs.concat([DocId::LINE, expr_doc]);
        let indented = docs.indent(line);
        return docs.group(indented);
    }
    let expr_doc = print_expression(docs, &hoisted.printer, body);
    let line = docs.concat([DocId::LINE, expr_doc]);
    let indented = docs.indent(line);
    let mut parts = vec![docs.group(indented), hoisted.inline, hoisted.suffix];
    if hoisted.has_line {
        parts.push(DocId::BREAK_PARENT);
    }
    docs.concat(parts)
}

fn print_match(
    docs: &mut DocArena,
    printer: &Printer<'_>,
    subject: &Expr,
    arms: &[MatchArm],
) -> DocId {
    let ast = printer.ctx.ast;
    let match_kw = docs.static_text("match ");
    let subj_doc = print_expression(docs, printer, subject);
    let cond = printer::print_bracketed(docs, "(", subj_doc, ")");
    let open = docs.static_text(" {");
    let head = docs.concat([match_kw, cond, open]);
    if arms.is_empty() {
        let close = docs.static_text("}");
        return docs.concat([head, close]);
    }
    let mut inner = vec![DocId::LINE];
    let mut forced = false;
    for (index, arm) in arms.iter().enumerate() {
        let key = TriviaKey::pos(b'a', arm.pos);
        if index > 0 {
            let comma = docs.static_text(",");
            inner.push(docs.if_break(DocId::EMPTY, comma, -1));
            inner.push(DocId::LINE);
            if printer.blank_before().contains(&key) {
                inner.push(DocId::SOFT_LINE);
                forced = true;
            }
        }
        let mut parts = vec![print_pattern(docs, printer, &ast[arm.pattern])];
        if let Some(guard_id) = arm.guard {
            parts.push(docs.static_text(" if "));
            let guard_doc = print_expression(docs, printer, &ast[guard_id]);
            parts.push(printer::print_bracketed(docs, "(", guard_doc, ")"));
        }
        parts.push(docs.static_text(" =>"));
        if let Some(ref arm_block) = arm.block {
            parts.push(docs.static_text(" "));
            parts.push(fmt::print_block(docs, printer, arm_block));
        } else if let Some(arm_body_id) = arm.body {
            parts.push(print_body(docs, printer, &ast[arm_body_id]));
        }
        let arm_doc = docs.concat(parts);
        inner.push(printer.with_comments(docs, key, arm_doc));
    }
    let inner_doc = docs.concat(inner);
    let mut parts = vec![
        head,
        docs.indent(inner_doc),
        DocId::LINE,
        docs.static_text("}"),
    ];
    if forced {
        parts.push(DocId::BREAK_PARENT);
    }
    let all = docs.concat(parts);
    docs.group(all)
}

fn print_arrow(
    docs: &mut DocArena,
    printer: &Printer<'_>,
    id: NodeId,
    parameters: &[Param],
    result: Option<&TypeExpr>,
    body: Option<&Expr>,
    block: Option<&Block>,
) -> DocId {
    let mut items = Vec::with_capacity(parameters.len());
    for parameter in parameters {
        let mut parts = vec![docs.text(parameter.name.as_str().to_owned())];
        if let Some(ref parameter_type) = parameter.ty {
            parts.push(docs.static_text(": "));
            parts.push(print_type(docs, printer, parameter_type));
        }
        let param_doc = docs.concat(parts);
        items.push(printer.with_comments(docs, TriviaKey::id(parameter.id), param_doc));
    }
    let key = TriviaKey::id(id);
    let params_doc = if parameters.is_empty() && printer.has_attached_entry(key) {
        let open = docs.static_text("(");
        let dangling = printer.print_dangling(docs, key);
        let inner = docs.concat([DocId::HARD_LINE, dangling]);
        let indented = docs.indent(inner);
        let close = docs.static_text(")");
        docs.concat([open, indented, DocId::HARD_LINE, close])
    } else {
        print_list(docs, printer, items, ListStyle::compact("(", ")"))
    };
    let mut parts = vec![params_doc];
    if let Some(result_type) = result {
        parts.push(docs.static_text(": "));
        parts.push(print_type(docs, printer, result_type));
    }
    parts.push(docs.static_text(" =>"));
    if let Some(arrow_block) = block {
        parts.push(docs.static_text(" "));
        parts.push(fmt::print_block(docs, printer, arrow_block));
    } else if let Some(arrow_body) = body {
        parts.push(print_body(docs, printer, arrow_body));
    }
    docs.concat(parts)
}

// Patterns

#[must_use]
pub(crate) fn print_pattern(
    docs: &mut DocArena,
    printer: &Printer<'_>,
    pattern: &Pattern,
) -> DocId {
    stacker::maybe_grow(64 * 1024, 1024 * 1024, || {
        let key = TriviaKey::id(pattern.id());
        if is_leaf_pattern(pattern) && printer.has_dangling(key) {
            let edged = printer.move_dangling_to_edges(key);
            let body = print_pattern_body(docs, &edged, pattern);
            return edged.with_comments(docs, key, body);
        }
        let body = print_pattern_body(docs, printer, pattern);
        printer.with_comments(docs, key, body)
    })
}

const fn is_leaf_pattern(pattern: &Pattern) -> bool {
    match pattern {
        Pattern::PatWildcard { .. } | Pattern::PatName { .. } => true,
        Pattern::PatCtor { data, .. } => data.bare || data.arguments.is_empty(),
        Pattern::PatTuple { arguments, .. } => arguments.is_empty(),
        Pattern::PatArray { elements, rest, .. } => elements.is_empty() && rest.is_none(),
        _ => false,
    }
}

fn print_pattern_list(
    docs: &mut DocArena,
    printer: &Printer<'_>,
    open: &'static str,
    close: &'static str,
    patterns: &[PatId],
) -> DocId {
    let ast = printer.ctx.ast;
    let items: Vec<DocId> = patterns
        .iter()
        .map(|&pat_id| print_pattern(docs, printer, &ast[pat_id]))
        .collect();
    print_list(docs, printer, items, ListStyle::compact(open, close))
}

fn print_pattern_body(docs: &mut DocArena, printer: &Printer<'_>, pattern: &Pattern) -> DocId {
    let ast = printer.ctx.ast;
    match pattern {
        Pattern::PatWildcard { .. } => docs.static_text("_"),
        Pattern::PatName { name, .. } => docs.text(name.as_str().to_owned()),
        Pattern::PatCtor { data, .. } => print_constructor_pattern(
            docs,
            printer,
            &data.enum_name,
            &data.name,
            &data.arguments,
            data.bare,
        ),
        Pattern::PatStruct { id, fields, .. } => print_struct_pattern(docs, printer, *id, fields),
        Pattern::PatTuple { arguments, .. } => {
            print_pattern_list(docs, printer, "#[", "]", arguments)
        }
        Pattern::PatArray { elements, rest, .. } => {
            print_array_pattern(docs, printer, elements, rest.map(|id| &ast[id]))
        }
        Pattern::PatLit { literal, .. } => print_expression(docs, printer, &ast[*literal]),
        Pattern::PatOr { alternatives, .. } => print_alternatives(docs, printer, alternatives),
        Pattern::PatCompare {
            operator, bound, ..
        } => {
            let op_doc = docs.text(format!("{operator} "));
            let bound_doc = print_expression(docs, printer, &ast[*bound]);
            docs.concat([op_doc, bound_doc])
        }
    }
}

fn print_array_pattern(
    docs: &mut DocArena,
    printer: &Printer<'_>,
    elements: &[PatId],
    rest: Option<&Pattern>,
) -> DocId {
    let ast = printer.ctx.ast;
    if let Some(rest_pattern) = rest {
        let mut items: Vec<DocId> = elements
            .iter()
            .map(|&element_id| print_pattern(docs, printer, &ast[element_id]))
            .collect();
        let ellipsis = docs.static_text("...");
        let rest_doc = print_pattern(docs, printer, rest_pattern);
        items.push(docs.concat([ellipsis, rest_doc]));
        return print_list(
            docs,
            printer,
            items,
            ListStyle {
                trailing_comma: false,
                ..ListStyle::compact("[", "]")
            },
        );
    }
    print_pattern_list(docs, printer, "[", "]", elements)
}

fn print_alternatives(docs: &mut DocArena, printer: &Printer<'_>, alternatives: &[PatId]) -> DocId {
    let ast = printer.ctx.ast;
    let last = &ast[alternatives[alternatives.len() - 1]];
    let last_key = TriviaKey::id(last.id());
    let mut active = printer.clone();
    if is_leaf_pattern(last) && active.has_dangling(last_key) {
        active = active.move_dangling_to_edges(last_key);
    }
    let (active, hoisted_inline, hoisted_suffix, has_line) =
        if active.has_trailing_line_comment_before(last_key, usize::MAX) {
            let hoisted = active.hoist_trailing_comments(docs, last_key);
            (hoisted.printer, hoisted.inline, hoisted.suffix, true)
        } else {
            (active, DocId::EMPTY, DocId::EMPTY, false)
        };
    let alternatives_doc = print_alternative_list(docs, &active, alternatives);
    if !has_line {
        return alternatives_doc;
    }
    docs.concat([
        alternatives_doc,
        hoisted_inline,
        hoisted_suffix,
        DocId::BREAK_PARENT,
    ])
}

fn print_alternative_list(
    docs: &mut DocArena,
    printer: &Printer<'_>,
    alternatives: &[PatId],
) -> DocId {
    let ast = printer.ctx.ast;
    let mut moved = printer.clone();
    for &alt_id in alternatives {
        let alternative = &ast[alt_id];
        let key = TriviaKey::id(alternative.id());
        if is_leaf_pattern(alternative) && moved.has_dangling(key) {
            moved = moved.move_dangling_to_edges(key);
        }
    }
    for index in 1..alternatives.len() {
        let prev_key = TriviaKey::id(ast[alternatives[index - 1]].id());
        if let Some(line_end) = moved.trailing_line_end(prev_key) {
            let next_key = TriviaKey::id(ast[alternatives[index]].id());
            moved = moved.adopt_trailing_comments(prev_key, next_key, line_end, Placement::Leading);
        }
    }
    let mut rest = Vec::new();
    for &alt_id in &alternatives[1..] {
        let alternative = &ast[alt_id];
        let key = TriviaKey::id(alternative.id());
        let leading = moved.leading_before(key, usize::MAX);
        rest.push(DocId::LINE);
        if leading.is_empty() {
            rest.push(docs.static_text("| "));
            rest.push(print_pattern(docs, &moved, alternative));
        } else {
            rest.push(moved.print_leading_comments(docs, key));
            rest.push(docs.static_text("| "));
            rest.push(print_pattern(
                docs,
                &moved.remove_comments(key, &leading),
                alternative,
            ));
        }
    }
    let first_doc = print_pattern(docs, &moved, &ast[alternatives[0]]);
    let rest_doc = docs.concat(rest);
    let indented = docs.indent(rest_doc);
    let all = docs.concat([first_doc, indented]);
    docs.group(all)
}

fn print_constructor_pattern(
    docs: &mut DocArena,
    printer: &Printer<'_>,
    enum_name: &str,
    name: &str,
    arguments: &[PatId],
    bare: bool,
) -> DocId {
    let full_name = if enum_name.is_empty() {
        docs.text(name.to_owned())
    } else {
        docs.text(format!("{enum_name}.{name}"))
    };
    if bare {
        return full_name;
    }
    let list = print_pattern_list(docs, printer, "(", ")", arguments);
    docs.concat([full_name, list])
}

fn print_struct_pattern(
    docs: &mut DocArena,
    printer: &Printer<'_>,
    id: NodeId,
    fields: &[FieldPattern],
) -> DocId {
    let ast = printer.ctx.ast;
    if fields.is_empty() {
        return print_empty_braces(docs, printer, TriviaKey::id(id), "{", "}");
    }
    let mut items = Vec::with_capacity(fields.len());
    let mut blanks = Vec::with_capacity(fields.len());
    for field in fields {
        let key = TriviaKey::pos(b'f', field.pos);
        let field_pat = &ast[field.pattern];
        let is_shorthand = matches!(
            field_pat,
            Pattern::PatName { pos, .. } if *pos == field.pos
        );
        let field_doc = if is_shorthand {
            docs.text(field.name.as_str().to_owned())
        } else {
            let label = docs.text(format!("{}: ", field.name));
            let pat_doc = print_pattern(docs, printer, field_pat);
            docs.concat([label, pat_doc])
        };
        items.push(printer.with_comments(docs, key, field_doc));
        blanks.push(printer.blank_before().contains(&key));
    }
    print_list(
        docs,
        printer,
        items,
        ListStyle {
            blanks: &blanks,
            ..ListStyle::spaced("{", "}")
        },
    )
}

// Types

#[must_use]
pub(crate) fn print_type(docs: &mut DocArena, printer: &Printer<'_>, ty: &TypeExpr) -> DocId {
    stacker::maybe_grow(64 * 1024, 1024 * 1024, || {
        let key = TriviaKey::pos(b't', ty.pos);
        if is_leaf_type(ty) && printer.has_dangling(key) {
            let edged = printer.move_dangling_to_edges(key);
            let body = print_type_body(docs, &edged, ty);
            let commented = edged.with_comments(docs, key, body);
            return with_type_suffix(docs, ty, commented);
        }
        let body = print_type_body(docs, printer, ty);
        let doc = printer.with_comments(docs, key, body);
        with_type_suffix(docs, ty, doc)
    })
}

const fn is_leaf_type(ty: &TypeExpr) -> bool {
    !ty.is_func && ty.arguments.is_empty() && ty.effects.is_empty()
}

fn with_type_suffix(docs: &mut DocArena, ty: &TypeExpr, printed: DocId) -> DocId {
    if ty.result_from.is_empty() {
        printed
    } else {
        let from_doc = docs.text(format!(" from {}", ty.result_from));
        docs.concat([printed, from_doc])
    }
}

fn print_type_body(docs: &mut DocArena, printer: &Printer<'_>, ty: &TypeExpr) -> DocId {
    if ty.is_tuple {
        let items = ty
            .arguments
            .iter()
            .map(|element| print_type(docs, printer, element))
            .collect();
        return print_list(docs, printer, items, ListStyle::compact("#[", "]"));
    }
    if ty.is_func {
        return print_function_type(docs, printer, ty);
    }
    if !ty.typeof_name.is_empty() {
        return docs.text(format!("typeof {}", ty.typeof_name));
    }
    let mut parts = vec![
        docs.text(ty.name.as_str().to_owned()),
        print_type_arguments(docs, printer, &ty.arguments),
    ];
    if !ty.effects.is_empty() {
        parts.push(printer.print_uses(docs, ty.pos, &ty.effects, false));
    }
    docs.concat(parts)
}

fn print_function_type(docs: &mut DocArena, printer: &Printer<'_>, ty: &TypeExpr) -> DocId {
    let mut items = Vec::with_capacity(ty.arguments.len());
    for (index, arg) in ty.arguments.iter().enumerate() {
        let arg_doc = print_type(docs, printer, arg);
        if let Some(name) = ty.parameter_names.get(index)
            && !name.is_empty()
        {
            let label = docs.text(format!("{name}: "));
            items.push(docs.concat([label, arg_doc]));
        } else {
            items.push(arg_doc);
        }
    }
    let anchor = TriviaKey::pos(b't', ty.pos);
    let parameters = if ty.arguments.is_empty() && printer.has_dangling(anchor) {
        let dangling = printer.print_dangling(docs, anchor);
        printer::print_bracketed(docs, "(", dangling, ")")
    } else {
        print_list(docs, printer, items, ListStyle::compact("(", ")"))
    };
    let mut parts = vec![parameters, docs.static_text(" => ")];
    if let Some(ref result_type) = ty.result {
        parts.push(print_type(docs, printer, result_type));
    }
    if !ty.effects.is_empty() {
        parts.push(printer.print_uses(docs, ty.pos, &ty.effects, false));
    }
    docs.concat(parts)
}
