//! The types dump (`narrac types <path>`, `check/typesdump.nra`)

use std::fmt::Write as _;

use nox_project::modules::quote_dump;
use nox_syntax::arena::{ExprId, PatId, StmtId};
use nox_syntax::ast::{
    Block, Expr, MatchArm, NodeId, Param, Pattern, Pos, Stmt, collect_chain, find_chain_child,
};

use crate::check::check::{BodyInfo, BodyRef, BodyRoot, Checker, find_body_slot};
use crate::check::declsdump::dump_type_string;

/// Formats every checked body's syntax nodes with resolved types, refs, locals, and closures
#[must_use]
pub fn dump(checker: &Checker) -> String {
    let mut out = String::new();
    for body in &checker.bodies {
        let _ = write!(
            out,
            "body module={} {} {}",
            quote_dump(&body.module),
            body.kind,
            body.name
        );
        if !body.type_arguments.is_empty() {
            let parts: Vec<String> = body
                .type_arguments
                .iter()
                .map(|argument| dump_type_string(checker, argument))
                .collect();
            let _ = write!(out, " targs={}", parts.join(","));
        }
        out.push('\n');

        match &body.root {
            BodyRoot::RootFunc(declaration) => {
                write_params(&mut out, checker, body, &declaration.parameters);
                if let Some(block) = &declaration.body {
                    write_block(&mut out, checker, body, block);
                }
            }
            BodyRoot::RootBlock(_, block) => write_block(&mut out, checker, body, block),
            BodyRoot::RootExpr(_, expression) => {
                write_expression(&mut out, checker, body, *expression);
            }
        }
    }
    out
}

fn describe_node_type(checker: &Checker, body_info: &BodyInfo, node_id: NodeId) -> String {
    let slot = find_body_slot(body_info, node_id);
    if slot >= 0
        && let Some(node_type) = &body_info.types[slot]
    {
        return dump_type_string(checker, node_type);
    }
    "-".to_owned()
}

fn qualified_name(module: &str, name: &str) -> String {
    if module.is_empty() {
        name.to_owned()
    } else {
        format!("{module}.{name}")
    }
}

fn describe_ref(checker: &Checker, body_info: &BodyInfo, node_id: NodeId) -> String {
    let slot = find_body_slot(body_info, node_id);
    if slot < 0 {
        return String::new();
    }
    match &body_info.refs[slot] {
        BodyRef::Unresolved => String::new(),
        BodyRef::Local(index) => format!(" local={}", body_info.locals[*index].name),
        BodyRef::Const(index) => {
            let info = &checker.consts[*index];
            format!(" const={}", qualified_name(&info.module, &info.name))
        }
        BodyRef::Function(index) => {
            let info = &checker.functions[*index];
            format!(" func={}", qualified_name(&info.module, &info.name))
        }
        BodyRef::Builtin(index) => {
            format!(" builtin={}", checker.registry.functions[*index].name)
        }
        BodyRef::Constructor(enum_index, variant) => {
            let enum_info = &checker.enums[*enum_index];
            let variant_index = usize::try_from(*variant).unwrap_or(0);
            format!(
                " ctor={}.{}",
                enum_info.name, enum_info.variants[variant_index].name
            )
        }
        BodyRef::Implementation(block, index) => {
            format!(" func={}", describe_implementation(checker, *block, *index))
        }
        BodyRef::TraitFunction(trait_index, name) => {
            format!(" trait={}.{name}", checker.traits[*trait_index].name)
        }
        BodyRef::Distinct(index) => {
            let info = &checker.distincts[*index];
            format!(" distinct={}", qualified_name(&info.module, &info.name))
        }
        BodyRef::Value => " value".to_owned(),
        BodyRef::ConstantParameter(value, open) => {
            if *open {
                " constant=open".to_owned()
            } else {
                format!(" constant={value}")
            }
        }
        BodyRef::Narrow(enum_index, variant_index) => {
            let variant = usize::try_from(*variant_index).unwrap_or(0);
            format!(
                " narrow={}",
                checker.enums[*enum_index].variants[variant].name
            )
        }
    }
}

fn describe_implementation(checker: &Checker, block: i32, index: i32) -> String {
    let implementation = &checker.implementations[block];
    let func_index = usize::try_from(index).unwrap_or(0);
    format!(
        "{}.{}.{}",
        dump_type_string(checker, &implementation.for_type),
        checker.traits[implementation.trait_index].name,
        implementation.functions[func_index].name
    )
}

fn describe_closure(body_info: &BodyInfo, node_id: NodeId) -> String {
    let Some(&index) = body_info.closure_index.get(&node_id) else {
        return String::new();
    };
    let closure = &body_info.closures[index];
    let mut text = String::new();
    if closure.stack {
        text.push_str(" stack");
    }
    if !closure.captures.is_empty() {
        let names: Vec<&str> = closure
            .captures
            .iter()
            .map(|&captured| body_info.locals[captured].name.as_str())
            .collect();
        let _ = write!(text, " captures={}", names.join(","));
    }
    text
}

fn write_node(
    out: &mut String,
    checker: &Checker,
    body_info: &BodyInfo,
    node_id: NodeId,
    pos: Pos,
    kind: &str,
) {
    let attrs = describe_ref(checker, body_info, node_id);
    let text = describe_node_type(checker, body_info, node_id);
    let _ = writeln!(out, "  {}:{} {kind}{attrs} {text}", pos.line, pos.column);
}

fn write_local(out: &mut String, checker: &Checker, body_info: &BodyInfo, node_id: NodeId) {
    let slot = find_body_slot(body_info, node_id);
    if slot < 0 || body_info.declared[slot] < 0 {
        return;
    }
    let local = &body_info.locals[body_info.declared[slot]];
    let flag = if local.is_mutable { " mutable" } else { "" };
    let text = dump_type_string(checker, &local.local_type);
    let _ = writeln!(
        out,
        "  {}:{} local {}{flag} {text}",
        local.pos.line, local.pos.column, local.name
    );
}

fn write_params(out: &mut String, checker: &Checker, body_info: &BodyInfo, parameters: &[Param]) {
    for param in parameters {
        write_local(out, checker, body_info, param.id);
    }
}

fn write_block(out: &mut String, checker: &Checker, body_info: &BodyInfo, block: &Block) {
    for &statement in &block.statements {
        write_statement(out, checker, body_info, statement);
    }
}

fn write_statement(out: &mut String, checker: &Checker, body_info: &BodyInfo, stmt_id: StmtId) {
    match &body_info.arena[stmt_id] {
        Stmt::BlockStmt(block) => write_block(out, checker, body_info, block),
        Stmt::VarStmt(data) => {
            write_local(out, checker, body_info, data.id);
            if let Some(declared_pattern) = data.pattern {
                write_pattern(out, checker, body_info, declared_pattern);
            }
            write_expression(out, checker, body_info, data.value);
        }
        Stmt::AssignStmt { target, value, .. } | Stmt::CompoundAssignStmt { target, value, .. } => {
            write_expression(out, checker, body_info, *target);
            write_expression(out, checker, body_info, *value);
        }
        Stmt::ExprStmt { expression, .. } => {
            write_expression(out, checker, body_info, *expression);
        }
        Stmt::ReturnStmt { value, .. } => {
            if let Some(expression) = value {
                write_expression(out, checker, body_info, *expression);
            }
        }
        Stmt::IfStmt(data) => {
            // `else if` branches are flattened in a loop to keep output linear
            let mut current_condition = data.condition;
            let mut current_then = &data.then;
            let mut current_else = data.or_else;
            loop {
                write_expression(out, checker, body_info, current_condition);
                write_block(out, checker, body_info, current_then);
                if let Some(other) = current_else {
                    if let Stmt::IfStmt(next_data) = &body_info.arena[other] {
                        current_condition = next_data.condition;
                        current_then = &next_data.then;
                        current_else = next_data.or_else;
                        continue;
                    }
                    write_statement(out, checker, body_info, other);
                }
                break;
            }
        }
        Stmt::WhileStmt(data) => {
            write_expression(out, checker, body_info, data.condition);
            write_block(out, checker, body_info, &data.body);
        }
        Stmt::CForStmt(data) => {
            if let Some(declaration) = data.init {
                write_statement(out, checker, body_info, declaration);
            }
            if let Some(loop_condition) = data.condition {
                write_expression(out, checker, body_info, loop_condition);
            }
            write_block(out, checker, body_info, &data.body);
            if let Some(step_statement) = data.step {
                write_statement(out, checker, body_info, step_statement);
            }
        }
        Stmt::ForStmt(data) => {
            if let Some(marker) = &data.reference
                && !marker.index_name.is_empty()
            {
                write_local(out, checker, body_info, marker.index_id);
            }
            write_local(out, checker, body_info, data.id);
            write_expression(out, checker, body_info, data.iterable);
            write_block(out, checker, body_info, &data.body);
        }
        Stmt::YieldStmt(data) => {
            if let Some(bound) = &data.binding {
                write_local(out, checker, body_info, bound.id);
            }
            write_expression(out, checker, body_info, data.value);
        }
        Stmt::BreakStmt { .. } | Stmt::ContinueStmt { .. } => {}
    }
}

fn write_expressions(
    out: &mut String,
    checker: &Checker,
    body_info: &BodyInfo,
    expressions: &[ExprId],
) {
    for &expression in expressions {
        write_expression(out, checker, body_info, expression);
    }
}

fn write_chain(out: &mut String, checker: &Checker, body_info: &BodyInfo, expression: ExprId) {
    // Print chain links outermost-in, then the base, then operands innermost-out
    let links = collect_chain(&body_info.arena, expression);
    for &link in &links {
        match &body_info.arena[link] {
            Expr::FieldExpr { id, pos, .. } => {
                write_node(out, checker, body_info, *id, *pos, "field-expr");
            }
            Expr::IndexExpr { id, pos, .. } => {
                write_node(out, checker, body_info, *id, *pos, "index");
            }
            Expr::CallExpr { id, pos, .. } => {
                write_node(out, checker, body_info, *id, *pos, "call");
            }
            Expr::BinaryExpr { id, pos, .. } => {
                write_node(out, checker, body_info, *id, *pos, "binary");
            }
            _ => {}
        }
    }
    if let Some(&last) = links.last()
        && let Some(base) = find_chain_child(&body_info.arena, last)
    {
        write_expression(out, checker, body_info, base);
    }
    for link in links.into_iter().rev() {
        match &body_info.arena[link] {
            Expr::IndexExpr { index, .. } => write_expression(out, checker, body_info, *index),
            Expr::BinaryExpr { right, .. } => write_expression(out, checker, body_info, *right),
            Expr::CallExpr { data, .. } => {
                for argument in &data.arguments {
                    write_expression(out, checker, body_info, argument.value);
                }
            }
            _ => {}
        }
    }
}

fn write_expression(out: &mut String, checker: &Checker, body_info: &BodyInfo, expr_id: ExprId) {
    match &body_info.arena[expr_id] {
        Expr::IntLit { id, pos, .. } => write_node(out, checker, body_info, *id, *pos, "int"),
        Expr::FloatLit { id, pos, .. } => write_node(out, checker, body_info, *id, *pos, "float"),
        Expr::StringLit { id, pos, .. } => write_node(out, checker, body_info, *id, *pos, "string"),
        Expr::CharLit { id, pos, .. } => write_node(out, checker, body_info, *id, *pos, "char"),
        Expr::BoolLit { id, pos, .. } => write_node(out, checker, body_info, *id, *pos, "bool"),
        Expr::TemplateParts { id, pos, .. } => {
            write_node(out, checker, body_info, *id, *pos, "template-parts");
        }
        Expr::TemplateLit { id, pos, parts } => {
            write_node(out, checker, body_info, *id, *pos, "template");
            write_expressions(out, checker, body_info, parts);
        }
        Expr::Ident { id, pos, .. } => write_node(out, checker, body_info, *id, *pos, "ident"),
        Expr::FieldExpr { .. }
        | Expr::IndexExpr { .. }
        | Expr::CallExpr { .. }
        | Expr::BinaryExpr { .. } => write_chain(out, checker, body_info, expr_id),
        Expr::IsExpr {
            id,
            pos,
            subject,
            pattern,
        } => {
            write_node(out, checker, body_info, *id, *pos, "is");
            write_expression(out, checker, body_info, *subject);
            write_pattern(out, checker, body_info, *pattern);
        }
        Expr::MapLit { id, pos, data } => {
            write_node(out, checker, body_info, *id, *pos, "map");
            write_expressions(out, checker, body_info, &data.keys);
            write_expressions(out, checker, body_info, &data.values);
        }
        Expr::UnaryExpr {
            id, pos, operand, ..
        } => {
            write_node(out, checker, body_info, *id, *pos, "unary");
            write_expression(out, checker, body_info, *operand);
        }
        Expr::AwaitExpr { id, pos, operand } => {
            write_node(out, checker, body_info, *id, *pos, "await");
            write_expression(out, checker, body_info, *operand);
        }
        Expr::AsyncExpr { id, pos, body } => {
            write_node(out, checker, body_info, *id, *pos, "async");
            write_expression(out, checker, body_info, *body);
        }
        Expr::StructLit { id, pos, data } => {
            write_node(out, checker, body_info, *id, *pos, "structlit");
            for field in &data.fields {
                write_expression(out, checker, body_info, field.value);
            }
            if let Some(spread_expression) = data.spread {
                write_expression(out, checker, body_info, spread_expression);
            }
        }
        Expr::ArrayLit {
            id, pos, elements, ..
        } => {
            write_node(out, checker, body_info, *id, *pos, "array");
            write_expressions(out, checker, body_info, elements);
        }
        Expr::MatchExpr { id, pos, data } => {
            write_node(out, checker, body_info, *id, *pos, "match");
            write_expression(out, checker, body_info, data.subject);
            for arm in &data.arms {
                write_arm(out, checker, body_info, arm);
            }
        }
        Expr::BlockExpr { id, pos, block } => {
            write_node(out, checker, body_info, *id, *pos, "blockexpr");
            write_block(out, checker, body_info, block);
        }
        Expr::ArrowExpr { id, pos, data } => {
            let label = format!("arrow{}", describe_closure(body_info, *id));
            write_node(out, checker, body_info, *id, *pos, &label);
            write_params(out, checker, body_info, &data.parameters);
            if let Some(expression_body) = data.body {
                write_expression(out, checker, body_info, expression_body);
            }
            if let Some(block_body) = &data.block {
                write_block(out, checker, body_info, block_body);
            }
        }
    }
}

fn write_arm(out: &mut String, checker: &Checker, body_info: &BodyInfo, arm: &MatchArm) {
    write_pattern(out, checker, body_info, arm.pattern);
    if let Some(guard) = arm.guard {
        write_expression(out, checker, body_info, guard);
    }
    if let Some(body) = arm.body {
        write_expression(out, checker, body_info, body);
    }
    if let Some(block) = &arm.block {
        write_block(out, checker, body_info, block);
    }
}

fn write_pattern(out: &mut String, checker: &Checker, body_info: &BodyInfo, pat_id: PatId) {
    match &body_info.arena[pat_id] {
        Pattern::PatWildcard { id, pos } => {
            write_node(out, checker, body_info, *id, *pos, "pat-wildcard");
        }
        Pattern::PatName { id, pos, .. } => {
            write_node(out, checker, body_info, *id, *pos, "pat-name");
            write_local(out, checker, body_info, *id);
        }
        Pattern::PatCtor { id, pos, data } => {
            write_node(out, checker, body_info, *id, *pos, "pat-ctor");
            for &argument in &data.arguments {
                write_pattern(out, checker, body_info, argument);
            }
        }
        Pattern::PatStruct { id, pos, fields } => {
            write_node(out, checker, body_info, *id, *pos, "pat-struct");
            for field in fields {
                write_pattern(out, checker, body_info, field.pattern);
            }
        }
        Pattern::PatTuple { id, pos, arguments } => {
            write_node(out, checker, body_info, *id, *pos, "pat-tuple");
            for &argument in arguments {
                write_pattern(out, checker, body_info, argument);
            }
        }
        Pattern::PatArray {
            id,
            pos,
            elements,
            rest,
        } => {
            write_node(out, checker, body_info, *id, *pos, "pat-array");
            for &element in elements {
                write_pattern(out, checker, body_info, element);
            }
            if let Some(rest_pattern) = rest {
                write_pattern(out, checker, body_info, *rest_pattern);
            }
        }
        Pattern::PatLit { id, pos, literal } => {
            write_node(out, checker, body_info, *id, *pos, "pat-lit");
            write_expression(out, checker, body_info, *literal);
        }
        Pattern::PatCompare { id, pos, .. } => {
            write_node(out, checker, body_info, *id, *pos, "pat-compare");
        }
        Pattern::PatOr {
            id,
            pos,
            alternatives,
        } => {
            write_node(out, checker, body_info, *id, *pos, "pat-or");
            for &alternative in alternatives {
                write_pattern(out, checker, body_info, alternative);
            }
        }
    }
}
