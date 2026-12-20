//! AST text dump, ported from `syntax/astdump.nra`

use std::sync::Arc;

use smol_str::SmolStr;

use crate::arena::{AstArena, ExprId, PatId, StmtId};
use crate::ast::{
    self, Attribute, Block, Decl, Expr, FieldDecl, File, FuncDecl, MatchArm, Param, Pattern, Pos,
    Stmt, TypeExpr,
};
use crate::lexer;

/// Formats `file`'s imports and declarations into the canonical AST dump used by tests and diagnostics
#[must_use]
pub fn dump(file: &File) -> String {
    let mut out = String::new();
    dump_file(&mut out, file);
    out
}

fn write_indent(out: &mut String, depth: usize) {
    for _ in 0..depth {
        out.push_str("  ");
    }
}

fn write_line(out: &mut String, depth: usize, text: &str) {
    write_indent(out, depth);
    out.push_str(text);
    out.push('\n');
}

fn format_pos(pos: Pos) -> String {
    format!("{}:{}", pos.line, pos.column)
}

fn write_node(out: &mut String, depth: usize, kind: &str, pos: Pos, attributes: &str) {
    use std::fmt::Write as _;

    write_indent(out, depth);
    let _ = writeln!(out, "{kind} {}:{}{attributes}", pos.line, pos.column);
}

fn write_slot(out: &mut String, depth: usize, name: &str, attributes: &str) {
    use std::fmt::Write as _;

    write_indent(out, depth);
    let _ = writeln!(out, ".{name}{attributes}");
}

fn quote_text(text: &str) -> String {
    let escaped = lexer::escape_text(text).replace('"', "\\\"");
    format!("\"{escaped}\"")
}

fn format_string_attr(name: &str, value: &str) -> String {
    format!(" {name}={}", quote_text(value))
}

fn format_label_attr(label: &str) -> String {
    if label.is_empty() {
        return String::new();
    }
    format_string_attr("label", label)
}

fn format_flag(name: &str, enabled: bool) -> String {
    if enabled {
        format!(" {name}")
    } else {
        String::new()
    }
}

fn format_list_attr(name: &str, values: &[SmolStr]) -> String {
    if values.is_empty() {
        return String::new();
    }
    let joined = values
        .iter()
        .map(SmolStr::as_str)
        .collect::<Vec<_>>()
        .join(",");
    format!(" {name}={joined}")
}

fn dump_file(out: &mut String, file: &File) {
    write_line(out, 0, "file");
    if !file.imports.is_empty() {
        write_slot(out, 1, "imports", "");
        for import_decl in &file.imports {
            let alias = if import_decl.alias.is_empty() {
                String::new()
            } else {
                format_string_attr("alias", &import_decl.alias)
            };
            let names: Vec<SmolStr> = import_decl
                .names
                .iter()
                .map(|item| {
                    if item.local == item.name {
                        item.name.clone()
                    } else {
                        SmolStr::new(format!("{} as {}", item.name, item.local))
                    }
                })
                .collect();
            let attrs = format!(
                "{alias}{}{}",
                format_list_attr("names", &names),
                format_string_attr("path", &import_decl.path)
            );
            write_node(out, 2, "import", import_decl.pos, &attrs);
        }
    }
    if !file.declarations.is_empty() {
        write_slot(out, 1, "decls", "");
        for declaration in file.declarations.iter() {
            dump_decl(out, &file.arena, 2, declaration);
        }
    }
}

fn dump_types_slot(
    out: &mut String,
    depth: usize,
    name: &str,
    attributes: &str,
    types: &[TypeExpr],
) {
    if types.is_empty() {
        return;
    }
    write_slot(out, depth, name, attributes);
    for type_expr in types {
        dump_type(out, depth + 1, type_expr);
    }
}

fn dump_type_slot(out: &mut String, depth: usize, name: &str, maybe_type: Option<&TypeExpr>) {
    if let Some(type_expr) = maybe_type {
        write_slot(out, depth, name, "");
        dump_type(out, depth + 1, type_expr);
    }
}

fn format_from_attr(name: &str) -> String {
    if name.is_empty() {
        return String::new();
    }
    format_string_attr("from", name)
}

fn dump_type(out: &mut String, depth: usize, type_expr: &TypeExpr) {
    stacker::maybe_grow(64 * 1024, 1024 * 1024, || {
        let name = if !type_expr.typeof_name.is_empty() {
            format_string_attr("typeof", &type_expr.typeof_name)
        } else if type_expr.name.is_empty() {
            String::new()
        } else {
            format_string_attr("name", &type_expr.name)
        };
        let attrs = format!(
            "{name}{}{}{}{}{}{}",
            format_flag("const", type_expr.is_constant),
            format_flag("func", type_expr.is_func),
            format_flag("tuple", type_expr.is_tuple),
            format_list_attr("uses", &type_expr.effects),
            format_from_attr(&type_expr.result_from),
            ""
        );
        write_node(out, depth, "type", type_expr.pos, &attrs);
        dump_types_slot(out, depth + 1, "args", "", &type_expr.arguments);
        if let Some(result) = &type_expr.result {
            write_slot(out, depth + 1, "result", "");
            dump_type(out, depth + 2, result);
        }
    });
}

fn dump_parameters(out: &mut String, arena: &AstArena, depth: usize, parameters: &[Param]) {
    if parameters.is_empty() {
        return;
    }
    write_slot(out, depth, "params", "");
    for parameter in parameters {
        let attrs = format!(
            "{}{}{}",
            format_string_attr("name", &parameter.name),
            format_flag("mutable", parameter.is_mutable),
            format_flag("escaping", parameter.escaping)
        );
        write_node(out, depth + 1, "param", parameter.pos, &attrs);
        dump_type_slot(out, depth + 2, "type", parameter.ty.as_ref());
        dump_expr_slot(out, arena, depth + 2, "default", parameter.default);
    }
}

fn dump_block_slot(
    out: &mut String,
    arena: &AstArena,
    depth: usize,
    name: &str,
    maybe_block: Option<&Block>,
) {
    if let Some(block) = maybe_block {
        write_slot(out, depth, name, "");
        dump_block(out, arena, depth + 1, block);
    }
}

fn dump_expr_slot(
    out: &mut String,
    arena: &AstArena,
    depth: usize,
    name: &str,
    maybe_expr: Option<ExprId>,
) {
    if let Some(expression) = maybe_expr {
        write_slot(out, depth, name, "");
        dump_expr(out, arena, depth + 1, expression);
    }
}

fn dump_pattern_slot(
    out: &mut String,
    arena: &AstArena,
    depth: usize,
    name: &str,
    maybe_pattern: Option<PatId>,
) {
    if let Some(pattern) = maybe_pattern {
        write_slot(out, depth, name, "");
        dump_pattern(out, arena, depth + 1, pattern);
    }
}

fn dump_bounds(
    out: &mut String,
    depth: usize,
    type_parameters: &[SmolStr],
    bounds: &[Vec<TypeExpr>],
) {
    for (index, trait_bounds) in bounds.iter().enumerate() {
        if !trait_bounds.is_empty() && index < type_parameters.len() {
            dump_types_slot(
                out,
                depth,
                "bound",
                &format_string_attr("param", &type_parameters[index]),
                trait_bounds,
            );
        }
    }
}

fn dump_func(out: &mut String, arena: &AstArena, depth: usize, func_decl: &FuncDecl) {
    let attrs = format!(
        "{}{}{}{}{}{}{}{}",
        format_string_attr("name", &func_decl.name),
        format_flag("export", func_decl.exported),
        format_flag("generator", func_decl.generator),
        format_flag("async", func_decl.is_async),
        format_list_attr("typeParams", &func_decl.type_parameters),
        format_list_attr("effectParams", &func_decl.effect_parameters),
        format_list_attr("constParams", &func_decl.constant_parameters),
        format_list_attr("uses", &func_decl.effects)
    );
    write_node(out, depth, "func", func_decl.pos, &attrs);
    dump_bounds(
        out,
        depth + 1,
        &func_decl.type_parameters,
        &func_decl.bounds,
    );
    dump_parameters(out, arena, depth + 1, &func_decl.parameters);
    dump_type_slot(out, depth + 1, "result", func_decl.result.as_ref());
    if !func_decl.requires.is_empty() {
        write_slot(out, depth + 1, "requires", "");
        for &condition in &func_decl.requires {
            dump_expr(out, arena, depth + 2, condition);
        }
    }
    if !func_decl.ensures.is_empty() {
        write_slot(out, depth + 1, "ensures", "");
        for &pattern in &func_decl.ensures {
            dump_pattern(out, arena, depth + 2, pattern);
        }
    }
    dump_block_slot(out, arena, depth + 1, "body", func_decl.body.as_ref());
}

fn dump_attribute_slots(out: &mut String, depth: usize, attributes: &[Attribute]) {
    for attribute in attributes {
        write_slot(out, depth, &attribute.name, "");
        write_node(out, depth + 1, "attribute", attribute.pos, "");
        for argument in &attribute.arguments {
            if let Some(written) = &argument.text {
                write_node(
                    out,
                    depth + 2,
                    "arg",
                    argument.pos,
                    &format_string_attr("text", written),
                );
                continue;
            }
            let attrs = format!(
                "{}{}{}",
                format_string_attr("name", &argument.name),
                format_string_attr("type", &argument.type_name),
                format_string_attr("variant", &argument.variant)
            );
            write_node(out, depth + 2, "arg", argument.pos, &attrs);
        }
    }
}

fn dump_funcs_slot(out: &mut String, arena: &AstArena, depth: usize, functions: &[Arc<FuncDecl>]) {
    if functions.is_empty() {
        return;
    }
    write_slot(out, depth, "funcs", "");
    for func_decl in functions {
        dump_func(out, arena, depth + 1, func_decl);
        dump_attribute_slots(out, depth + 2, &func_decl.attributes);
    }
}

fn dump_fields(out: &mut String, arena: &AstArena, depth: usize, fields: &[FieldDecl]) {
    for field in fields {
        write_node(
            out,
            depth,
            "field",
            field.pos,
            &format_string_attr("name", &field.name),
        );
        write_slot(out, depth + 1, "type", "");
        dump_type(out, depth + 2, &field.ty);
        dump_expr_slot(out, arena, depth + 1, "default", field.default);
    }
}

fn dump_decl(out: &mut String, arena: &AstArena, depth: usize, declaration: &Decl) {
    match declaration {
        Decl::Func(func_decl) => {
            dump_func(out, arena, depth, func_decl);
            dump_attribute_slots(out, depth + 1, &func_decl.attributes);
            if let Some(block) = &func_decl.extern_block {
                write_slot(out, depth + 1, "externBlock", "");
                write_node(
                    out,
                    depth + 2,
                    "extern",
                    block.pos,
                    &format_string_attr("library", &block.library),
                );
            }
        }
        Decl::Const(const_decl) => {
            let attrs = format!(
                "{}{}",
                format_string_attr("name", &const_decl.name),
                format_flag("export", const_decl.exported)
            );
            write_node(out, depth, "const", const_decl.pos, &attrs);
            dump_type_slot(out, depth + 1, "type", const_decl.ty.as_ref());
            dump_expr_slot(out, arena, depth + 1, "value", Some(const_decl.value));
        }
        Decl::Struct(struct_decl) => {
            let attrs = format!(
                "{}{}{}{}{}",
                format_string_attr("name", &struct_decl.name),
                format_flag("export", struct_decl.exported),
                format_flag("opaque", struct_decl.opaque),
                format_list_attr("typeParams", &struct_decl.type_parameters),
                format_list_attr("constParams", &struct_decl.constant_parameters)
            );
            write_node(out, depth, "struct", struct_decl.pos, &attrs);
            dump_bounds(
                out,
                depth + 1,
                &struct_decl.type_parameters,
                &struct_decl.bounds,
            );
            dump_types_slot(
                out,
                depth + 1,
                "implements",
                "",
                &struct_decl.implementations,
            );
            dump_types_slot(out, depth + 1, "derives", "", &struct_decl.derived);
            if !struct_decl.fields.is_empty() {
                write_slot(out, depth + 1, "fields", "");
                dump_fields(out, arena, depth + 2, &struct_decl.fields);
            }
        }
        Decl::Enum(enum_decl) => {
            let attrs = format!(
                "{}{}{}",
                format_string_attr("name", &enum_decl.name),
                format_flag("export", enum_decl.exported),
                format_list_attr("typeParams", &enum_decl.type_parameters)
            );
            write_node(out, depth, "enum", enum_decl.pos, &attrs);
            dump_bounds(
                out,
                depth + 1,
                &enum_decl.type_parameters,
                &enum_decl.bounds,
            );
            dump_types_slot(out, depth + 1, "implements", "", &enum_decl.implementations);
            dump_types_slot(out, depth + 1, "derives", "", &enum_decl.derived);
            if !enum_decl.variants.is_empty() {
                write_slot(out, depth + 1, "variants", "");
                for variant in &enum_decl.variants {
                    write_node(
                        out,
                        depth + 2,
                        "variant",
                        variant.pos,
                        &format_string_attr("name", &variant.name),
                    );
                    dump_fields(out, arena, depth + 3, &variant.fields);
                }
            }
        }
        Decl::Distinct(distinct_decl) => {
            let attrs = format!(
                "{}{}{}",
                format_string_attr("name", &distinct_decl.name),
                format_flag("export", distinct_decl.exported),
                format_flag("opaque", distinct_decl.opaque)
            );
            write_node(out, depth, "distinct", distinct_decl.pos, &attrs);
            dump_type_slot(out, depth + 1, "base", Some(&distinct_decl.base));
            dump_types_slot(
                out,
                depth + 1,
                "implements",
                "",
                &distinct_decl.implementations,
            );
            dump_types_slot(out, depth + 1, "derives", "", &distinct_decl.derived);
            if !distinct_decl.refinement.is_empty() {
                write_slot(out, depth + 1, "refinement", "");
                for &pattern in &distinct_decl.refinement {
                    dump_pattern(out, arena, depth + 2, pattern);
                }
            }
        }
        Decl::Alias(alias_decl) => {
            let attrs = format!(
                "{}{}{}",
                format_string_attr("name", &alias_decl.name),
                format_flag("export", alias_decl.exported),
                format_list_attr("typeParams", &alias_decl.type_parameters)
            );
            write_node(out, depth, "alias", alias_decl.pos, &attrs);
            dump_type_slot(out, depth + 1, "body", Some(&alias_decl.body));
        }
        Decl::Test(test_decl) => {
            write_node(
                out,
                depth,
                "test",
                test_decl.pos,
                &format_string_attr("name", &test_decl.name),
            );
            dump_block_slot(out, arena, depth + 1, "body", Some(&test_decl.body));
        }
        Decl::Trait(trait_decl) => {
            let attrs = format!(
                "{}{}",
                format_string_attr("name", &trait_decl.name),
                format_flag("export", trait_decl.exported)
            );
            write_node(out, depth, "trait", trait_decl.pos, &attrs);
            dump_funcs_slot(out, arena, depth + 1, &trait_decl.functions);
        }
        Decl::Impl(impl_decl) => {
            write_node(out, depth, "impl", impl_decl.pos, "");
            dump_type_slot(out, depth + 1, "trait", Some(&impl_decl.trait_type));
            dump_type_slot(out, depth + 1, "type", Some(&impl_decl.ty));
            dump_funcs_slot(out, arena, depth + 1, &impl_decl.functions);
        }
    }
}

fn dump_block(out: &mut String, arena: &AstArena, depth: usize, block: &Block) {
    stacker::maybe_grow(64 * 1024, 1024 * 1024, || {
        if let Some(keyword_pos) = block.keyword_pos {
            write_node(out, depth, "block", keyword_pos, " unsafe");
        } else {
            write_node(out, depth, "block", block.pos, "");
        }
        for &statement in &block.statements {
            dump_stmt(out, arena, depth + 1, statement);
        }
    });
}

fn dump_stmt(out: &mut String, arena: &AstArena, depth: usize, statement_id: StmtId) {
    stacker::maybe_grow(64 * 1024, 1024 * 1024, || match &arena[statement_id] {
        Stmt::BlockStmt(block) => dump_block(out, arena, depth, block),
        Stmt::VarStmt(data) => {
            let name_attr = if data.name.is_empty() {
                String::new()
            } else {
                format_string_attr("name", &data.name)
            };
            let attrs = format!("{}{name_attr}", format_flag("let", data.is_mutable));
            write_node(out, depth, "var", data.pos, &attrs);
            dump_pattern_slot(out, arena, depth + 1, "pattern", data.pattern);
            dump_type_slot(out, depth + 1, "type", data.ty.as_ref());
            dump_expr_slot(out, arena, depth + 1, "value", Some(data.value));
        }
        Stmt::AssignStmt { pos, target, value } => {
            write_node(out, depth, "assign", *pos, "");
            dump_expr_slot(out, arena, depth + 1, "target", Some(*target));
            dump_expr_slot(out, arena, depth + 1, "value", Some(*value));
        }
        Stmt::CompoundAssignStmt {
            pos,
            target,
            operator,
            value,
        } => {
            write_node(
                out,
                depth,
                "compound",
                *pos,
                &format_string_attr("op", operator),
            );
            dump_expr_slot(out, arena, depth + 1, "target", Some(*target));
            dump_expr_slot(out, arena, depth + 1, "value", Some(*value));
        }
        Stmt::ExprStmt { pos, expression } => {
            write_node(out, depth, "exprstmt", *pos, "");
            dump_expr(out, arena, depth + 1, *expression);
        }
        Stmt::ReturnStmt { pos, value } => {
            write_node(out, depth, "return", *pos, "");
            if let Some(returned) = *value {
                dump_expr(out, arena, depth + 1, returned);
            }
        }
        Stmt::IfStmt(_) => {
            let mut current = statement_id;
            let mut current_depth = depth;
            while let Stmt::IfStmt(data) = &arena[current] {
                write_node(out, current_depth, "if", data.pos, "");
                dump_expr_slot(out, arena, current_depth + 1, "cond", Some(data.condition));
                dump_block_slot(out, arena, current_depth + 1, "then", Some(&data.then));
                let Some(rest) = data.or_else else {
                    break;
                };
                write_slot(out, current_depth + 1, "else", "");
                if matches!(arena[rest], Stmt::IfStmt(_)) {
                    current = rest;
                    current_depth += 2;
                } else {
                    dump_stmt(out, arena, current_depth + 2, rest);
                    break;
                }
            }
        }
        Stmt::WhileStmt(data) => {
            write_node(
                out,
                depth,
                "while",
                data.pos,
                &format_label_attr(&data.label),
            );
            dump_expr_slot(out, arena, depth + 1, "cond", Some(data.condition));
            dump_block_slot(out, arena, depth + 1, "body", Some(&data.body));
        }
        Stmt::CForStmt(data) => {
            write_node(
                out,
                depth,
                "cfor",
                data.pos,
                &format_label_attr(&data.label),
            );
            if let Some(declaration) = data.init {
                write_slot(out, depth + 1, "init", "");
                dump_stmt(out, arena, depth + 2, declaration);
            }
            dump_expr_slot(out, arena, depth + 1, "cond", data.condition);
            if let Some(step_stmt) = data.step {
                write_slot(out, depth + 1, "step", "");
                dump_stmt(out, arena, depth + 2, step_stmt);
            }
            dump_block_slot(out, arena, depth + 1, "body", Some(&data.body));
        }
        Stmt::ForStmt(data) => {
            let mut reference_attr = String::new();
            if let Some(marker) = &data.reference {
                reference_attr.push_str(" mutable");
                if !marker.index_name.is_empty() {
                    reference_attr.push_str(&format_string_attr("index", &marker.index_name));
                }
            }
            let attrs = format!(
                "{}{reference_attr}{}{}",
                format_string_attr("name", &data.name),
                format_flag("await", data.await_pos.is_some()),
                format_label_attr(&data.label)
            );
            write_node(out, depth, "for", data.pos, &attrs);
            dump_expr_slot(out, arena, depth + 1, "iter", Some(data.iterable));
            dump_block_slot(out, arena, depth + 1, "body", Some(&data.body));
        }
        Stmt::BreakStmt { pos, label } => {
            write_node(out, depth, "break", *pos, &format_label_attr(label));
        }
        Stmt::ContinueStmt { pos, label } => {
            write_node(out, depth, "continue", *pos, &format_label_attr(label));
        }
        Stmt::YieldStmt(data) => {
            let binding_attr = data.binding.as_ref().map_or_else(String::new, |bound| {
                format!(
                    "{}{}",
                    format_flag("let", bound.is_mutable),
                    format_string_attr("name", &bound.name)
                )
            });
            let attrs = format!("{}{binding_attr}", format_flag("delegate", data.delegate));
            write_node(out, depth, "yield", data.pos, &attrs);
            dump_expr(out, arena, depth + 1, data.value);
        }
    });
}

fn dump_chain(out: &mut String, arena: &AstArena, depth: usize, root: ExprId) {
    let links = ast::collect_chain(arena, root);
    let mut depths = Vec::with_capacity(links.len());
    let mut current_depth = depth;
    for &link_id in &links {
        depths.push(current_depth);
        match &arena[link_id] {
            Expr::FieldExpr { pos, name, .. } => {
                write_node(
                    out,
                    current_depth,
                    "field-expr",
                    *pos,
                    &format_string_attr("name", name),
                );
                current_depth += 1;
            }
            Expr::IndexExpr { pos, .. } => {
                write_node(out, current_depth, "index", *pos, "");
                write_slot(out, current_depth + 1, "target", "");
                current_depth += 2;
            }
            Expr::CallExpr { pos, data, .. } => {
                write_node(
                    out,
                    current_depth,
                    "call",
                    *pos,
                    &format_flag("tagged", ast::is_tagged_arguments(arena, &data.arguments)),
                );
                write_slot(out, current_depth + 1, "callee", "");
                current_depth += 2;
            }
            Expr::BinaryExpr { pos, operator, .. } => {
                write_node(
                    out,
                    current_depth,
                    "binary",
                    *pos,
                    &format_string_attr("op", operator),
                );
                write_slot(out, current_depth + 1, "left", "");
                current_depth += 2;
            }
            _ => {}
        }
    }
    if let Some(&last) = links.last()
        && let Some(base) = ast::find_chain_child(arena, last)
    {
        dump_expr(out, arena, current_depth, base);
    }
    for (&link_id, link_depth) in links.iter().zip(depths).rev() {
        match &arena[link_id] {
            Expr::IndexExpr { index, .. } => {
                dump_expr_slot(out, arena, link_depth + 1, "index", Some(*index));
            }
            Expr::CallExpr { data, .. } => {
                dump_types_slot(out, link_depth + 1, "typeargs", "", &data.type_arguments);
                if !data.arguments.is_empty() {
                    write_slot(out, link_depth + 1, "args", "");
                    for argument in &data.arguments {
                        let name_attr =
                            argument.name.as_ref().map_or_else(String::new, |arg_name| {
                                format_string_attr("name", arg_name)
                            });
                        write_line(
                            out,
                            link_depth + 2,
                            &format!(
                                "arg{name_attr}{}",
                                format_flag("mutable", argument.is_mutable)
                            ),
                        );
                        dump_expr(out, arena, link_depth + 3, argument.value);
                    }
                }
            }
            Expr::BinaryExpr { right, .. } => {
                dump_expr_slot(out, arena, link_depth + 1, "right", Some(*right));
            }
            _ => {}
        }
    }
}

fn dump_expr(out: &mut String, arena: &AstArena, depth: usize, expr_id: ExprId) {
    stacker::maybe_grow(64 * 1024, 1024 * 1024, || match &arena[expr_id] {
        Expr::IntLit { pos, text, .. } => {
            write_node(out, depth, "int", *pos, &format_string_attr("text", text));
        }
        Expr::FloatLit { pos, text, .. } => {
            write_node(out, depth, "float", *pos, &format_string_attr("text", text));
        }
        Expr::StringLit {
            pos, value, end, ..
        } => {
            let attrs = format!(
                "{} end={}",
                format_string_attr("value", value),
                format_pos(*end)
            );
            write_node(out, depth, "string", *pos, &attrs);
        }
        Expr::CharLit { pos, value, .. } => {
            write_node(
                out,
                depth,
                "char",
                *pos,
                &format_string_attr("value", value),
            );
        }
        Expr::BoolLit { pos, value, .. } => {
            let text = if *value { "true" } else { "false" };
            write_node(out, depth, "bool", *pos, &format!(" value={text}"));
        }
        Expr::TemplateLit { pos, parts, .. } => {
            write_node(out, depth, "template", *pos, "");
            for &part in parts {
                dump_expr(out, arena, depth + 1, part);
            }
        }
        Expr::TemplateParts { pos, parts, .. } => {
            write_node(out, depth, "template-parts", *pos, "");
            for part in parts {
                write_line(
                    out,
                    depth + 1,
                    &format!(
                        "part {}{}",
                        format_pos(part.pos),
                        format_string_attr("raw", &part.raw)
                    ),
                );
            }
        }
        Expr::Ident { pos, name, .. } => {
            write_node(out, depth, "ident", *pos, &format_string_attr("name", name));
        }
        Expr::FieldExpr { .. }
        | Expr::IndexExpr { .. }
        | Expr::CallExpr { .. }
        | Expr::BinaryExpr { .. } => dump_chain(out, arena, depth, expr_id),
        Expr::IsExpr {
            pos,
            subject,
            pattern,
            ..
        } => {
            write_node(out, depth, "is", *pos, "");
            dump_expr_slot(out, arena, depth + 1, "subject", Some(*subject));
            dump_pattern_slot(out, arena, depth + 1, "pattern", Some(*pattern));
        }
        Expr::MapLit { pos, data, .. } => {
            write_node(out, depth, "map", *pos, "");
            dump_types_slot(out, depth + 1, "typeargs", "", &data.type_arguments);
            for (&key, &value) in data.keys.iter().zip(data.values.iter()) {
                dump_expr_slot(out, arena, depth + 1, "key", Some(key));
                dump_expr_slot(out, arena, depth + 1, "val", Some(value));
            }
        }
        Expr::UnaryExpr {
            pos,
            operator,
            operand,
            ..
        } => {
            write_node(
                out,
                depth,
                "unary",
                *pos,
                &format_string_attr("op", operator),
            );
            dump_expr(out, arena, depth + 1, *operand);
        }
        Expr::StructLit { pos, data, .. } => {
            let type_attr = if data.type_name.is_empty() {
                String::new()
            } else {
                format_string_attr("type", &data.type_name)
            };
            write_node(out, depth, "structlit", *pos, &type_attr);
            dump_types_slot(out, depth + 1, "typeargs", "", &data.type_arguments);
            dump_expr_slot(out, arena, depth + 1, "spread", data.spread);
            if !data.fields.is_empty() {
                write_slot(out, depth + 1, "fields", "");
                for field in &data.fields {
                    let attrs = format!(
                        "{}{}",
                        format_string_attr("name", &field.name),
                        format_flag("shorthand", field.is_shorthand)
                    );
                    write_node(out, depth + 2, "init", field.pos, &attrs);
                    dump_expr(out, arena, depth + 3, field.value);
                }
            }
        }
        Expr::ArrayLit {
            pos,
            elements,
            is_tuple,
            ..
        } => {
            write_node(out, depth, "array", *pos, &format_flag("tuple", *is_tuple));
            for &element in elements {
                dump_expr(out, arena, depth + 1, element);
            }
        }
        Expr::MatchExpr { pos, data, .. } => {
            write_node(out, depth, "match", *pos, "");
            dump_expr_slot(out, arena, depth + 1, "subject", Some(data.subject));
            if !data.arms.is_empty() {
                write_slot(out, depth + 1, "arms", "");
                for arm in &data.arms {
                    dump_arm(out, arena, depth + 2, arm);
                }
            }
        }
        Expr::BlockExpr { pos, block, .. } => {
            write_node(out, depth, "blockexpr", *pos, "");
            dump_block(out, arena, depth + 1, block);
        }
        Expr::ArrowExpr { pos, data, .. } => {
            write_node(out, depth, "arrow", *pos, "");
            dump_parameters(out, arena, depth + 1, &data.parameters);
            dump_type_slot(out, depth + 1, "result", data.result.as_ref());
            dump_expr_slot(out, arena, depth + 1, "body", data.body);
            dump_block_slot(out, arena, depth + 1, "block", data.block.as_ref());
        }
        Expr::AwaitExpr { pos, operand, .. } => {
            write_node(out, depth, "await", *pos, "");
            dump_expr(out, arena, depth + 1, *operand);
        }
        Expr::AsyncExpr { pos, body, .. } => {
            write_node(out, depth, "async", *pos, "");
            dump_expr(out, arena, depth + 1, *body);
        }
    });
}

fn dump_arm(out: &mut String, arena: &AstArena, depth: usize, arm: &MatchArm) {
    write_node(out, depth, "arm", arm.pos, "");
    dump_pattern_slot(out, arena, depth + 1, "pattern", Some(arm.pattern));
    dump_expr_slot(out, arena, depth + 1, "guard", arm.guard);
    dump_expr_slot(out, arena, depth + 1, "body", arm.body);
    dump_block_slot(out, arena, depth + 1, "block", arm.block.as_ref());
}

fn dump_pattern(out: &mut String, arena: &AstArena, depth: usize, pattern_id: PatId) {
    stacker::maybe_grow(64 * 1024, 1024 * 1024, || match &arena[pattern_id] {
        Pattern::PatWildcard { pos, .. } => write_node(out, depth, "pat-wildcard", *pos, ""),
        Pattern::PatName { pos, name, .. } => {
            write_node(
                out,
                depth,
                "pat-name",
                *pos,
                &format_string_attr("name", name),
            );
        }
        Pattern::PatCtor { pos, data, .. } => {
            let enum_attr = if data.enum_name.is_empty() {
                String::new()
            } else {
                format_string_attr("enum", &data.enum_name)
            };
            let attrs = format!(
                "{enum_attr}{}{}",
                format_string_attr("name", &data.name),
                format_flag("bare", data.bare)
            );
            write_node(out, depth, "pat-ctor", *pos, &attrs);
            for &argument in &data.arguments {
                dump_pattern(out, arena, depth + 1, argument);
            }
        }
        Pattern::PatStruct { pos, fields, .. } => {
            write_node(out, depth, "pat-struct", *pos, "");
            for field in fields {
                write_node(
                    out,
                    depth + 1,
                    "fieldpat",
                    field.pos,
                    &format_string_attr("name", &field.name),
                );
                dump_pattern(out, arena, depth + 2, field.pattern);
            }
        }
        Pattern::PatTuple { pos, arguments, .. } => {
            write_node(out, depth, "pat-tuple", *pos, "");
            for &argument in arguments {
                dump_pattern(out, arena, depth + 1, argument);
            }
        }
        Pattern::PatArray {
            pos,
            elements,
            rest,
            ..
        } => {
            write_node(out, depth, "pat-array", *pos, "");
            for &element in elements {
                dump_pattern(out, arena, depth + 1, element);
            }
            dump_pattern_slot(out, arena, depth + 1, "rest", *rest);
        }
        Pattern::PatLit { pos, literal, .. } => {
            write_node(out, depth, "pat-lit", *pos, "");
            dump_expr(out, arena, depth + 1, *literal);
        }
        Pattern::PatOr {
            pos, alternatives, ..
        } => {
            write_node(out, depth, "pat-or", *pos, "");
            for &alternative in alternatives {
                dump_pattern(out, arena, depth + 1, alternative);
            }
        }
        Pattern::PatCompare {
            pos,
            operator,
            bound,
            ..
        } => {
            write_node(
                out,
                depth,
                "pat-compare",
                *pos,
                &format_string_attr("op", operator),
            );
            dump_expr(out, arena, depth + 1, *bound);
        }
    });
}
