//! Type and parameter-name inlay hints (`textDocument/inlayHint`) for Narra

use lsp_types::{InlayHint, InlayHintKind, InlayHintLabel, Position, Range};
use nox_check::check::check::{self, BodyInfo, BodyRef, Checker};
use nox_check::check::scopes;
use nox_check::std::builtins::StdFunc;
use nox_check::std::stdlib;
use nox_check::types::Type;
use nox_db::{Analysis, Cancellable, uri};
use nox_project::modules::{Package, SourceModule};
use nox_syntax::arena::{AstArena, ExprId};
use nox_syntax::ast::{Decl, Expr, NodeId, Param, Pos};
use nox_syntax::line_index::{LineIndex, PositionEncoding};
use smol_str::SmolStr;

use crate::sites::{self, Site, SiteKind};
use crate::{convert, query};

struct HintContext<'a> {
    line_index: &'a LineIndex,
    text: &'a str,
    range: Range,
    encoding: PositionEncoding,
}

impl HintContext<'_> {
    fn hint_at(&self, pos: Pos, label: String, kind: InlayHintKind) -> Option<InlayHint> {
        let position = convert::to_lsp_position(self.line_index, self.text, pos, self.encoding);
        if !position_in_range(position, self.range) {
            return None;
        }
        Some(InlayHint {
            position,
            label: InlayHintLabel::String(label),
            kind: Some(kind),
            text_edits: None,
            tooltip: None,
            padding_left: None,
            padding_right: None,
            data: None,
        })
    }
}

/// Returns type and parameter-name inlay hints for `uri` using the cached [`nox_db::CheckedProgram`]
///
/// # Errors
/// Returns [`nox_db::Cancelled`] if a newer edit superseded `analysis`
pub fn inlay_hints(
    analysis: &Analysis,
    uri: &str,
    range: Range,
    encoding: PositionEncoding,
) -> Cancellable<Option<Vec<InlayHint>>> {
    let Some(path) = uri::uri_to_path(uri) else {
        return Ok(None);
    };
    let Some(Ok(program)) = analysis.program_for_document(uri)? else {
        return Ok(None);
    };
    analysis.run_cancellable(|| {
        let is_cancelled = || analysis.is_cancelled();
        let interrupt = || analysis.interrupt();
        let cached = query::cached_package_views_for(&program, &is_cancelled, &interrupt);
        if let Some(view) = cached.view_for_source(&program, &path) {
            let context = HintContext {
                line_index: view.line_index.as_ref(),
                text: &view.module.parsed.text,
                range,
                encoding,
            };
            return Some(collect_hints(
                &program.checker,
                view.module,
                &view.sites,
                &context,
            ));
        }
        collect_hints_from_package(&program.checker, &program.package, &path, range, encoding)
    })
}

/// Returns type and parameter-name inlay hints for `uri` within `range`
///
/// # Errors
/// Returns [`nox_db::Cancelled`] if a newer edit superseded `analysis`
#[cfg(test)]
pub(crate) fn inlay_hints_with_checker(
    analysis: &Analysis,
    checker: &Checker,
    uri: &str,
    range: Range,
    encoding: PositionEncoding,
) -> Cancellable<Option<Vec<InlayHint>>> {
    let Some(path) = uri::uri_to_path(uri) else {
        return Ok(None);
    };
    let Some(Ok(package)) = analysis.load_document_package(uri)? else {
        return Ok(None);
    };
    analysis
        .run_cancellable(|| collect_hints_from_package(checker, &package, &path, range, encoding))
}

fn collect_hints_from_package(
    checker: &Checker,
    package: &Package,
    path: &str,
    range: Range,
    encoding: PositionEncoding,
) -> Option<Vec<InlayHint>> {
    let module = package.modules.iter().find(|m| m.source == path)?;
    let sites = sites::collect_sites(&module.parsed.ast, &module.parsed.tokens);
    let context = HintContext {
        line_index: module.parsed.line_index(),
        text: &module.parsed.text,
        range,
        encoding,
    };
    Some(collect_hints(checker, module, &sites, &context))
}

fn collect_hints(
    checker: &Checker,
    module: &SourceModule,
    sites: &[Site],
    context: &HintContext<'_>,
) -> Vec<InlayHint> {
    let arena = &module.parsed.ast.arena;
    let bodies: Vec<&BodyInfo> = checker
        .bodies
        .iter()
        .filter(|body| body.module == module.path && body.type_arguments.is_empty())
        .collect();
    let mut hints = Vec::new();

    for site in sites {
        match site.kind {
            SiteKind::DeclarationSite if site.member < 0 => {
                if let Some(hint) = const_declaration_hint(checker, module, site, context) {
                    hints.push(hint);
                }
            }
            SiteKind::LocalSite => {
                if let Some(hint) = local_binding_hint(checker, &bodies, site, context) {
                    hints.push(hint);
                }
            }
            SiteKind::ExpressionSite => {
                if let Some(expr_id) = site.expression
                    && let Expr::CallExpr { id, data, .. } = &arena[expr_id]
                    && !module.parsed.ast.facts.tagged_calls.contains(id)
                {
                    collect_call_argument_hints(
                        checker,
                        arena,
                        &bodies,
                        &module.path,
                        *id,
                        data.callee,
                        &data.arguments,
                        context,
                        &mut hints,
                    );
                }
            }
            _ => {}
        }
    }

    hints.sort_by_key(|hint| (hint.position.line, hint.position.character));
    hints
}

#[expect(
    clippy::too_many_arguments,
    reason = "call-site hint collection passes call AST pieces and HintContext directly"
)]
fn collect_call_argument_hints(
    checker: &Checker,
    arena: &AstArena,
    bodies: &[&BodyInfo],
    module_path: &str,
    call_id: NodeId,
    callee: ExprId,
    arguments: &[nox_syntax::ast::Arg],
    context: &HintContext<'_>,
    hints: &mut Vec<InlayHint>,
) {
    let param_names =
        resolve_call_parameter_names(checker, arena, bodies, module_path, call_id, callee);
    for (index, argument) in arguments.iter().enumerate() {
        if argument.name.is_some() {
            break;
        }
        let Some(param_name) = param_names.get(index) else {
            break;
        };
        if param_name.is_empty()
            || param_name == "_"
            || matches_param_trivially(arena, argument.value, param_name)
        {
            continue;
        }
        if let Some(hint) = context.hint_at(
            argument.pos,
            format!("{param_name}: "),
            InlayHintKind::PARAMETER,
        ) {
            hints.push(hint);
        }
    }
}

fn const_declaration_hint(
    checker: &Checker,
    module: &SourceModule,
    site: &Site,
    context: &HintContext<'_>,
) -> Option<InlayHint> {
    let decl_index = usize::try_from(site.declaration).ok()?;
    let Decl::Const(const_decl) = &module.parsed.ast.declarations[decl_index] else {
        return None;
    };
    if const_decl.ty.is_some() {
        return None;
    }
    let const_index = query::find_const_index(checker, &module.path, const_decl.pos)?;
    let info = &checker.consts[const_index];
    let ty = info.value_type.as_ref().or(info.declared_type.as_ref())?;
    type_hint(checker, ty, site.end, context)
}

fn local_binding_hint(
    checker: &Checker,
    bodies: &[&BodyInfo],
    site: &Site,
    context: &HintContext<'_>,
) -> Option<InlayHint> {
    if site.annotation.is_some()
        || site.name.is_empty()
        || site.name == "_"
        || site.name.starts_with("__for_")
    {
        return None;
    }
    let local_type = bodies.iter().find_map(|body| {
        let slot = check::find_body_slot(body, site.node_id);
        if slot < 0 {
            return None;
        }
        let local_index = body.declared[slot];
        (local_index >= 0).then(|| &body.locals[local_index].local_type)
    })?;
    type_hint(checker, local_type, site.end, context)
}

fn type_hint(
    checker: &Checker,
    ty: &Type,
    pos: Pos,
    context: &HintContext<'_>,
) -> Option<InlayHint> {
    if *ty == Type::TVoid {
        return None;
    }
    context.hint_at(
        pos,
        format!(": {}", check::type_string(checker, ty)),
        InlayHintKind::TYPE,
    )
}

fn position_in_range(position: Position, range: Range) -> bool {
    position >= range.start && position <= range.end
}

fn matches_param_trivially(arena: &AstArena, expr_id: ExprId, param_name: &str) -> bool {
    match &arena[expr_id] {
        Expr::Ident { name, .. } | Expr::FieldExpr { name, .. } => {
            name.eq_ignore_ascii_case(param_name)
        }
        _ => false,
    }
}

fn param_names_from_decls(parameters: &[Param]) -> Vec<SmolStr> {
    parameters.iter().map(|param| param.name.clone()).collect()
}

fn trait_parameter_names(checker: &Checker, trait_index: i32, method_name: &str) -> Vec<SmolStr> {
    checker.traits[trait_index]
        .functions
        .iter()
        .find(|func| func.name == method_name)
        .map_or_else(Vec::new, |func| {
            param_names_from_decls(&func.declaration.parameters)
        })
}

fn resolve_call_parameter_names(
    checker: &Checker,
    arena: &AstArena,
    bodies: &[&BodyInfo],
    module_path: &str,
    call_id: NodeId,
    callee: ExprId,
) -> Vec<SmolStr> {
    let body_ref = bodies.iter().find_map(|body| {
        let slot = check::find_body_slot(body, call_id);
        (slot >= 0).then(|| &body.refs[slot])
    });
    if let Some(resolved) = body_ref {
        match resolved {
            BodyRef::Function(func_index) => {
                return param_names_from_decls(
                    &checker.functions[*func_index].declaration.parameters,
                );
            }
            BodyRef::Implementation(block, index) => {
                if let Some(func) = usize::try_from(*index)
                    .ok()
                    .and_then(|idx| checker.implementations[*block].functions.get(idx))
                {
                    return param_names_from_decls(&func.declaration.parameters);
                }
            }
            BodyRef::TraitFunction(trait_index, method_name) => {
                return trait_parameter_names(checker, *trait_index, method_name);
            }
            BodyRef::Constructor(enum_index, variant_index) => {
                if let Some(variant) = usize::try_from(*variant_index)
                    .ok()
                    .and_then(|idx| checker.enums[*enum_index].variants.get(idx))
                {
                    return variant
                        .fields
                        .iter()
                        .map(|field| field.name.clone())
                        .collect();
                }
            }
            BodyRef::Builtin(builtin_index) => {
                return std_parameter_names(
                    &stdlib::shared_std_registry().functions[*builtin_index],
                );
            }
            _ => {}
        }
    }
    resolve_callee_from_scope(checker, arena, module_path, callee)
}

fn resolve_callee_from_scope(
    checker: &Checker,
    arena: &AstArena,
    module_path: &str,
    callee: ExprId,
) -> Vec<SmolStr> {
    let Some(&scope_index) = checker.scope_index.get(module_path) else {
        return Vec::new();
    };
    let scope = &checker.scopes[scope_index];
    let registry = stdlib::shared_std_registry();

    match &arena[callee] {
        Expr::Ident { name, .. } => {
            if let Some(&func_index) = scope.functions.get(name.as_str()) {
                return param_names_from_decls(
                    &checker.functions[func_index].declaration.parameters,
                );
            }
            if let Some(&builtin_index) = scope
                .imported
                .get(name.as_str())
                .or_else(|| registry.prelude.get(name.as_str()))
            {
                return std_parameter_names(&registry.functions[builtin_index]);
            }
        }
        Expr::FieldExpr { target, name, .. } => {
            let Expr::Ident {
                name: qualifier, ..
            } = &arena[*target]
            else {
                return Vec::new();
            };
            if let Some(target_path) = scope.modules.get(qualifier.as_str()) {
                if let Some(std_module) = registry.modules.get(target_path.as_str())
                    && let Some(&builtin_index) = std_module.functions.get(name.as_str())
                {
                    return std_parameter_names(&registry.functions[builtin_index]);
                }
                let target_scope = scopes::member_scope(checker, target_path);
                if target_scope >= 0
                    && let Some(&func_index) =
                        checker.scopes[target_scope].functions.get(name.as_str())
                {
                    return param_names_from_decls(
                        &checker.functions[func_index].declaration.parameters,
                    );
                }
            }
            if let Some(&trait_index) = scope.traits.get(qualifier.as_str()) {
                return trait_parameter_names(checker, trait_index, name);
            }
            if let Some(Type::TEnum(enum_index)) = scope.types.get(qualifier.as_str())
                && let Some(variant) = checker.enums[*enum_index]
                    .variants
                    .iter()
                    .find(|variant| variant.name == *name)
            {
                return variant
                    .fields
                    .iter()
                    .map(|field| field.name.clone())
                    .collect();
            }
            if let Some(&generic_index) = scope.generics.get(qualifier.as_str()) {
                let generic = &checker.generics[generic_index];
                if !generic.is_struct
                    && let Some(variant) = generic
                        .variant_declarations
                        .iter()
                        .find(|variant| variant.name == *name)
                {
                    return variant
                        .fields
                        .iter()
                        .map(|field| field.name.clone())
                        .collect();
                }
            }
        }
        _ => {}
    }

    Vec::new()
}

fn std_parameter_names(builtin: &StdFunc) -> Vec<SmolStr> {
    if !builtin.parameter_names.is_empty() {
        return builtin.parameter_names.clone();
    }
    parse_signature_parameter_names(&builtin.signature)
}

fn extract_parameter_list(signature: &str) -> Option<&str> {
    let mut angle_depth: usize = 0;
    let mut open_paren = None;
    for (index, byte) in signature.bytes().enumerate() {
        match byte {
            b'<' => angle_depth += 1,
            b'>' => angle_depth = angle_depth.saturating_sub(1),
            b'(' if angle_depth == 0 => {
                open_paren = Some(index + 1);
                break;
            }
            _ => {}
        }
    }
    let start = open_paren?;
    let mut paren_depth: usize = 1;
    for (offset, byte) in signature[start..].bytes().enumerate() {
        match byte {
            b'(' => paren_depth += 1,
            b')' => {
                paren_depth -= 1;
                if paren_depth == 0 {
                    let list = signature[start..start + offset].trim();
                    return (!list.is_empty()).then_some(list);
                }
            }
            _ => {}
        }
    }
    None
}

fn parse_signature_parameter_names(signature: &str) -> Vec<SmolStr> {
    let Some(list) = extract_parameter_list(signature) else {
        return Vec::new();
    };
    let mut names = Vec::new();
    let mut item_start: usize = 0;
    let mut angles: usize = 0;
    let mut parens: usize = 0;
    let mut brackets: usize = 0;
    for (index, byte) in list.bytes().enumerate() {
        match byte {
            b'<' => angles += 1,
            b'>' => angles = angles.saturating_sub(1),
            b'(' => parens += 1,
            b')' => parens = parens.saturating_sub(1),
            b'[' => brackets += 1,
            b']' => brackets = brackets.saturating_sub(1),
            b',' if angles == 0 && parens == 0 && brackets == 0 => {
                names.push(extract_param_name(&list[item_start..index]));
                item_start = index + 1;
            }
            _ => {}
        }
    }
    names.push(extract_param_name(&list[item_start..]));
    names
}

fn extract_param_name(segment: &str) -> SmolStr {
    let trimmed = segment.trim();
    let without_mutable = trimmed.strip_prefix("mutable ").unwrap_or(trimmed).trim();
    let name = without_mutable
        .split_once(':')
        .map_or("", |(left, _)| left.trim());
    SmolStr::new(name)
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;

    use lsp_types::{InlayHintKind, InlayHintLabel, Position, Range};
    use nox_check::check::check::{BindingKind, BodyInfo, BodyRef, BodyRoot, LocalInfo};
    use nox_check::check::declare;
    use nox_check::collections::{Map, Table};
    use nox_check::std::stdlib;
    use nox_check::types::Type;
    use nox_db::AnalysisHost;
    use nox_syntax::arena::{AstArena, StmtId};
    use nox_syntax::ast::{Decl, Expr, NodeId, Pos, Stmt};
    use nox_syntax::line_index::PositionEncoding;
    use smol_str::SmolStr;

    use super::inlay_hints_with_checker;

    fn collect_call_id(arena: &AstArena, expr_id: nox_syntax::arena::ExprId) -> Option<NodeId> {
        if let Expr::CallExpr { id, .. } = &arena[expr_id] {
            return Some(*id);
        }
        None
    }

    fn find_var_id(arena: &AstArena, stmts: &[StmtId], target_name: &str) -> Option<NodeId> {
        for &stmt in stmts {
            if let Stmt::VarStmt(data) = &arena[stmt]
                && data.name == target_name
            {
                return Some(data.id);
            }
        }
        None
    }

    fn find_call_id_by_name(
        arena: &AstArena,
        stmts: &[StmtId],
        callee_name: &str,
    ) -> Option<NodeId> {
        for &stmt in stmts {
            match &arena[stmt] {
                Stmt::ExprStmt { expression, .. } => {
                    if let Expr::CallExpr { id, data, .. } = &arena[*expression]
                        && let Expr::Ident { name, .. } = &arena[data.callee]
                        && name == callee_name
                    {
                        return Some(*id);
                    }
                }
                Stmt::VarStmt(var_data) => {
                    if let Expr::CallExpr { id, data, .. } = &arena[var_data.value]
                        && let Expr::Ident { name, .. } = &arena[data.callee]
                        && name == callee_name
                    {
                        return Some(*id);
                    }
                }
                Stmt::ReturnStmt {
                    value: Some(value), ..
                } => {
                    if let Some(id) = collect_call_id(arena, *value) {
                        return Some(id);
                    }
                }
                _ => {}
            }
        }
        None
    }

    fn dummy_local(name: &str, ty: Type, pos: Pos) -> LocalInfo {
        LocalInfo {
            name: SmolStr::new(name),
            local_type: ty,
            is_mutable: false,
            param: false,
            pos,
            no_escape: false,
            used: true,
            name_pos: pos,
            shorthand: false,
            writes: Vec::new(),
            let_line: 0,
            let_column: 0,
            assigned: false,
            binding: BindingKind::Plain,
            loop_source: String::new(),
            loop_contents: false,
            number: 1,
            depth: 1,
        }
    }

    fn hint_summary(
        hints: &[lsp_types::InlayHint],
    ) -> Vec<(u32, u32, Option<InlayHintKind>, String)> {
        hints
            .iter()
            .map(|hint| {
                let text = match &hint.label {
                    InlayHintLabel::String(s) => s.clone(),
                    InlayHintLabel::LabelParts(parts) => {
                        parts.iter().map(|p| p.value.as_str()).collect()
                    }
                };
                (hint.position.line, hint.position.character, hint.kind, text)
            })
            .collect()
    }

    fn make_body(
        module: &str,
        name: &str,
        arena: Arc<AstArena>,
        func: &Arc<nox_syntax::ast::FuncDecl>,
        first: NodeId,
        end: NodeId,
    ) -> BodyInfo {
        let size = end - first;
        BodyInfo {
            module: SmolStr::new(module),
            kind: SmolStr::new_static("func"),
            name: name.to_owned(),
            type_arguments: Vec::new(),
            arena,
            root: BodyRoot::RootFunc(Arc::clone(func)),
            first,
            types: Table::filled(None, size),
            refs: Table::filled(BodyRef::Unresolved, size),
            declared: Table::filled(-1, size),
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
        }
    }

    #[test]
    fn emits_local_type_and_positional_parameter_hints_from_body_and_scope() {
        let source = "\
import * as Str from \"std/string\"
const LIMIT = 42
function combine(amount: int, label: string): int {
  return amount
}
function demo(label: string) {
  let count = combine(42, label)
  let explicit: int = 1
  let slice = Str.slice(label, 0, 2)
  print(\"done\")
}
";
        let uri = "file:///tmp/inlay_hints_test.nra";
        let mut host = AnalysisHost::new();
        host.open_document(uri, 1, source);
        let analysis = host.snapshot();
        let package = analysis
            .load_document_package(uri)
            .expect("ok")
            .expect("some")
            .expect("package loaded");
        let mut checker = declare::declare_package(&package);
        let module = package
            .modules
            .iter()
            .find(|m| m.source == "/tmp/inlay_hints_test.nra")
            .expect("test module");
        let Decl::Const(limit_decl) = &module.parsed.ast.declarations[0] else {
            panic!("expected LIMIT const");
        };
        let limit_idx =
            crate::query::find_const_index(&checker, &module.path, limit_decl.pos).expect("LIMIT");
        checker.consts[limit_idx].value_type = Some(Type::TInt);

        let Decl::Func(combine_func) = &module.parsed.ast.declarations[1] else {
            panic!("expected combine function");
        };
        let combine_idx =
            crate::query::find_function_index(&checker, &module.path, combine_func.pos)
                .expect("combine");

        let Decl::Func(demo_func) = &module.parsed.ast.declarations[2] else {
            panic!("expected demo function");
        };
        let arena = &module.parsed.ast.arena;
        let block = demo_func.body.as_ref().expect("demo body");
        let count_id = find_var_id(arena, &block.statements, "count").expect("count");
        let explicit_id = find_var_id(arena, &block.statements, "explicit").expect("explicit");
        let slice_var_id = find_var_id(arena, &block.statements, "slice").expect("slice");
        let combine_call_id =
            find_call_id_by_name(arena, &block.statements, "combine").expect("combine");

        // Build BodyInfo covering demo's node ids with count and slice locals resolved
        let first = module.first_id();
        let mut body = make_body(
            &module.path,
            "demo",
            Arc::clone(&module.parsed.ast.arena),
            demo_func,
            first,
            module.end_id(),
        );
        let count_idx =
            body.locals
                .push(dummy_local("count", Type::TInt, Pos { line: 7, column: 7 }));
        let explicit_idx = body.locals.push(dummy_local(
            "explicit",
            Type::TInt,
            Pos { line: 8, column: 7 },
        ));
        let slice_idx =
            body.locals
                .push(dummy_local("slice", Type::TStr, Pos { line: 9, column: 7 }));
        body.declared[count_id - first] = count_idx;
        body.declared[explicit_id - first] = explicit_idx;
        body.declared[slice_var_id - first] = slice_idx;
        body.refs[combine_call_id - first] = BodyRef::Function(combine_idx);
        checker.bodies.push(body);

        let full_range = Range::new(Position::new(0, 0), Position::new(20, 0));
        let hints = inlay_hints_with_checker(
            &analysis,
            &checker,
            uri,
            full_range,
            PositionEncoding::Utf16,
        )
        .expect("not cancelled")
        .expect("hints");
        let summary = hint_summary(&hints);

        // `LIMIT` -> `: int`; `count` unannotated -> `: int`; `explicit` annotated -> skipped; `slice` -> `: string`
        // `combine(42, label)`: `42` gets `amount: `, `label` matches parameter trivially so skipped
        // `Str.slice(label, 0, 2)` and `print("done")` resolve via scope/std registry
        assert_eq!(
            summary,
            vec![
                (1, 11, Some(InlayHintKind::TYPE), String::from(": int")),
                (6, 11, Some(InlayHintKind::TYPE), String::from(": int")),
                (
                    6,
                    22,
                    Some(InlayHintKind::PARAMETER),
                    String::from("amount: ")
                ),
                (8, 11, Some(InlayHintKind::TYPE), String::from(": string")),
                (
                    8,
                    24,
                    Some(InlayHintKind::PARAMETER),
                    String::from("text: ")
                ),
                (
                    8,
                    31,
                    Some(InlayHintKind::PARAMETER),
                    String::from("start: ")
                ),
                (8, 34, Some(InlayHintKind::PARAMETER), String::from("end: ")),
                (9, 8, Some(InlayHintKind::PARAMETER), String::from("text: ")),
            ]
        );

        // Narrow range to line 8 only filters hints accurately
        let line8_only = inlay_hints_with_checker(
            &analysis,
            &checker,
            uri,
            Range::new(Position::new(8, 0), Position::new(8, 80)),
            PositionEncoding::Utf16,
        )
        .expect("not cancelled")
        .expect("hints");
        assert_eq!(hint_summary(&line8_only).len(), 4);

        // Std custom signature parameter extraction works when `parameter_names` is empty
        let registry = stdlib::shared_std_registry();
        let copy_idx = *registry.prelude.get("copy").expect("copy");
        assert_eq!(
            super::std_parameter_names(&registry.functions[copy_idx]),
            vec![SmolStr::new_static("value")]
        );

        // Cancelling the host invalidates the snapshot cleanly
        host.change_document(uri, 2, "const LIMIT = 43");
        assert!(matches!(
            inlay_hints_with_checker(
                &analysis,
                &checker,
                uri,
                full_range,
                PositionEncoding::Utf16
            ),
            Err(nox_db::Cancelled)
        ));
    }

    #[test]
    fn skips_for_placeholder_and_resolves_builtin_and_variant_refs() {
        let source = "\
function main() {
  for (const _ of [1, 2]) {
    let _ = Option.Some(42)
    print(\"item\")
  }
}
";
        let uri = "file:///tmp/inlay_for_test.nra";
        let mut host = AnalysisHost::new();
        host.open_document(uri, 1, source);
        let analysis = host.snapshot();
        let package = analysis
            .load_document_package(uri)
            .expect("ok")
            .expect("some")
            .expect("package");
        let mut checker = declare::declare_package(&package);
        let module = &package.modules[0];
        let Decl::Func(main_func) = &module.parsed.ast.declarations[0] else {
            panic!("main");
        };
        let arena = &module.parsed.ast.arena;
        let block = main_func.body.as_ref().expect("body");
        let Stmt::ForStmt(for_data) = &arena[block.statements[0]] else {
            panic!("for");
        };
        let for_id = for_data.id;
        let for_body = &for_data.body;
        let print_id = find_call_id_by_name(arena, &for_body.statements, "print").expect("print");
        let print_idx = *stdlib::shared_std_registry()
            .prelude
            .get("print")
            .expect("print");

        let first = module.first_id();
        let mut body = make_body(
            &module.path,
            "main",
            Arc::clone(&module.parsed.ast.arena),
            main_func,
            first,
            module.end_id(),
        );
        let loop_idx = body.locals.push(dummy_local(
            "__for_0",
            Type::TInt,
            Pos { line: 2, column: 8 },
        ));
        body.declared[for_id - first] = loop_idx;
        body.refs[print_id - first] = BodyRef::Builtin(print_idx);
        checker.bodies.push(body);

        let hints = inlay_hints_with_checker(
            &analysis,
            &checker,
            uri,
            Range::new(Position::new(0, 0), Position::new(10, 0)),
            PositionEncoding::Utf16,
        )
        .expect("ok")
        .expect("hints");
        assert_eq!(
            hint_summary(&hints),
            vec![
                (
                    2,
                    24,
                    Some(InlayHintKind::PARAMETER),
                    String::from("value: ")
                ),
                (
                    3,
                    10,
                    Some(InlayHintKind::PARAMETER),
                    String::from("text: ")
                ),
            ]
        );
    }
}
