//! Build conditions: `std/build` target constants and folded `if` branches (`check/buildconditions.nra`)

use std::sync::Arc;

use nox_project::modules::{Package, SourceModule};
use nox_syntax::arena::{AstArena, ExprId, PatId, StmtId};
use nox_syntax::ast::{
    Block, Decl, Expr, FuncDecl, NodeId, Pattern, Pos, Stmt, TypeExpr, find_attribute,
};
use smol_str::SmolStr;

use crate::check::check::{
    BodyRef, Checker, get_expression_id, get_node_type, get_ref, report_error, report_error_in,
};
use crate::check::resolve::resolve_type;
use crate::driver::buildtarget::{
    BuildTarget, DroppedRange, TargetRequirement, create_unknown_target, describe_requirement,
    describe_target, describe_targets, detect_host_target, is_target_met,
};
use crate::types::Type;

const BUILD_MODULE: &str = "std/build";

const WASI_LEFT_OUT_MODULES: &[&str] = &[
    "std/thread",
    "std/parallel",
    "std/channel",
    "std/shared",
    "std/atomic",
    "std/net",
    "std/signal",
];

const WASI_LEFT_OUT_FUNCTIONS: &[&str] = &["std/terminal|columns", "std/ext/process|run"];
const WASI_LEFT_OUT_BUILTINS: &[&str] = &[];

struct BuildValue {
    is_flag: bool,
    flag: bool,
    enum_index: i32,
    variant: SmolStr,
    constant: bool,
}

/// Detects the host build target when `package` imports `std/build`, or returns an unknown target
#[must_use]
pub fn choose_target(package: &Package, release: bool) -> BuildTarget {
    if imports_build_module(package) {
        detect_host_target(!release)
    } else {
        create_unknown_target(!release)
    }
}

/// Returns whether `package` contains the `std/build` module
#[must_use]
pub fn imports_build_module(package: &Package) -> bool {
    package
        .modules
        .iter()
        .any(|module| module.path == BUILD_MODULE)
}

/// Reports `E0989` on imports of `std/build` when the host target could not be resolved
pub fn report_unsupported_host(checker: &mut Checker, package: &Package) {
    let host = &checker.build_target.unsupported_host;
    let host_error = &checker.build_target.host_error;
    if host.is_empty() && host_error.is_empty() {
        return;
    }
    let message = if host.is_empty() {
        format!("could not determine the host: {host_error}")
    } else {
        format!(
            "std/build has no target for this host ({host}); the supported targets are {}",
            describe_targets()
        )
    };
    for module in &package.modules {
        for import_decl in module.imports.iter() {
            if import_decl.path == BUILD_MODULE {
                report_error_in(checker, &module.file, import_decl.pos, "E0989", &message);
                break;
            }
        }
    }
}

/// Rewrites `std/build` constants (`os`, `arch`, `debug`) to match `target`
#[must_use]
pub fn apply_build_target(module: &SourceModule, target: &BuildTarget) -> SourceModule {
    if module.path != BUILD_MODULE || target.os.is_empty() {
        return module.clone();
    }
    let mut prepared = module.clone();
    let parsed = Arc::make_mut(&mut prepared.parsed);
    let file = Arc::make_mut(&mut parsed.ast);
    let arena = Arc::make_mut(&mut file.arena);
    for declaration in file.declarations.iter() {
        if let Decl::Const(const_decl) = declaration {
            match &arena[const_decl.value] {
                Expr::FieldExpr {
                    id,
                    pos,
                    target: enum_name,
                    ..
                } => {
                    let field_name = if const_decl.name == "os" {
                        Some(SmolStr::new(&target.os))
                    } else if const_decl.name == "arch" {
                        Some(SmolStr::new(&target.arch))
                    } else {
                        None
                    };
                    if let Some(name) = field_name {
                        arena[const_decl.value] = Expr::FieldExpr {
                            id: *id,
                            pos: *pos,
                            target: *enum_name,
                            name,
                        };
                    }
                }
                Expr::BoolLit { id, pos, .. } => {
                    arena[const_decl.value] = Expr::BoolLit {
                        id: *id,
                        pos: *pos,
                        value: target.debug,
                    };
                }
                _ => {}
            }
        }
    }
    prepared
}

/// Records folded `std/build` branch outcomes and dropped source ranges for an `if`
pub fn record_build_condition(
    checker: &mut Checker,
    arena: &AstArena,
    condition: ExprId,
    then: &Block,
    or_else: Option<StmtId>,
) {
    if checker.build_target.os.is_empty() {
        return;
    }
    if let Some(value) = evaluate_condition(checker, arena, condition)
        && value.is_flag
        && value.constant
    {
        checker
            .folded_conditions
            .insert(get_expression_id(arena, condition), value.flag);
        if !value.flag {
            add_dropped_range(checker, then.pos, then.end);
        } else if let Some(dropped) = or_else {
            add_dropped_range(
                checker,
                find_statement_start(arena, dropped),
                find_statement_end(arena, dropped),
            );
        }
    }
}

fn add_dropped_range(checker: &mut Checker, start: Pos, end: Pos) {
    checker.dropped_ranges.push(DroppedRange {
        scope: checker.current,
        start,
        end,
    });
}

fn find_statement_start(arena: &AstArena, stmt_id: StmtId) -> Pos {
    match &arena[stmt_id] {
        Stmt::BlockStmt(block) => block.pos,
        Stmt::IfStmt(data) => data.pos,
        _ => Pos { line: 0, column: 0 },
    }
}

fn find_statement_end(arena: &AstArena, stmt_id: StmtId) -> Pos {
    let mut current = stmt_id;
    loop {
        match &arena[current] {
            Stmt::BlockStmt(block) => return block.end,
            Stmt::IfStmt(data) => {
                if let Some(next) = data.or_else {
                    current = next;
                } else {
                    return data.then.end;
                }
            }
            _ => return Pos { line: 0, column: 0 },
        }
    }
}

/// Validates and stores the `@target` requirement attached to `func_decl`
pub fn resolve_function_target(checker: &mut Checker, func_index: i32, func_decl: &FuncDecl) {
    let Some(attribute) = find_attribute(func_decl, "target") else {
        return;
    };
    let mut requirement = TargetRequirement {
        os: String::new(),
        arch: String::new(),
    };
    let mut valid = if attribute.arguments.is_empty() {
        report_error(
            checker,
            attribute.pos,
            "E0990",
            "@target needs os, arch or both, such as @target(os = Os.Windows)",
        );
        false
    } else {
        true
    };
    for argument in &attribute.arguments {
        let (enum_name, seen) = if argument.name == "os" {
            ("Os", requirement.os.as_str())
        } else if argument.name == "arch" {
            ("Arch", requirement.arch.as_str())
        } else {
            report_error(
                checker,
                argument.pos,
                "E0990",
                &format!("@target takes os and arch, not {}", argument.name),
            );
            valid = false;
            continue;
        };
        if !seen.is_empty() {
            report_error(
                checker,
                argument.pos,
                "E0990",
                &format!("@target names {} twice", argument.name),
            );
            valid = false;
            continue;
        }
        let variant = find_build_variant(
            checker,
            argument.type_pos,
            &argument.type_name,
            enum_name,
            &argument.variant,
        );
        if variant.is_empty() {
            valid = false;
        } else if argument.name == "os" {
            requirement.os = variant;
        } else {
            requirement.arch = variant;
        }
    }
    if valid {
        checker.function_targets.insert(func_index, requirement);
    }
}

fn find_build_variant(
    checker: &mut Checker,
    pos: Pos,
    type_name: &SmolStr,
    enum_name: &str,
    variant: &str,
) -> String {
    let written = TypeExpr {
        pos,
        name: type_name.clone(),
        ..TypeExpr::default()
    };
    let resolved = resolve_type(checker, &written);
    if resolved == Type::TVoid {
        return String::new();
    }
    if let Type::TEnum(enum_index) = resolved {
        let info = &checker.enums[enum_index];
        if info.module == BUILD_MODULE && info.name == enum_name {
            if info.variants.iter().any(|known| known.name == variant) {
                return variant.to_owned();
            }
            report_error(
                checker,
                pos,
                "E0990",
                &format!("{enum_name} of std/build has no variant {variant}"),
            );
            return String::new();
        }
    }
    report_error(
        checker,
        pos,
        "E0990",
        &format!("@target takes {enum_name} from std/build here, not {type_name}"),
    );
    String::new()
}

fn is_left_out_on_wasi(module: &str, name: &str) -> bool {
    if WASI_LEFT_OUT_MODULES.contains(&module) {
        return true;
    }
    let key = format!("{module}|{name}");
    WASI_LEFT_OUT_FUNCTIONS.contains(&key.as_str())
}

/// Reports `E0991` when a prelude builtin unavailable on WASI is used unguarded
pub fn check_builtin_target_use(checker: &mut Checker, pos: Pos, name: &str) {
    if WASI_LEFT_OUT_BUILTINS.contains(&name) {
        report_left_out(checker, pos, name, "");
    }
}

fn report_left_out(checker: &mut Checker, pos: Pos, name: &str, module: &str) {
    let target = &checker.build_target;
    if target.os != "Wasi" {
        return;
    }
    if checker.function_index >= 0 {
        let own = &checker.functions[checker.function_index];
        if !module.is_empty() && own.module == module {
            return;
        }
        if is_left_out_on_wasi(&own.module, &own.name) {
            return;
        }
        if let Some(requirement) = checker.function_targets.get(&checker.function_index)
            && !is_target_met(requirement, target)
        {
            return;
        }
    }
    for range in &checker.dropped_ranges {
        if range.scope == checker.current && is_within(pos, range.start, range.end) {
            return;
        }
    }
    report_error(
        checker,
        pos,
        "E0991",
        &format!(
            "{} is not available on Wasi, but this use is compiled for {}; use it inside an if on Build.os that drops Os.Wasi",
            describe_left_out(name, module),
            describe_target(target)
        ),
    );
}

fn describe_left_out(name: &str, module: &str) -> String {
    if module.is_empty() {
        name.to_owned()
    } else if module == "std/ext/process" {
        format!("Process.{name}")
    } else {
        format!("{module}.{name}")
    }
}

/// Reports `E0991` when calling a function unavailable on the active build target
pub fn check_target_use(checker: &mut Checker, pos: Pos, func_index: i32) {
    let used_module = checker.functions[func_index].module.clone();
    let used_name = checker.functions[func_index].name.clone();
    if is_left_out_on_wasi(&used_module, &used_name) {
        report_left_out(checker, pos, &used_name, &used_module);
    }
    let target = &checker.build_target;
    if target.os.is_empty() {
        return;
    }
    if let Some(requirement) = checker.function_targets.get(&func_index) {
        if is_target_met(requirement, target) {
            return;
        }
        if checker.function_index >= 0
            && let Some(own) = checker.function_targets.get(&checker.function_index)
            && !is_target_met(own, target)
        {
            return;
        }
        for range in &checker.dropped_ranges {
            if range.scope == checker.current && is_within(pos, range.start, range.end) {
                return;
            }
        }
        let message = format!(
            "{used_name} exists only on @target({}), but this use is compiled for {}; use it inside an if on Build.os or Build.arch that keeps it only on that target",
            describe_requirement(requirement),
            describe_target(target)
        );
        report_error(checker, pos, "E0991", &message);
    }
}

const fn is_within(pos: Pos, start: Pos, end: Pos) -> bool {
    let after_start =
        pos.line > start.line || (pos.line == start.line && pos.column >= start.column);
    let before_end = pos.line < end.line || (pos.line == end.line && pos.column <= end.column);
    after_start && before_end
}

fn evaluate_condition(
    checker: &Checker,
    arena: &AstArena,
    expression: ExprId,
) -> Option<BuildValue> {
    match &arena[expression] {
        Expr::Ident { id, .. } | Expr::FieldExpr { id, .. } => read_build_name(checker, *id),
        Expr::UnaryExpr {
            operator, operand, ..
        } => {
            if operator != "!" {
                return None;
            }
            let value = evaluate_condition(checker, arena, *operand)?;
            if value.is_flag {
                Some(create_flag(!value.flag, value.constant))
            } else {
                None
            }
        }
        Expr::BinaryExpr { .. } => evaluate_binary_chain(checker, arena, expression),
        Expr::IsExpr {
            subject, pattern, ..
        } => evaluate_is(checker, arena, *subject, *pattern),
        _ => None,
    }
}

fn evaluate_binary_chain(
    checker: &Checker,
    arena: &AstArena,
    expression: ExprId,
) -> Option<BuildValue> {
    let mut links = Vec::new();
    let mut current = expression;
    while let Expr::BinaryExpr { left, .. } = &arena[current] {
        links.push(current);
        current = *left;
    }
    let mut value = evaluate_condition(checker, arena, current);
    for link in links.into_iter().rev() {
        if let Expr::BinaryExpr {
            operator, right, ..
        } = &arena[link]
        {
            value = evaluate_binary(operator, value, evaluate_condition(checker, arena, *right));
        }
    }
    value
}

fn evaluate_binary(
    operator: &str,
    left_value: Option<BuildValue>,
    right_value: Option<BuildValue>,
) -> Option<BuildValue> {
    let (Some(first), Some(second)) = (left_value, right_value) else {
        return None;
    };
    let constant = first.constant || second.constant;
    if first.is_flag && second.is_flag {
        return match operator {
            "&&" => Some(create_flag(first.flag && second.flag, constant)),
            "||" => Some(create_flag(first.flag || second.flag, constant)),
            _ => None,
        };
    }
    if first.is_flag || second.is_flag || first.enum_index != second.enum_index {
        return None;
    }
    match operator {
        "==" => Some(create_flag(first.variant == second.variant, constant)),
        "!=" => Some(create_flag(first.variant != second.variant, constant)),
        _ => None,
    }
}

fn evaluate_is(
    checker: &Checker,
    arena: &AstArena,
    subject: ExprId,
    pattern: PatId,
) -> Option<BuildValue> {
    let value = evaluate_condition(checker, arena, subject)?;
    if value.is_flag {
        return None;
    }
    if let Pattern::PatCtor { id, data, .. } = &arena[pattern]
        && data.arguments.is_empty()
        && let BodyRef::Constructor(enum_index, variant_index) = *get_ref(checker, *id)
        && enum_index == value.enum_index
        && let Ok(idx) = usize::try_from(variant_index)
    {
        let variant = &checker.enums[enum_index].variants[idx].name;
        return Some(create_flag(*variant == value.variant, value.constant));
    }
    None
}

fn read_build_name(checker: &Checker, id: NodeId) -> Option<BuildValue> {
    match *get_ref(checker, id) {
        BodyRef::Const(index) => {
            if checker.consts[index].module != BUILD_MODULE {
                return None;
            }
            let name = &checker.consts[index].name;
            if name == "debug" {
                return Some(create_flag(checker.build_target.debug, true));
            }
            if let Some(Type::TEnum(enum_index)) = get_node_type(checker, id) {
                if name == "os" {
                    return Some(create_variant(
                        *enum_index,
                        SmolStr::new(&checker.build_target.os),
                        true,
                    ));
                }
                if name == "arch" {
                    return Some(create_variant(
                        *enum_index,
                        SmolStr::new(&checker.build_target.arch),
                        true,
                    ));
                }
            }
            None
        }
        BodyRef::Constructor(enum_index, variant_index) => {
            if checker.enums[enum_index].module != BUILD_MODULE {
                return None;
            }
            let idx = usize::try_from(variant_index).ok()?;
            let variant = checker.enums[enum_index].variants[idx].name.clone();
            Some(create_variant(enum_index, variant, false))
        }
        _ => None,
    }
}

const fn create_flag(flag: bool, constant: bool) -> BuildValue {
    BuildValue {
        is_flag: true,
        flag,
        enum_index: -1,
        variant: SmolStr::new_static(""),
        constant,
    }
}

const fn create_variant(enum_index: i32, variant: SmolStr, constant: bool) -> BuildValue {
    BuildValue {
        is_flag: false,
        flag: false,
        enum_index,
        variant,
        constant,
    }
}
