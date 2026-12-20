//! Validation of `@const` function declarations, effects, and bodies (E1050-E1052)
//! (`check/constfunctions.nra`)

use std::sync::Arc;

use nox_syntax::arena::{AstArena, ExprId, StmtId};
use nox_syntax::ast::{Arg, Block, Expr, FuncDecl, MatchArm, Pos, Stmt, find_attribute};

use crate::check::analysis::effects::EffectState;
use crate::check::analysis::{read_body_ref, read_body_type};
use crate::check::check::{BodyRef, Checker, enter, find_body, report_error, type_string};
use crate::collections::Set;
use crate::types::{Type, type_key};

pub(crate) const CONST_STD_MODULES: [&str; 21] = [
    "std/string",
    "std/array",
    "std/map",
    "std/int",
    "std/float",
    "std/range",
    "std/char",
    "std/option",
    "std/result",
    "std/regex",
    "std/math",
    "std/bytes",
    "std/fixedarray",
    "std/i8",
    "std/i16",
    "std/i32",
    "std/u8",
    "std/u16",
    "std/u32",
    "std/u64",
    "std/f32",
];

const LEFT_OUT_FUNCTIONS: [&str; 4] = [
    "Map.update",
    "Result.andThen",
    "Result.map",
    "Result.mapErr",
];

const LIBRARY_FUNCTIONS: [&str; 7] = ["sin", "cos", "tan", "atan2", "exp", "log", "pow"];

#[must_use]
pub(crate) fn is_const_function(checker: &Checker, func_index: i32) -> bool {
    find_attribute(&checker.functions[func_index].declaration, "const").is_some()
}

#[must_use]
pub(crate) fn is_const_std_module(module: &str) -> bool {
    // A builtin module's Narra part is std/ext/<name>
    if let Some(rest) = module.strip_prefix("std/ext/") {
        let normalized = format!("std/{rest}");
        return CONST_STD_MODULES.contains(&normalized.as_str());
    }
    CONST_STD_MODULES.contains(&module)
}

fn is_library_function(module: &str, name: &str) -> bool {
    module == "std/math" && LIBRARY_FUNCTIONS.contains(&name)
}

struct BodyScan {
    body: i32,
    name: String,
    reported: bool,
}

pub(crate) fn check_const_functions(checker: &mut Checker, effects: &EffectState) {
    for func_index in 0..checker.functions.len() {
        if !is_const_function(checker, func_index) {
            continue;
        }
        let declaration = Arc::clone(&checker.functions[func_index].declaration);
        let Some(block) = &declaration.body else {
            continue;
        };
        let scope = checker.functions[func_index].scope;
        let saved = enter(checker, scope);
        let signature_fine = check_signature(checker, func_index, &declaration);
        if signature_fine {
            check_effects(checker, effects, func_index, &declaration);
        }
        let body = find_body(checker, &format!("func|{func_index}"));
        if signature_fine && body >= 0 {
            let arena = Arc::clone(&checker.scopes[scope].arena);
            let mut scan = BodyScan {
                body,
                name: declaration.name.as_str().to_owned(),
                reported: false,
            };
            scan_block(checker, &arena, &mut scan, block);
        }
        enter(checker, saved);
    }
}

fn report_signature(checker: &mut Checker, pos: Pos, name: &str, problem: &str) {
    report_error(
        checker,
        pos,
        "E1050",
        &format!(
            "@const function {name} {problem}; an @const function takes and returns numbers, bool, char, string, bytes, Array, Map, FixedArray, Option, Result, tuples, and structs, enums and distinct types made of these"
        ),
    );
}

fn check_signature(checker: &mut Checker, func_index: i32, declaration: &FuncDecl) -> bool {
    let name = &declaration.name;
    if declaration.generator {
        report_signature(checker, declaration.pos, name, "is a generator");
        return false;
    }
    if declaration.bounds.iter().any(|bounds| !bounds.is_empty()) {
        report_signature(
            checker,
            declaration.pos,
            name,
            "has a type parameter with a trait constraint",
        );
        return false;
    }
    if !declaration.effect_parameters.is_empty() {
        report_signature(checker, declaration.pos, name, "has an effect parameter");
        return false;
    }
    for parameter in &declaration.parameters {
        let parameter_type = checker.param_types[parameter.id].clone();
        let mut seen = Set::default();
        let forbidden = find_forbidden_type(checker, &parameter_type, &mut seen);
        if !forbidden.is_empty() {
            let problem = format!(
                "takes parameter {} of type {}",
                parameter.name,
                describe_forbidden(checker, &parameter_type, &forbidden)
            );
            report_signature(checker, parameter.pos, name, &problem);
            return false;
        }
    }
    let result = checker.functions[func_index].result.clone();
    let mut seen_result = Set::default();
    let forbidden_result = find_forbidden_type(checker, &result, &mut seen_result);
    if !forbidden_result.is_empty() {
        let pos = declaration
            .result
            .as_ref()
            .map_or(declaration.pos, |written| written.pos);
        let problem = format!(
            "returns {}",
            describe_forbidden(checker, &result, &forbidden_result)
        );
        report_signature(checker, pos, name, &problem);
        return false;
    }
    true
}

fn describe_forbidden(checker: &Checker, ty: &Type, forbidden: &str) -> String {
    let written = type_string(checker, ty);
    if written == forbidden {
        written
    } else {
        format!("{written}, which holds {forbidden}")
    }
}

fn find_forbidden_type(checker: &Checker, ty: &Type, seen: &mut Set<String>) -> String {
    match ty {
        Type::TInt
        | Type::TI8
        | Type::TI16
        | Type::TI32
        | Type::TU8
        | Type::TU16
        | Type::TU32
        | Type::TU64
        | Type::TF64
        | Type::TF32
        | Type::TBool
        | Type::TChar
        | Type::TStr
        | Type::TBytes
        | Type::TVoid
        | Type::TParam(_)
        | Type::TConst(_) => String::new(),
        Type::TArray(element) => find_forbidden_type(checker, element, seen),
        Type::TFixedArray(pair) => find_forbidden_type(checker, &pair.0, seen),
        Type::TMap(pair) => {
            let forbidden = find_forbidden_type(checker, &pair.0, seen);
            if forbidden.is_empty() {
                find_forbidden_type(checker, &pair.1, seen)
            } else {
                forbidden
            }
        }
        Type::TDistinct(index) => checker.distincts[*index]
            .base
            .as_ref()
            .map_or_else(String::new, |base| find_forbidden_type(checker, base, seen)),
        Type::TStruct(index) => find_forbidden_struct(checker, *index, seen),
        Type::TEnum(index) => find_forbidden_enum(checker, *index, seen),
        _ => type_string(checker, ty),
    }
}

fn find_forbidden_struct(checker: &Checker, index: i32, seen: &mut Set<String>) -> String {
    if !seen.insert(format!("s{index}")) {
        return String::new();
    }
    let module = &checker.structs[index].module;
    if !module.is_empty() && module.starts_with("std/") && !is_const_std_module(module) {
        return type_string(checker, &Type::TStruct(index));
    }
    for field in &checker.structs[index].fields {
        let forbidden = find_forbidden_type(checker, &field.ty, seen);
        if !forbidden.is_empty() {
            return forbidden;
        }
    }
    String::new()
}

fn find_forbidden_enum(checker: &Checker, index: i32, seen: &mut Set<String>) -> String {
    if !seen.insert(format!("e{index}")) {
        return String::new();
    }
    let module = &checker.enums[index].module;
    if !module.is_empty() && module.starts_with("std/") && !is_const_std_module(module) {
        return type_string(checker, &Type::TEnum(index));
    }
    for variant in &checker.enums[index].variants {
        for field in &variant.fields {
            let forbidden = find_forbidden_type(checker, &field.ty, seen);
            if !forbidden.is_empty() {
                return forbidden;
            }
        }
    }
    String::new()
}

fn check_effects(
    checker: &mut Checker,
    effects: &EffectState,
    func_index: i32,
    declaration: &FuncDecl,
) {
    let name = &declaration.name;
    for declared in &declaration.effects {
        if declared != "alloc" {
            report_error(
                checker,
                declaration.pos,
                "E1051",
                &format!(
                    "@const function {name} declares `uses {declared}`; an @const function may use only alloc"
                ),
            );
            return;
        }
    }
    let Ok(slot) = usize::try_from(func_index) else {
        return;
    };
    if let Some(found) = effects.functions.get(&effects.function_keys[slot]) {
        for effect in found {
            if effect.name == "alloc" {
                continue;
            }
            let through = if effect.via.is_empty() {
                String::new()
            } else {
                format!(" through `{}`", effect.via)
            };
            report_error(
                checker,
                effect.pos,
                "E1051",
                &format!(
                    "@const function {name} uses {}{through}; an @const function may use only alloc",
                    effect.name
                ),
            );
            return;
        }
    }
}

fn report_body(checker: &mut Checker, scan: &mut BodyScan, pos: Pos, problem: &str) {
    if scan.reported {
        return;
    }
    scan.reported = true;
    report_error(
        checker,
        pos,
        "E1052",
        &format!(
            "@const function {} {problem}; an @const function calls only @const functions, constructors and the std functions of {} that take no function",
            scan.name,
            CONST_STD_MODULES.join(", ")
        ),
    );
}

fn scan_block(checker: &mut Checker, arena: &AstArena, scan: &mut BodyScan, block: &Block) {
    for &statement in &block.statements {
        scan_statement(checker, arena, scan, statement);
    }
}

fn scan_statement(checker: &mut Checker, arena: &AstArena, scan: &mut BodyScan, statement: StmtId) {
    match &arena[statement] {
        Stmt::BlockStmt(block) => scan_block(checker, arena, scan, block),
        Stmt::VarStmt(data) => scan_expression(checker, arena, scan, data.value),
        Stmt::AssignStmt { target, value, .. } | Stmt::CompoundAssignStmt { target, value, .. } => {
            scan_expression(checker, arena, scan, *target);
            scan_expression(checker, arena, scan, *value);
        }
        Stmt::ExprStmt { expression, .. } => scan_expression(checker, arena, scan, *expression),
        Stmt::ReturnStmt {
            value: Some(returned),
            ..
        } => scan_expression(checker, arena, scan, *returned),
        Stmt::ReturnStmt { value: None, .. }
        | Stmt::BreakStmt { .. }
        | Stmt::ContinueStmt { .. } => {}
        Stmt::IfStmt(data) => {
            let mut current_condition = data.condition;
            let mut current_then = &data.then;
            let mut current_else = data.or_else;
            loop {
                scan_expression(checker, arena, scan, current_condition);
                scan_block(checker, arena, scan, current_then);
                if let Some(other) = current_else {
                    if let Stmt::IfStmt(next_data) = &arena[other] {
                        current_condition = next_data.condition;
                        current_then = &next_data.then;
                        current_else = next_data.or_else;
                        continue;
                    }
                    scan_statement(checker, arena, scan, other);
                }
                break;
            }
        }
        Stmt::WhileStmt(data) => {
            scan_expression(checker, arena, scan, data.condition);
            scan_block(checker, arena, scan, &data.body);
        }
        Stmt::CForStmt(data) => {
            if let Some(init_statement) = data.init {
                scan_statement(checker, arena, scan, init_statement);
            }
            if let Some(condition_value) = data.condition {
                scan_expression(checker, arena, scan, condition_value);
            }
            if let Some(step_statement) = data.step {
                scan_statement(checker, arena, scan, step_statement);
            }
            scan_block(checker, arena, scan, &data.body);
        }
        Stmt::ForStmt(data) => {
            if matches!(
                read_body_type(checker, scan.body, arena[data.iterable].id()),
                Type::TGenerator(_)
            ) {
                report_body(checker, scan, data.pos, "loops over a generator");
            }
            scan_expression(checker, arena, scan, data.iterable);
            scan_block(checker, arena, scan, &data.body);
        }
        Stmt::YieldStmt(data) => report_body(checker, scan, data.pos, "yields"),
    }
}

fn scan_expressions(
    checker: &mut Checker,
    arena: &AstArena,
    scan: &mut BodyScan,
    expressions: &[ExprId],
) {
    for &expression in expressions {
        scan_expression(checker, arena, scan, expression);
    }
}

fn scan_binary_chain(
    checker: &mut Checker,
    arena: &AstArena,
    scan: &mut BodyScan,
    expression: ExprId,
) {
    let mut rights = Vec::new();
    let mut current = expression;
    while let Expr::BinaryExpr {
        pos,
        operator,
        left,
        right,
        ..
    } = &arena[current]
    {
        if operator == "==" || operator == "!=" {
            let operand_type = read_body_type(checker, scan.body, arena[*left].id()).clone();
            let mut seen = Set::default();
            let implementation =
                find_user_implementation(checker, &operand_type, "Equatable", &mut seen);
            if !implementation.is_empty() {
                report_body(
                    checker,
                    scan,
                    *pos,
                    &format!(
                        "compares with {operator}, which runs the user implement block of Equatable for {implementation}"
                    ),
                );
                return;
            }
        }
        rights.push(*right);
        current = *left;
    }
    scan_expression(checker, arena, scan, current);
    for right in rights.into_iter().rev() {
        scan_expression(checker, arena, scan, right);
    }
}

fn scan_expression(
    checker: &mut Checker,
    arena: &AstArena,
    scan: &mut BodyScan,
    expression: ExprId,
) {
    if scan.reported {
        return;
    }
    if let Type::TMap(pair) = read_body_type(checker, scan.body, arena[expression].id()) {
        let key = pair.0.clone();
        let mut seen = Set::default();
        let implementation = find_user_implementation(checker, &key, "Hashable", &mut seen);
        if !implementation.is_empty() {
            report_body(
                checker,
                scan,
                arena[expression].pos(),
                &format!(
                    "uses a map whose keys run the user implement block of Hashable for {implementation}"
                ),
            );
            return;
        }
    }
    match &arena[expression] {
        Expr::TemplateLit { parts, .. } => scan_expressions(checker, arena, scan, parts),
        Expr::Ident { id, pos, name } => scan_name(checker, scan, *id, *pos, name),
        Expr::FieldExpr {
            id,
            pos,
            target,
            name,
        } => {
            if matches!(
                read_body_ref(checker, scan.body, *id),
                BodyRef::Function(_) | BodyRef::Builtin(_)
            ) {
                report_body(
                    checker,
                    scan,
                    *pos,
                    &format!("uses function {name} as a value"),
                );
            } else {
                scan_expression(checker, arena, scan, *target);
            }
        }
        Expr::IsExpr { subject, .. } => scan_expression(checker, arena, scan, *subject),
        Expr::IndexExpr { target, index, .. } => {
            scan_expression(checker, arena, scan, *target);
            scan_expression(checker, arena, scan, *index);
        }
        Expr::MapLit { data, .. } => {
            scan_expressions(checker, arena, scan, &data.keys);
            scan_expressions(checker, arena, scan, &data.values);
        }
        Expr::CallExpr { id, pos, data } => {
            scan_call(
                checker,
                arena,
                scan,
                *id,
                *pos,
                data.callee,
                &data.arguments,
            );
        }
        Expr::UnaryExpr { operand, .. }
        | Expr::AwaitExpr { operand, .. }
        | Expr::AsyncExpr { body: operand, .. } => scan_expression(checker, arena, scan, *operand),
        Expr::BinaryExpr { .. } => scan_binary_chain(checker, arena, scan, expression),
        Expr::StructLit { data, .. } => {
            if let Some(base) = data.spread {
                scan_expression(checker, arena, scan, base);
            }
            for field in &data.fields {
                scan_expression(checker, arena, scan, field.value);
            }
        }
        Expr::ArrayLit { elements, .. } => scan_expressions(checker, arena, scan, elements),
        Expr::MatchExpr { data, .. } => {
            scan_expression(checker, arena, scan, data.subject);
            scan_arms(checker, arena, scan, &data.arms);
        }
        Expr::BlockExpr { block, .. } => scan_block(checker, arena, scan, block),
        Expr::ArrowExpr { pos, .. } => {
            report_body(checker, scan, *pos, "uses an arrow function");
        }
        _ => {}
    }
}

fn scan_arms(checker: &mut Checker, arena: &AstArena, scan: &mut BodyScan, arms: &[MatchArm]) {
    for arm in arms {
        if let Some(guard) = arm.guard {
            scan_expression(checker, arena, scan, guard);
        }
        if let Some(value) = arm.body {
            scan_expression(checker, arena, scan, value);
        }
        if let Some(block) = &arm.block {
            scan_block(checker, arena, scan, block);
        }
    }
}

fn scan_name(checker: &mut Checker, scan: &mut BodyScan, node_id: i32, pos: Pos, name: &str) {
    if matches!(
        read_body_ref(checker, scan.body, node_id),
        BodyRef::Function(_) | BodyRef::Builtin(_)
    ) {
        report_body(
            checker,
            scan,
            pos,
            &format!("uses function {name} as a value"),
        );
    }
}

fn scan_call(
    checker: &mut Checker,
    arena: &AstArena,
    scan: &mut BodyScan,
    node_id: i32,
    pos: Pos,
    callee: ExprId,
    arguments: &[Arg],
) {
    let body_ref = read_body_ref(checker, scan.body, node_id).clone();
    let callee_name = describe_callee_name(arena, callee);
    match body_ref {
        BodyRef::Function(func_index) => {
            check_called_function(checker, scan, pos, func_index, &callee_name);
        }
        BodyRef::Builtin(index) => {
            let builtin = &checker.registry.functions[index];
            let module = builtin.module.clone();
            let allowed = module.is_empty() || is_const_std_module(&module);
            if LEFT_OUT_FUNCTIONS.contains(&builtin.name.as_str()) {
                report_body(
                    checker,
                    scan,
                    pos,
                    &format!("calls {callee_name}, which takes a function"),
                );
            } else if !allowed {
                report_body(
                    checker,
                    scan,
                    pos,
                    &format!(
                        "calls {callee_name} of {module}, a module the compiler does not run while it compiles"
                    ),
                );
            }
        }
        BodyRef::Constructor(..) | BodyRef::Distinct(_) => {}
        BodyRef::Implementation(..) => report_body(
            checker,
            scan,
            pos,
            &format!("calls {callee_name}, a function of a user implement block"),
        ),
        BodyRef::Value => report_body(
            checker,
            scan,
            pos,
            &format!("calls {callee_name} through a function value"),
        ),
        _ => report_body(checker, scan, pos, &format!("calls {callee_name}")),
    }
    for argument in arguments {
        scan_expression(checker, arena, scan, argument.value);
    }
}

fn check_called_function(
    checker: &mut Checker,
    scan: &mut BodyScan,
    pos: Pos,
    func_index: i32,
    callee_name: &str,
) {
    if is_const_function(checker, func_index) {
        return;
    }
    let module = checker.functions[func_index].module.clone();
    let name = checker.functions[func_index].name.clone();
    if is_library_function(&module, &name) {
        report_body(
            checker,
            scan,
            pos,
            &format!("calls {callee_name}, whose result depends on the C library"),
        );
        return;
    }
    if is_const_std_module(&module) && !takes_function(checker, func_index) {
        return;
    }
    if is_const_std_module(&module) {
        report_body(
            checker,
            scan,
            pos,
            &format!("calls {callee_name}, which takes a function"),
        );
        return;
    }
    if module.starts_with("std/") {
        report_body(
            checker,
            scan,
            pos,
            &format!(
                "calls {callee_name} of {module}, a module the compiler does not run while it compiles"
            ),
        );
        return;
    }
    report_body(
        checker,
        scan,
        pos,
        &format!("calls {callee_name}, which is not @const"),
    );
}

fn takes_function(checker: &Checker, func_index: i32) -> bool {
    checker.functions[func_index]
        .declaration
        .parameters
        .iter()
        .any(|parameter| matches!(checker.param_types[parameter.id], Type::TFunc(_)))
}

fn describe_callee_name(arena: &AstArena, callee: ExprId) -> String {
    match &arena[callee] {
        Expr::Ident { name, .. } => name.as_str().to_owned(),
        Expr::FieldExpr { target, name, .. } => {
            let prefix = describe_callee_name(arena, *target);
            if prefix.is_empty() {
                name.as_str().to_owned()
            } else {
                format!("{prefix}.{name}")
            }
        }
        _ => String::new(),
    }
}

fn find_user_implementation(
    checker: &Checker,
    ty: &Type,
    trait_name: &str,
    seen: &mut Set<String>,
) -> String {
    if let Type::TArray(element) = ty {
        return find_user_implementation(checker, element, trait_name, seen);
    }
    if let Type::TFixedArray(pair) = ty {
        return find_user_implementation(checker, &pair.0, trait_name, seen);
    }
    if !matches!(ty, Type::TStruct(_) | Type::TEnum(_) | Type::TDistinct(_)) {
        return String::new();
    }
    let key = type_key(ty);
    if !seen.insert(key.clone()) {
        return String::new();
    }
    if has_implementation(checker, &key, trait_name) {
        return type_string(checker, ty);
    }
    match ty {
        Type::TStruct(struct_index) => {
            for field in &checker.structs[*struct_index].fields {
                let found = find_user_implementation(checker, &field.ty, trait_name, seen);
                if !found.is_empty() {
                    return found;
                }
            }
        }
        Type::TEnum(enum_index) => {
            for variant in &checker.enums[*enum_index].variants {
                for field in &variant.fields {
                    let found = find_user_implementation(checker, &field.ty, trait_name, seen);
                    if !found.is_empty() {
                        return found;
                    }
                }
            }
        }
        Type::TDistinct(distinct_index) => {
            if let Some(base) = &checker.distincts[*distinct_index].base {
                let found = find_user_implementation(checker, base, trait_name, seen);
                if !found.is_empty() {
                    return found;
                }
            }
        }
        _ => {}
    }
    String::new()
}

fn has_implementation(checker: &Checker, key: &str, trait_name: &str) -> bool {
    let member = if trait_name == "Equatable" {
        "equals"
    } else {
        "hash"
    };
    checker
        .impl_functions
        .contains_key(&format!("{key}|{trait_name}.{member}"))
}
