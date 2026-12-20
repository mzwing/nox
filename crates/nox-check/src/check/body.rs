//! The body driver of the checker (`check/body.nra`)
//!
//! Interleaves module declaration, field defaults, and body checking, then runs pending
//! generic function instances, map keys, type bounds, dynamic traits, entry checks, and finish

pub mod arraypatterns;
pub mod asynccheck;
pub mod asyncgenerators;
pub mod asyncvoid;
pub mod calls;
pub mod closures;
pub mod ctors;
pub mod exprs;
pub mod fieldshorthand;
pub mod fixedarrays;
pub mod forawait;
pub mod funcvalues;
pub mod generatorpairs;
pub mod implementations;
pub mod instances;
pub mod literals;
pub mod match_expr;
pub mod patterns;
pub mod stmts;
pub mod taggedtemplates;

use std::sync::Arc;

use nox_project::deriveshape::derived_shape_type;
use nox_project::modules::{Package, quote_dump};
use nox_syntax::arena::{AstArena, ExprId, PatId};
use nox_syntax::ast::{
    Arg, Block, ConstDecl, Decl, FieldInit, File, FuncDecl, ImplDecl, NodeId, Param, Pos, TestDecl,
};
use smol_str::SmolStr;

use crate::check::analysis::consteval::check_constants;
use crate::check::analysis::effects::check_effects;
use crate::check::analysis::sharedresults::{check_shared_results, check_shared_results_in};
use crate::check::analysis::sharedwrites::report_shared_writes;
use crate::check::analysis::unused::report_unused_top_level;
use crate::check::body::asyncgenerators::{check_stream_next, prepare_stream_body};
use crate::check::body::calls::check_call;
use crate::check::body::closures::{check_arrow, check_arrow_argument};
use crate::check::body::ctors::check_constructor;
use crate::check::body::exprs::{
    check_arguments_loosely, check_borrowed, check_const_type, check_exclusive, check_expression,
    check_fixed_call, check_mutable_argument, expect_type, find_const_info,
};
use crate::check::body::fixedarrays::check_fixed_index;
use crate::check::body::funcvalues::is_non_escaping;
use crate::check::body::implementations::add_implement_instances;
use crate::check::body::literals::{check_map_index, check_map_literal, check_spread, check_tuple};
use crate::check::body::match_expr::{check_pattern_expression, resolve_pattern};
use crate::check::body::stmts::{check_block, check_block_body, check_block_expression};
use crate::check::buildconditions::{apply_build_target, report_unsupported_host};
use crate::check::check::{
    BodyRef, BodyRoot, Checker, Walker, contains_type_parameter, declare_local, enter, finish,
    finish_body, get_expression_pos, is_constant_value, key_body, report_error, set_ref,
    start_body,
};
use crate::check::contracts::{
    check_contract_calls, check_ensures, check_requires, collect_module_requirements,
};
use crate::check::declare::{declare_source_module, new_package_checker};
use crate::check::declsdump::dump_type_string;
use crate::check::dynamic::flush_dynamic_traits;
use crate::check::genericimpl::{create_implement_environment, find_implement_member};
use crate::check::generics::{env_with, make_env};
use crate::check::paramdefaults::check_declaration_defaults;
use crate::check::pathends::check_every_path_returns;
use crate::check::resolve::resolve_opt;
use crate::check::scopes::{check_entries, record_entry_targets};
use crate::check::threadcheck::check_scope_function;
use crate::check::traits::{flush_map_keys, shape_derive_holds};
use crate::check::typebounds::flush_type_bounds;
use crate::collections::{Map, Set};
use crate::driver::buildtarget::{BuildTarget, create_unknown_target};
use crate::types::{Field, Type, plain_type_key};

/// Dispatch walker connecting statement/expression/call/literal checkers without module cycles
#[derive(Clone, Copy, Debug, Default)]
pub struct BodyWalker;

impl Walker for BodyWalker {
    fn check_expression(
        &self,
        checker: &mut Checker,
        arena: &AstArena,
        expr_id: ExprId,
        want: Option<&Type>,
    ) -> Type {
        check_expression(checker, self, arena, expr_id, want)
    }

    fn check_block(&self, checker: &mut Checker, arena: &AstArena, block: &Block) {
        check_block(checker, self, arena, block);
    }

    fn resolve_pattern(
        &self,
        checker: &mut Checker,
        arena: &AstArena,
        pat_id: PatId,
        value_type: &Type,
    ) {
        resolve_pattern(checker, self, arena, pat_id, value_type);
    }

    fn check_patterns(
        &self,
        checker: &mut Checker,
        arena: &AstArena,
        expr_id: ExprId,
        want: Option<&Type>,
    ) -> Type {
        check_pattern_expression(checker, self, arena, expr_id, want)
    }

    fn check_map_literal(
        &self,
        checker: &mut Checker,
        arena: &AstArena,
        expr_id: ExprId,
        want: Option<&Type>,
    ) -> Type {
        check_map_literal(checker, self, arena, expr_id, want)
    }

    fn check_tuple(
        &self,
        checker: &mut Checker,
        arena: &AstArena,
        pos: Pos,
        elements: &[ExprId],
        want: Option<&Type>,
    ) -> Type {
        check_tuple(checker, self, arena, pos, elements, want)
    }

    fn check_spread(
        &self,
        checker: &mut Checker,
        arena: &AstArena,
        pos: Pos,
        type_name: &str,
        fields: &[FieldInit],
        spread: ExprId,
        want: Option<&Type>,
    ) -> Type {
        check_spread(checker, self, arena, pos, type_name, fields, spread, want)
    }

    fn check_map_index(
        &self,
        checker: &mut Checker,
        arena: &AstArena,
        node_id: NodeId,
        index: ExprId,
        map_key: &Type,
        map_value: &Type,
    ) -> Type {
        check_map_index(checker, self, arena, node_id, index, map_key, map_value)
    }

    fn check_call(
        &self,
        checker: &mut Checker,
        arena: &AstArena,
        node_id: NodeId,
        pos: Pos,
        callee: ExprId,
        arguments: &[Arg],
        want: Option<&Type>,
    ) -> Type {
        check_call(checker, self, arena, node_id, pos, callee, arguments, want)
    }

    fn check_constructor_name(
        &self,
        checker: &mut Checker,
        node_id: NodeId,
        pos: Pos,
        enum_name: &str,
        name: &str,
        want: Option<&Type>,
    ) -> Option<Type> {
        let arena = Arc::clone(&checker.scopes[checker.current].arena);
        let result = check_constructor(checker, self, &arena, pos, enum_name, name, &[], want)?;
        if result.enum_index >= 0 {
            set_ref(
                checker,
                node_id,
                BodyRef::Constructor(result.enum_index, result.variant),
            );
        }
        Some(result.constructor_type)
    }

    fn check_block_expression(
        &self,
        checker: &mut Checker,
        arena: &AstArena,
        expr_id: ExprId,
        want: Option<&Type>,
    ) -> Type {
        check_block_expression(checker, self, arena, expr_id, want)
    }

    fn check_block_body(
        &self,
        checker: &mut Checker,
        arena: &AstArena,
        pos: Pos,
        block: &Block,
        want: Option<&Type>,
    ) -> Type {
        check_block_body(checker, self, arena, pos, block, want)
    }

    fn check_arrow(
        &self,
        checker: &mut Checker,
        arena: &AstArena,
        expr_id: ExprId,
        want: Option<&Type>,
    ) -> Type {
        check_arrow(checker, self, arena, expr_id, want)
    }

    fn check_std_call(
        &self,
        checker: &mut Checker,
        arena: &AstArena,
        pos: Pos,
        arguments: &[Arg],
        name: &str,
        kind: &str,
        want: Option<&Type>,
    ) -> Type {
        crate::std::calls::check_std_call(checker, self, arena, pos, arguments, name, kind, want)
    }

    fn expect_type(&self, checker: &mut Checker, pos: Pos, want: Option<&Type>, got: &Type) {
        expect_type(checker, pos, want, got);
    }

    fn check_arrow_argument(
        &self,
        checker: &mut Checker,
        arena: &AstArena,
        argument: ExprId,
        hint_parameters: &[Type],
        hint_result: Option<&Type>,
    ) -> Type {
        check_arrow_argument(checker, self, arena, argument, hint_parameters, hint_result)
    }

    fn check_fixed_index(
        &self,
        checker: &mut Checker,
        arena: &AstArena,
        array_type: &Type,
        index: ExprId,
    ) {
        check_fixed_index(checker, arena, array_type, index);
    }

    fn check_stream_next(
        &self,
        checker: &mut Checker,
        arena: &AstArena,
        pos: Pos,
        arguments: &[Arg],
        name: &str,
    ) -> Type {
        check_stream_next(checker, self, arena, pos, arguments, name)
    }

    fn check_exclusive(
        &self,
        checker: &mut Checker,
        arena: &AstArena,
        arguments: &[Arg],
        mutables: &[usize],
    ) {
        check_exclusive(checker, arena, arguments, mutables);
    }

    fn check_mutable_argument(&self, checker: &mut Checker, arena: &AstArena, value: ExprId) {
        check_mutable_argument(checker, arena, value);
    }

    fn check_borrowed(&self, checker: &mut Checker, arena: &AstArena, arguments: &[Arg]) {
        check_borrowed(checker, arena, arguments);
    }

    fn check_arguments_loosely(&self, checker: &mut Checker, arena: &AstArena, arguments: &[Arg]) {
        check_arguments_loosely(checker, self, arena, arguments);
    }

    fn check_fixed_call(
        &self,
        checker: &mut Checker,
        arena: &AstArena,
        pos: Pos,
        arguments: &[Arg],
        name: &str,
        parameters: &[Type],
        result: &Type,
    ) -> Type {
        check_fixed_call(
            checker, self, arena, pos, arguments, name, parameters, result,
        )
    }
}

/// The result of [`check_modules`]: errors before `unused_start` come from passes before unused checks,
/// and `queued_errors` counts errors reported on generic defaults and generic function instances
pub struct ModulesCheck {
    /// Checker populated with resolved declarations, bodies, and diagnostics
    pub checker: Checker,
    /// Starting index in `checker.errors` for diagnostics emitted by unused checks
    pub unused_start: usize,
    /// Count of errors emitted on generic defaults and generic function instances
    pub queued_errors: usize,
}

impl std::fmt::Debug for ModulesCheck {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("ModulesCheck")
            .field("unused_start", &self.unused_start)
            .field("queued_errors", &self.queued_errors)
            .field("errors", &self.checker.errors.len())
            .finish_non_exhaustive()
    }
}

/// Checks declarations, defaults, and bodies for `package` using an unknown debug target
#[must_use]
pub fn check_package(package: &Package) -> Checker {
    check_modules(
        package,
        &Set::default(),
        &create_unknown_target(true),
        &|| {},
    )
    .checker
}

/// Checks declarations, defaults, and bodies for `package` under `target`
#[must_use]
pub fn check_package_for(package: &Package, target: &BuildTarget) -> Checker {
    check_modules(package, &Set::default(), target, &|| {}).checker
}

/// Runs full program checking for `package` and `target` without an interrupt callback
#[must_use]
pub fn check_program(package: &Package, target: &BuildTarget) -> Checker {
    check_program_with(package, target, &|| {})
}

/// Runs body checking plus effects, shared-write, and constant evaluation passes for `target`
#[must_use]
pub fn check_program_with(
    package: &Package,
    target: &BuildTarget,
    interrupt: &dyn Fn(),
) -> Checker {
    let mut checker = check_modules(package, &Set::default(), target, interrupt).checker;
    let effects = checker
        .errors
        .is_empty()
        .then(|| check_effects(&mut checker, interrupt));
    report_shared_writes(&mut checker);
    if let Some(effects) = effects {
        check_constants(&mut checker, &effects);
    }
    checker
}

/// Checks declarations, defaults, and bodies for every module in `package` except those in `skipped`
#[must_use]
pub fn check_modules(
    package: &Package,
    skipped: &Set<SmolStr>,
    target: &BuildTarget,
    interrupt: &dyn Fn(),
) -> ModulesCheck {
    let mut checker = new_package_checker(package);
    checker.build_target = target.clone();
    report_unsupported_host(&mut checker, package);
    if !checker.errors.is_empty() && checker.scopes.is_empty() {
        let unused_start = checker.errors.len();
        return ModulesCheck {
            checker,
            unused_start,
            queued_errors: 0,
        };
    }
    checker.checking_bodies = true;
    record_entry_targets(&mut checker, package);
    let walker = BodyWalker;
    let mut queued_errors = 0;

    for source_module in &package.modules {
        interrupt();
        let module = apply_build_target(source_module, target);
        declare_source_module(&mut checker, &module);
        collect_module_requirements(&mut checker, &module.parsed.ast);
        let before_defaults = checker.errors.len();
        check_queued_defaults(&mut checker, walker);
        queued_errors += checker.errors.len() - before_defaults;
        if !skipped.contains(module.path.as_str()) {
            check_defaults(&mut checker, walker, &module.parsed.ast);
            check_module_bodies(&mut checker, walker, &module.parsed.ast);
        }
    }

    let before_pending = checker.errors.len();
    check_pending(&mut checker, walker, interrupt);
    queued_errors += checker.errors.len() - before_pending;
    check_contract_calls(&mut checker);
    flush_map_keys(&mut checker);
    flush_type_bounds(&mut checker);
    flush_dynamic_traits(&mut checker);
    check_entries(&mut checker, package);
    let concrete = checker.concrete.clone();
    finish(&mut checker, concrete);

    let unused_start = checker.errors.len();
    // Hide skipped modules during unused top-level checks so their unchecked private definitions stay live
    let mut hidden = Vec::new();
    for module in &package.modules {
        if skipped.contains(module.path.as_str())
            && let Some(&scope) = checker.scope_index.get(module.path.as_str())
            && checker.scopes[scope].is_source
        {
            checker.scopes[scope].is_source = false;
            hidden.push(scope);
        }
    }
    report_unused_top_level(&mut checker);
    for scope in hidden {
        checker.scopes[scope].is_source = true;
    }
    ModulesCheck {
        checker,
        unused_start,
        queued_errors,
    }
}

fn check_queued_defaults(checker: &mut Checker, walker: BodyWalker) {
    let generics = std::mem::take(&mut checker.pending_defaults);
    for generic in generics {
        check_generic_defaults(checker, walker, generic);
    }
}

fn check_defaults(checker: &mut Checker, walker: BodyWalker, file: &File) {
    check_declaration_defaults(checker, &walker, file);
    let scope = checker.current;
    for declaration in file.declarations.iter() {
        if let Decl::Struct(struct_decl) = declaration {
            if !struct_decl.type_parameters.is_empty() {
                continue;
            }
            let struct_index = find_struct(checker, scope, &struct_decl.name, struct_decl.pos);
            if struct_index >= 0 {
                let owner = dump_type_string(checker, &Type::TStruct(struct_index));
                let info = &checker.structs[struct_index];
                let fields = info.fields.clone();
                let owner_key = qualified_name(&info.module, &info.name);
                check_field_defaults(
                    checker,
                    walker,
                    &owner,
                    &owner_key,
                    &fields,
                    &Map::default(),
                );
            }
        }
    }
}

fn check_generic_defaults(checker: &mut Checker, walker: BodyWalker, generic: i32) {
    let info = checker.generics[generic].clone();
    let saved = enter(checker, info.scope);
    let owner = qualified_name(&info.module, &info.name);
    let environment = make_env(checker, &info.parameters);
    let before = checker.errors.len();
    check_field_defaults(
        checker,
        walker,
        &owner,
        &qualified_name(&info.module, &info.name),
        &info.fields,
        &environment,
    );
    // Skip instantiating defaults that already failed with open type parameters
    if checker.errors.len() > before {
        checker.failed_defaults.insert(generic);
    }
    enter(checker, saved);
}

fn check_instance_defaults(checker: &mut Checker, walker: BodyWalker, struct_index: i32) {
    let instance = checker.structs[struct_index].clone();
    if checker.failed_defaults.contains(&instance.generic) {
        return;
    }
    let info = checker.generics[instance.generic].clone();
    let mut fields = Vec::new();
    for (index, field) in info.fields.iter().enumerate() {
        if field.default.is_some() && contains_type_parameter(checker, &field.ty) {
            fields.push(instance.fields[index].clone());
        }
    }
    let ty = Type::TStruct(struct_index);
    let saved = enter(checker, info.scope);
    let owner = dump_type_string(checker, &ty);
    let environment = env_with(checker, &info.parameters, &instance.arguments);
    check_field_defaults(
        checker,
        walker,
        &owner,
        &plain_type_key(&ty),
        &fields,
        &environment,
    );
    enter(checker, saved);
}

fn qualified_name(module: &str, name: &str) -> String {
    if module.is_empty() {
        name.to_owned()
    } else {
        format!("{module}.{name}")
    }
}

fn find_struct(checker: &Checker, scope: i32, name: &str, pos: Pos) -> i32 {
    if let Some(Type::TStruct(found)) = checker.scopes[scope].types.get(name)
        && checker.structs[*found].scope == scope
        && checker.structs[*found].pos == pos
    {
        return *found;
    }
    for (index, info) in checker.structs.iter().enumerate() {
        if info.scope == scope && info.pos == pos && info.generic < 0 && !info.tuple {
            return i32::try_from(index).unwrap_or(-1);
        }
    }
    -1
}

fn check_field_defaults(
    checker: &mut Checker,
    walker: BodyWalker,
    owner: &str,
    owner_key: &str,
    fields: &[Field],
    environment: &Map<SmolStr, Type>,
) {
    for field in fields {
        if let Some((arena, value)) = &field.default {
            let value = *value;
            let saved = start_body(
                checker,
                "default",
                &format!("{owner}.{}", field.name),
                Vec::new(),
                BodyRoot::RootExpr(Arc::clone(arena), value),
                Type::TVoid,
                environment.clone(),
            );
            key_body(checker, &format!("default|{owner_key}|{}", field.name));
            let found = check_expression(checker, &walker, arena, value, Some(&field.ty));
            expect_type(
                checker,
                get_expression_pos(arena, value),
                Some(&field.ty),
                &found,
            );
            if !is_constant_value(checker, arena, value) {
                report_error(
                    checker,
                    get_expression_pos(arena, value),
                    "E0106",
                    "a field default must be a constant",
                );
            }
            finish_body(checker, saved);
        }
    }
}

fn check_module_bodies(checker: &mut Checker, walker: BodyWalker, file: &File) {
    if file.facts.has_typeof {
        for declaration in file.declarations.iter() {
            if let Decl::Const(const_decl) = declaration {
                check_const_decl(checker, walker, const_decl);
            }
        }
    }
    for declaration in file.declarations.iter() {
        match declaration {
            Decl::Func(func_decl) => {
                let derived_type = derived_shape_type(&func_decl.name);
                if derived_type.is_empty() || shape_derive_holds(checker, derived_type) {
                    check_function(checker, walker, func_decl);
                }
            }
            Decl::Const(const_decl) => check_const_decl(checker, walker, const_decl),
            Decl::Impl(impl_decl) => check_impl_bodies(checker, walker, impl_decl),
            Decl::Test(test_decl) => check_test(checker, walker, test_decl),
            _ => {}
        }
    }
}

fn find_function(checker: &Checker, func_decl: &FuncDecl) -> i32 {
    let scope = checker.current;
    if let Some(&index) = checker.scopes[scope].functions.get(&func_decl.name)
        && checker.functions[index].declaration.pos == func_decl.pos
        && checker.functions[index].scope == scope
    {
        return index;
    }
    for (index, info) in checker.functions.iter().enumerate() {
        if info.scope == scope && info.declaration.pos == func_decl.pos {
            return i32::try_from(index).unwrap_or(-1);
        }
    }
    -1
}

fn check_function(checker: &mut Checker, walker: BodyWalker, func_decl: &Arc<FuncDecl>) {
    let func_index = find_function(checker, func_decl);
    if func_index < 0 {
        return;
    }
    let info = &checker.functions[func_index];
    let type_parameters = info.type_parameters.clone();
    let result = info.result.clone();
    let environment = make_env(checker, &type_parameters);
    if checker.threads {
        check_scope_function(checker, func_decl, &result);
    }
    let param_types: Vec<Type> = func_decl
        .parameters
        .iter()
        .map(|param| checker.param_types[param.id].clone())
        .collect();
    let key = if type_parameters.is_empty() {
        format!("func|{func_index}")
    } else {
        String::new()
    };
    check_function_body(
        checker,
        walker,
        FunctionBodySpec {
            kind: "func",
            name: func_decl.name.to_string(),
            type_arguments: Vec::new(),
            func_decl: Arc::clone(func_decl),
            param_types,
            result,
            environment,
            key,
            func_index,
        },
    );
}

struct FunctionBodySpec<'a> {
    kind: &'a str,
    name: String,
    type_arguments: Vec<Type>,
    func_decl: Arc<FuncDecl>,
    param_types: Vec<Type>,
    result: Type,
    environment: Map<SmolStr, Type>,
    key: String,
    func_index: i32,
}

fn check_function_body(checker: &mut Checker, walker: BodyWalker, spec: FunctionBodySpec<'_>) {
    let body_result = if spec.func_decl.is_async
        && let Type::TAsync(value) = &spec.result
    {
        (**value).clone()
    } else {
        spec.result.clone()
    };
    let saved = start_body(
        checker,
        spec.kind,
        &spec.name,
        spec.type_arguments.clone(),
        BodyRoot::RootFunc(Arc::clone(&spec.func_decl)),
        body_result.clone(),
        spec.environment,
    );
    checker.function_index = spec.func_index;
    checker.generator = spec.func_decl.generator;
    checker.async_body = spec.func_decl.is_async;
    if spec.func_decl.is_async && spec.func_decl.generator {
        prepare_stream_body(checker, &spec.result);
    }
    if !spec.key.is_empty() {
        key_body(checker, &spec.key);
    }
    declare_params(checker, &spec.func_decl.parameters, &spec.param_types);
    let is_instance = !spec.type_arguments.is_empty();
    let arena = Arc::clone(&checker.bodies[checker.body].arena);
    check_requires(
        checker,
        &walker,
        &arena,
        &spec.func_decl,
        spec.func_index,
        is_instance,
    );
    check_ensures(checker, &walker, &arena, &spec.func_decl, is_instance);
    if let Some(block) = &spec.func_decl.body {
        check_block(checker, &walker, &arena, block);
        if !spec.func_decl.generator && !is_instance {
            check_every_path_returns(checker, &arena, block, &body_result, false);
        }
        if !is_instance && !skips_shared_results(checker) {
            check_shared_results(checker, &arena, &spec.func_decl);
        }
    }
    finish_body(checker, saved);
}

fn check_pending(checker: &mut Checker, walker: BodyWalker, interrupt: &dyn Fn()) {
    add_implement_instances(checker);
    loop {
        if !checker.pending_instance_defaults.is_empty() {
            let structs = std::mem::take(&mut checker.pending_instance_defaults);
            for struct_index in structs {
                check_instance_defaults(checker, walker, struct_index);
            }
            continue;
        }
        if checker.pending_next >= checker.pending.len() {
            break;
        }
        interrupt();
        let instance_index = checker.pending[checker.pending_next];
        let instance = checker.instance_list[instance_index].clone();
        checker.pending_next += 1;
        let saved = enter(checker, instance.scope);
        let func_decl = Arc::clone(&checker.functions[instance.func_index].declaration);
        check_function_body(
            checker,
            walker,
            FunctionBodySpec {
                kind: "func",
                name: func_decl.name.to_string(),
                type_arguments: instance.type_arguments,
                func_decl,
                param_types: instance.parameters,
                result: instance.result,
                environment: instance.environment,
                key: format!("inst|{instance_index}"),
                func_index: instance.func_index,
            },
        );
        enter(checker, saved);
        if checker.pending_next == checker.pending.len() {
            add_implement_instances(checker);
        }
    }
}

fn declare_params(checker: &mut Checker, parameters: &[Param], param_types: &[Type]) {
    for (param, param_type) in parameters.iter().zip(param_types) {
        let local = declare_local(
            checker,
            param.id,
            param.pos,
            &param.name,
            param_type.clone(),
            param.is_mutable,
            true,
        );
        let is_func_type = param
            .ty
            .as_ref()
            .is_some_and(|type_expression| type_expression.is_func);
        if param.escaping && !is_func_type {
            report_error(
                checker,
                param.pos,
                "E0600",
                "only a parameter with a function type can be escaping",
            );
        }
        let body = checker.body;
        checker.bodies[body].locals[local].no_escape = is_non_escaping(param);
    }
}

fn check_const_decl(checker: &mut Checker, walker: BodyWalker, const_decl: &ConstDecl) {
    let scope = checker.current;
    let index = find_const_info(checker, scope, const_decl);
    check_const_type(checker, &walker, index, const_decl.pos);
}

fn check_impl_bodies(checker: &mut Checker, walker: BodyWalker, impl_decl: &ImplDecl) {
    let scope = checker.current;
    let mut block = -1;
    for (index, implementation) in checker.implementations.iter().enumerate() {
        if implementation.scope == scope && implementation.declaration.pos == impl_decl.pos {
            block = i32::try_from(index).unwrap_or(-1);
        }
    }
    if block < 0 {
        return;
    }
    let implementation = checker.implementations[block].clone();
    let trait_name = checker.traits[implementation.trait_index].name.clone();
    let type_text = dump_type_string(checker, &implementation.for_type);
    let mut environment = Map::default();
    environment.insert(SmolStr::new_static("Self"), implementation.for_type.clone());
    for func_decl in &impl_decl.functions {
        let param_types: Vec<Type> = func_decl
            .parameters
            .iter()
            .map(|param| checker.param_types[param.id].clone())
            .collect();
        let member_index = find_implement_member(checker, scope, func_decl.pos);
        let member_environment = if member_index >= 0 {
            let type_parameters = checker.functions[member_index].type_parameters.clone();
            create_implement_environment(checker, &type_parameters, implementation.for_type.clone())
        } else {
            environment.clone()
        };
        let result = find_impl_result(checker, block, func_decl, &member_environment);
        let impl_index = find_impl_index(checker, block, func_decl);
        let key = if impl_index >= 0 && member_index < 0 {
            format!("impl|{block}|{impl_index}")
        } else {
            String::new()
        };
        check_function_body(
            checker,
            walker,
            FunctionBodySpec {
                kind: "impl",
                name: format!("{trait_name} {type_text}.{}", func_decl.name),
                type_arguments: Vec::new(),
                func_decl: Arc::clone(func_decl),
                param_types,
                result,
                environment: member_environment,
                key,
                func_index: member_index,
            },
        );
    }
}

fn find_impl_index(checker: &Checker, block: i32, func_decl: &FuncDecl) -> i32 {
    for (index, impl_func) in checker.implementations[block].functions.iter().enumerate() {
        if impl_func.declaration.pos == func_decl.pos {
            return i32::try_from(index).unwrap_or(-1);
        }
    }
    -1
}

fn find_impl_result(
    checker: &mut Checker,
    block: i32,
    func_decl: &FuncDecl,
    environment: &Map<SmolStr, Type>,
) -> Type {
    for impl_func in &checker.implementations[block].functions {
        if impl_func.declaration.pos == func_decl.pos {
            return impl_func.result.clone();
        }
    }
    let saved_env = std::mem::replace(&mut checker.environment, environment.clone());
    let result = resolve_opt(checker, func_decl.result.as_ref());
    checker.environment = saved_env;
    result
}

fn check_test(checker: &mut Checker, walker: BodyWalker, test_decl: &TestDecl) {
    let arena = Arc::clone(&checker.scopes[checker.current].arena);
    let saved = start_body(
        checker,
        "test",
        &quote_dump(&test_decl.name),
        Vec::new(),
        BodyRoot::RootBlock(Arc::clone(&arena), Arc::new(test_decl.body.clone())),
        Type::TVoid,
        Map::default(),
    );
    let module = checker.scopes[checker.current].path.clone();
    let test_number = checker
        .bodies
        .iter()
        .filter(|other| other.kind == "test" && other.module == module)
        .count();
    key_body(
        checker,
        &format!("test|{module}|{}", test_number.saturating_sub(1)),
    );
    checker.in_test = true;
    check_block(checker, &walker, &arena, &test_decl.body);
    checker.in_test = false;
    if !skips_shared_results(checker) {
        check_shared_results_in(checker, &arena, &test_decl.body);
    }
    finish_body(checker, saved);
}

fn skips_shared_results(checker: &Checker) -> bool {
    checker.errors.len() > checker.bodies[checker.body].error_count
}
