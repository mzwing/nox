//! Unsafe code: `Ptr<T>` rules and `@trusted` (`check/unsafecode.nra`)

use std::sync::Arc;

use nox_syntax::ast::{Attribute, FuncDecl, Pos};
use smol_str::SmolStr;

use crate::check::check::{Checker, intern_composite, report_error, report_error_in, type_string};
use crate::collections::Set;
use crate::types::{PointerCheck, Type};

pub(crate) const POINTER_MODULE: &str = "std/ptr";

#[must_use]
pub(crate) fn imports_pointers(checker: &Checker) -> bool {
    let scope = &checker.scopes[checker.current];
    if scope.modules.values().any(|path| path == POINTER_MODULE) {
        return true;
    }
    scope
        .imported
        .values()
        .any(|&index| checker.registry.functions[index].module == POINTER_MODULE)
}

pub(crate) fn resolve_pointer_type(checker: &mut Checker, pos: Pos, element: Type) -> Type {
    queue_pointer_element(checker, pos, element.clone());
    intern_composite(checker, Type::TPtr(Arc::new(element)))
}

fn queue_pointer_element(checker: &mut Checker, pos: Pos, element: Type) {
    let file = checker
        .scopes
        .get(checker.current)
        .map_or_else(SmolStr::default, |s| s.file.clone());
    checker
        .pointer_elements
        .push(PointerCheck { pos, element, file });
}

pub(crate) fn flush_pointer_elements(checker: &mut Checker) {
    let pending = std::mem::take(&mut checker.pointer_elements);
    for check in pending {
        let mut seen = Set::default();
        let problem = find_pointee_problem(checker, &check.element, &mut seen);
        if !problem.is_empty() {
            let element_name = type_string(checker, &check.element);
            report_error_in(
                checker,
                &check.file,
                check.pos,
                "E0998",
                &format!(
                    "Ptr<{element_name}> is not allowed: {problem}; a pointer may point at numbers, bool, char, Ptr, and FixedArrays and structs of those"
                ),
            );
        }
    }
}

fn find_pointee_problem(checker: &Checker, ty: &Type, seen: &mut Set<i32>) -> String {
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
        | Type::TPtr(_)
        | Type::TVector(..)
        | Type::TVoid => String::new(),
        Type::TParam(_) => "a type parameter could stand for a reference-counted type".to_owned(),
        Type::TDistinct(index) => checker.distincts[*index].base.as_ref().map_or_else(
            || format!("{} is opaque", checker.distincts[*index].name),
            |base| find_pointee_problem(checker, base, seen),
        ),
        Type::TStruct(index) => {
            if !seen.insert(*index) {
                return String::new();
            }
            let info = &checker.structs[*index];
            if info.opaque {
                return format!("{} is opaque", info.name);
            }
            for field in &info.fields {
                let problem = find_pointee_problem(checker, &field.ty, seen);
                if !problem.is_empty() {
                    return format!("field {} of {}: {problem}", field.name, info.name);
                }
            }
            String::new()
        }
        Type::TFixedArray(pair) => {
            let problem = find_pointee_problem(checker, &pair.0, seen);
            if problem.is_empty() {
                String::new()
            } else {
                format!("element of {}: {problem}", type_string(checker, ty))
            }
        }
        _ => format!(
            "{} is reference counted or has no fixed layout",
            type_string(checker, ty)
        ),
    }
}

pub(crate) fn check_trusted(
    checker: &mut Checker,
    declaration: &FuncDecl,
    attribute: &Attribute,
    has_unsafe_block: bool,
) {
    if !has_unsafe_block {
        report_error(
            checker,
            attribute.pos,
            "E0997",
            &format!(
                "@trusted on {}, which has no `unsafe` block; remove @trusted",
                declaration.name
            ),
        );
    }
    for effect in &declaration.effects {
        if effect == "unsafe" {
            report_error(
                checker,
                attribute.pos,
                "E0997",
                &format!(
                    "{} is @trusted, so it does not have the unsafe effect; remove `uses unsafe`",
                    declaration.name
                ),
            );
        }
    }
}
