//! Call checks for `std/ptr` (`std/stdptr.nra`)

use std::sync::Arc;

use nox_syntax::arena::AstArena;
use nox_syntax::ast::{Arg, Pos};

use crate::check::check::{
    Checker, Walker, get_expression_pos, intern_composite, report_error, type_string,
};
use crate::std::stdcheckhelp::{check_argument_against, check_argument_count};
use crate::types::Type;

fn check_pointer_argument(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    argument: &Arg,
    name: &str,
) -> Option<Type> {
    let found = walker.check_expression(checker, arena, argument.value, None);
    if let Type::TPtr(element) = found {
        return Some(element.as_ref().clone());
    }
    if found != Type::TVoid {
        let found_name = type_string(checker, &found);
        report_error(
            checker,
            get_expression_pos(arena, argument.value),
            "E0998",
            &format!("{name} takes a Ptr, found {found_name}"),
        );
    }

    None
}

fn finish_want_pointer(
    checker: &mut Checker,
    pos: Pos,
    name: &str,
    want: Option<&Type>,
    example: &str,
    report_missing: bool,
) -> Type {
    if let Some(Type::TPtr(element)) = want {
        return intern_composite(checker, Type::TPtr(Arc::clone(element)));
    }
    if report_missing {
        report_error(
            checker,
            pos,
            "E0998",
            &format!("{name} takes its element type from where the result goes, as in `{example}`"),
        );
    }

    Type::TVoid
}

fn check_ptr_alloc(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    pos: Pos,
    arguments: &[Arg],
    name: &str,
    want: Option<&Type>,
) -> Type {
    if !check_argument_count(checker, walker, arena, pos, arguments, name, 1) {
        return Type::TVoid;
    }
    check_argument_against(checker, walker, arena, arguments[0].value, &Type::TInt);

    finish_want_pointer(
        checker,
        pos,
        name,
        want,
        "const items: Ptr<int> = Ptr.alloc(4)",
        true,
    )
}

fn check_ptr_null(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    pos: Pos,
    arguments: &[Arg],
    name: &str,
    want: Option<&Type>,
) -> Type {
    if !check_argument_count(checker, walker, arena, pos, arguments, name, 0) {
        return Type::TVoid;
    }

    finish_want_pointer(
        checker,
        pos,
        name,
        want,
        "const none: Ptr<int> = Ptr.null()",
        true,
    )
}

fn check_ptr_free(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    pos: Pos,
    arguments: &[Arg],
    name: &str,
) -> Type {
    if check_argument_count(checker, walker, arena, pos, arguments, name, 1) {
        check_pointer_argument(checker, walker, arena, &arguments[0], name);
    }

    Type::TVoid
}

fn check_ptr_is_null(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    pos: Pos,
    arguments: &[Arg],
    name: &str,
) -> Type {
    if check_argument_count(checker, walker, arena, pos, arguments, name, 1) {
        check_pointer_argument(checker, walker, arena, &arguments[0], name);
    }

    Type::TBool
}

fn check_ptr_read(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    pos: Pos,
    arguments: &[Arg],
    name: &str,
) -> Type {
    if !check_argument_count(checker, walker, arena, pos, arguments, name, 1) {
        return Type::TVoid;
    }

    check_pointer_argument(checker, walker, arena, &arguments[0], name).unwrap_or(Type::TVoid)
}

fn check_ptr_write(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    pos: Pos,
    arguments: &[Arg],
    name: &str,
) -> Type {
    if !check_argument_count(checker, walker, arena, pos, arguments, name, 2) {
        return Type::TVoid;
    }
    if let Some(element) = check_pointer_argument(checker, walker, arena, &arguments[0], name) {
        check_argument_against(checker, walker, arena, arguments[1].value, &element);
        return Type::TVoid;
    }
    walker.check_expression(checker, arena, arguments[1].value, None);

    Type::TVoid
}

fn check_ptr_offset(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    pos: Pos,
    arguments: &[Arg],
    name: &str,
) -> Type {
    if !check_argument_count(checker, walker, arena, pos, arguments, name, 2) {
        return Type::TVoid;
    }
    let found = check_pointer_argument(checker, walker, arena, &arguments[0], name);
    check_argument_against(checker, walker, arena, arguments[1].value, &Type::TInt);
    if let Some(element) = found {
        return intern_composite(checker, Type::TPtr(Arc::new(element)));
    }

    Type::TVoid
}

fn check_ptr_cast(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    pos: Pos,
    arguments: &[Arg],
    name: &str,
    want: Option<&Type>,
) -> Type {
    if !check_argument_count(checker, walker, arena, pos, arguments, name, 1) {
        return Type::TVoid;
    }
    let found = check_pointer_argument(checker, walker, arena, &arguments[0], name);

    finish_want_pointer(
        checker,
        pos,
        name,
        want,
        "const bytes: Ptr<u8> = Ptr.cast(pointer)",
        found.is_some(),
    )
}

fn check_ptr_element(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    pos: Pos,
    arguments: &[Arg],
    name: &str,
) -> Type {
    if !check_argument_count(checker, walker, arena, pos, arguments, name, 2) {
        return Type::TVoid;
    }
    let found = check_pointer_argument(checker, walker, arena, &arguments[0], name);
    let index_type = walker.check_expression(checker, arena, arguments[1].value, Some(&Type::TInt));
    walker.expect_type(
        checker,
        get_expression_pos(arena, arguments[1].value),
        Some(&Type::TInt),
        &index_type,
    );
    if let Some(array_type) = found {
        if let Type::TFixedArray(pair) = &array_type {
            if index_type == Type::TInt {
                // Proven like a FixedArray element index
                walker.check_fixed_index(checker, arena, &array_type, arguments[1].value);
            }
            return intern_composite(checker, Type::TPtr(Arc::new(pair.0.clone())));
        }
        let array_name = type_string(checker, &array_type);
        report_error(
            checker,
            get_expression_pos(arena, arguments[0].value),
            "E0998",
            &format!("{name} takes a Ptr to a FixedArray, found Ptr<{array_name}>"),
        );
    }

    Type::TVoid
}

/// Checks a call into `std/ptr`
///
/// # Panics
///
/// Panics if `kind` is not a `std/ptr` builtin check
#[expect(
    clippy::too_many_arguments,
    reason = "checks builtin call with arena-allocated argument expressions"
)]
pub(crate) fn check_pointer_call(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    pos: Pos,
    arguments: &[Arg],
    name: &str,
    kind: &str,
    want: Option<&Type>,
) -> Type {
    match kind {
        "checkPtrAlloc" => check_ptr_alloc(checker, walker, arena, pos, arguments, name, want),
        "checkPtrNull" => check_ptr_null(checker, walker, arena, pos, arguments, name, want),
        "checkPtrCast" => check_ptr_cast(checker, walker, arena, pos, arguments, name, want),
        "checkPtrElement" => check_ptr_element(checker, walker, arena, pos, arguments, name),
        "checkPtrFree" => check_ptr_free(checker, walker, arena, pos, arguments, name),
        "checkPtrIsNull" => check_ptr_is_null(checker, walker, arena, pos, arguments, name),
        "checkPtrRead" => check_ptr_read(checker, walker, arena, pos, arguments, name),
        "checkPtrWrite" => check_ptr_write(checker, walker, arena, pos, arguments, name),
        "checkPtrOffset" => check_ptr_offset(checker, walker, arena, pos, arguments, name),
        _ => panic!("checkStdCall: no port of the check {kind} ({name})"),
    }
}
