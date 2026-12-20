//! Helpers shared by std module call checks (`std/stdcheckhelp.nra`)

use nox_syntax::arena::{AstArena, ExprId};
use nox_syntax::ast::{Arg, Pos};

use crate::check::check::{Checker, Walker, get_expression_pos, report_error};
use crate::check::resolve::instantiate;
use crate::types::Type;

pub(crate) fn check_argument_count(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    pos: Pos,
    arguments: &[Arg],
    name: &str,
    count: usize,
) -> bool {
    if arguments.len() != count {
        report_error(
            checker,
            pos,
            "E0311",
            &format!("{name} takes {count} arguments, found {}", arguments.len()),
        );
        walker.check_arguments_loosely(checker, arena, arguments);
        return false;
    }
    true
}

pub(crate) fn check_argument_against(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    argument: ExprId,
    expected: &Type,
) {
    let found = walker.check_expression(checker, arena, argument, Some(expected));
    checker.loose_functions = true;
    walker.expect_type(
        checker,
        get_expression_pos(arena, argument),
        Some(expected),
        &found,
    );
    checker.loose_functions = false;
}

pub(crate) fn make_prelude_enum(
    checker: &mut Checker,
    name: &str,
    type_arguments: Vec<Type>,
) -> Type {
    if let Some(&generic) = checker.scopes[0].generics.get(name) {
        instantiate(checker, generic, type_arguments)
    } else {
        Type::TVoid
    }
}
