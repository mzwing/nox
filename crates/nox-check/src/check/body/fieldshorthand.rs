//! Field shorthand hint attachment (`check/fieldshorthand.nra`)

use nox_syntax::ast::FieldInit;

use crate::check::check::Checker;

/// Returns the current count of recorded checker errors
#[must_use]
pub const fn count_errors(checker: &Checker) -> usize {
    checker.errors.len()
}

/// Appends a field-shorthand explanation to any `E0203` emitted for `field`
pub fn add_shorthand_hint(checker: &mut Checker, field: &FieldInit, errors_before: usize) {
    if !field.is_shorthand {
        return;
    }
    for error in &mut checker.errors[errors_before..] {
        if error.code == "E0203" && error.pos == field.pos {
            error.message = format!(
                "{}; the field shorthand `{}` reads a variable named {}",
                error.message, field.name, field.name
            );
        }
    }
}
