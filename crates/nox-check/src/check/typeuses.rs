//! How a type writes its `uses` list (`check/typeuses.nra`)

use smol_str::SmolStr;

/// Formats a trailing ` uses ...` clause for effectful types, or empty when pure
#[must_use]
pub fn write_type_uses(effects: &[SmolStr]) -> String {
    if effects.is_empty() {
        return String::new();
    }
    format!(" uses {}", write_type_effects(effects))
}

/// Formats effect names as a single name or a parenthesized comma-separated list
#[must_use]
pub fn write_type_effects(effects: &[SmolStr]) -> String {
    // The part after `uses`: `io`, or `(io, alloc)`
    if effects.len() == 1 {
        return effects[0].to_string();
    }
    let mut text = String::from("(");
    for (index, effect) in effects.iter().enumerate() {
        if index > 0 {
            text.push_str(", ");
        }
        text.push_str(effect);
    }
    text.push(')');
    text
}
