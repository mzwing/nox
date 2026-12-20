//! Resolves type strings in std registry rows (`std/stdtypes.nra`)

use std::sync::Arc;

use crate::check::check::{Checker, intern_composite};
use crate::check::resolve::{find_tuple_type, instantiate};
use crate::types::Type;

const PRIMS: &[(&str, Type)] = &[
    ("int", Type::TInt),
    ("f64", Type::TF64),
    ("bool", Type::TBool),
    ("char", Type::TChar),
    ("string", Type::TStr),
    ("bytes", Type::TBytes),
    ("void", Type::TVoid),
    ("StringBuilder", Type::TStringBuilder),
    ("Handle", Type::THandle),
    ("Sync", Type::TSync),
    ("i8", Type::TI8),
    ("i16", Type::TI16),
    ("i32", Type::TI32),
    ("u8", Type::TU8),
    ("u16", Type::TU16),
    ("u32", Type::TU32),
    ("u64", Type::TU64),
    ("f32", Type::TF32),
    ("Range", Type::TRange),
];

/// Resolves a type signature string from the std registry
///
/// # Panics
///
/// Panics if `text` names an unknown generic or unknown primitive type
#[must_use]
pub(crate) fn std_type(checker: &mut Checker, text: &str) -> Type {
    if let Some(inner) = text.strip_prefix("#[").and_then(|s| s.strip_suffix(']')) {
        let elements = split_top(inner)
            .into_iter()
            .map(|part| std_type(checker, part))
            .collect();
        return find_tuple_type(checker, elements);
    }
    if let Some(open) = text.find('<') {
        let head = &text[..open];
        let inner = &text[open + 1..text.len() - 1];
        let mut arguments: Vec<Type> = split_top(inner)
            .into_iter()
            .map(|part| std_type(checker, part))
            .collect();
        return match head {
            "Array" => intern_composite(checker, Type::TArray(Arc::new(arguments.remove(0)))),
            "Ptr" => intern_composite(checker, Type::TPtr(Arc::new(arguments.remove(0)))),
            "Box" => intern_composite(checker, Type::TBox(Arc::new(arguments.remove(0)))),
            "Async" => intern_composite(checker, Type::TAsync(Arc::new(arguments.remove(0)))),
            "Map" => {
                let value = arguments.remove(1);
                let key = arguments.remove(0);
                intern_composite(checker, Type::TMap(Arc::new((key, value))))
            }
            _ => {
                if let Some(&generic) = checker.scopes[0].generics.get(head) {
                    instantiate(checker, generic, arguments)
                } else {
                    panic!("stdType: unknown generic {head}")
                }
            }
        };
    }
    for (name, ty) in PRIMS {
        if *name == text {
            return ty.clone();
        }
    }
    panic!("stdType: unknown type {text}")
}

fn split_top(text: &str) -> Vec<&str> {
    let mut parts = Vec::new();
    let mut depth = 0_i32;
    let mut start = 0_usize;
    for (index, byte) in text.bytes().enumerate() {
        match byte {
            b'<' | b'[' => depth += 1,
            b'>' | b']' => depth -= 1,
            b',' if depth == 0 => {
                parts.push(text[start..index].trim());
                start = index + 1;
            }
            _ => {}
        }
    }
    parts.push(text[start..].trim());
    parts
}
