//! The registry rows of `std/i8`, `std/i16`, `std/i32`, `std/u8`, `std/u16`, `std/u32`, `std/u64`,
//! and integer conversions of `std/int`

use smol_str::SmolStr;

use super::builtins::StdFunc;

pub(crate) struct SizedRow {
    pub prefix: &'static str,
    pub path: &'static str,
    pub type_text: &'static str,
    pub bits: i32,
    pub is_signed: bool,
}

pub(crate) const SIZED_ROWS: &[SizedRow] = &[
    SizedRow {
        prefix: "Int",
        path: "std/int",
        type_text: "int",
        bits: 64,
        is_signed: true,
    },
    SizedRow {
        prefix: "I8",
        path: "std/i8",
        type_text: "i8",
        bits: 8,
        is_signed: true,
    },
    SizedRow {
        prefix: "I16",
        path: "std/i16",
        type_text: "i16",
        bits: 16,
        is_signed: true,
    },
    SizedRow {
        prefix: "I32",
        path: "std/i32",
        type_text: "i32",
        bits: 32,
        is_signed: true,
    },
    SizedRow {
        prefix: "U8",
        path: "std/u8",
        type_text: "u8",
        bits: 8,
        is_signed: false,
    },
    SizedRow {
        prefix: "U16",
        path: "std/u16",
        type_text: "u16",
        bits: 16,
        is_signed: false,
    },
    SizedRow {
        prefix: "U32",
        path: "std/u32",
        type_text: "u32",
        bits: 32,
        is_signed: false,
    },
    SizedRow {
        prefix: "U64",
        path: "std/u64",
        type_text: "u64",
        bits: 64,
        is_signed: false,
    },
];

pub(crate) fn find_row(prefix: &str) -> &'static SizedRow {
    SIZED_ROWS
        .iter()
        .find(|row| row.prefix == prefix)
        .unwrap_or_else(|| panic!("stdsized: no integer type with the module prefix {prefix}"))
}

pub(crate) const fn converts_losslessly(source: &SizedRow, target: &SizedRow) -> bool {
    if source.is_signed == target.is_signed {
        return source.bits <= target.bits;
    }
    !source.is_signed && target.is_signed && source.bits < target.bits
}

fn write_source_types(target: &SizedRow, lossless_only: bool) -> String {
    let types: Vec<&str> = SIZED_ROWS
        .iter()
        .filter(|source| !lossless_only || converts_losslessly(source, target))
        .map(|source| source.type_text)
        .collect();
    types.join(" | ")
}

fn conversion_funcs(row: &SizedRow) -> Vec<StdFunc> {
    let lossless = write_source_types(row, true);
    let integers = write_source_types(row, false);
    let ty = SmolStr::new_static(row.type_text);
    let path = SmolStr::new_static(row.path);
    let option_ty = SmolStr::new(format!("Option<{ty}>"));
    let first_second = vec![SmolStr::new_static("first"), SmolStr::new_static("second")];
    let alloc = vec![SmolStr::new_static("alloc")];
    vec![
        StdFunc {
            name: SmolStr::new(format!("{}.from", row.prefix)),
            module: path.clone(),
            key: SmolStr::new_static("from"),
            check: SmolStr::new_static("checkSizedFrom"),
            signature: format!("<T: {lossless}>(value: T): {ty}"),
            doc: format!(
                "Converts an integer whose type always fits in `{ty}`, so no value is lost. Any other type is a compile error, and `tryFrom` or `wrap` take those."
            ),
            ..StdFunc::default()
        },
        StdFunc {
            name: SmolStr::new(format!("{}.tryFrom", row.prefix)),
            module: path.clone(),
            key: SmolStr::new_static("tryFrom"),
            effects: alloc.clone(),
            check: SmolStr::new_static("checkSizedTryFrom"),
            signature: format!("<T: {integers}>(value: T): Option<{ty}>"),
            doc: format!(
                "Converts any integer to `{ty}`, or gives `None` when the value is outside the range of `{ty}`."
            ),
            ..StdFunc::default()
        },
        StdFunc {
            name: SmolStr::new(format!("{}.wrap", row.prefix)),
            module: path.clone(),
            key: SmolStr::new_static("wrap"),
            check: SmolStr::new_static("checkSizedWrap"),
            signature: format!("<T: {integers}>(value: T): {ty}"),
            doc: format!(
                "Converts any integer to `{ty}` by keeping its low {} bits, so a value outside the range wraps around.",
                row.bits
            ),
            ..StdFunc::default()
        },
        StdFunc {
            name: SmolStr::new(format!("{}.addChecked", row.prefix)),
            module: path.clone(),
            key: SmolStr::new_static("addChecked"),
            parameters: vec![ty.clone(), ty.clone()],
            parameter_names: first_second.clone(),
            result: option_ty.clone(),
            effects: alloc.clone(),
            doc: format!(
                "Adds two `{ty}` values, or gives `None` when the sum overflows, where `+` would wrap."
            ),
            ..StdFunc::default()
        },
        StdFunc {
            name: SmolStr::new(format!("{}.subChecked", row.prefix)),
            module: path.clone(),
            key: SmolStr::new_static("subChecked"),
            parameters: vec![ty.clone(), ty.clone()],
            parameter_names: first_second.clone(),
            result: option_ty.clone(),
            effects: alloc.clone(),
            doc: format!(
                "Subtracts `second` from `first`, or gives `None` when the result overflows `{ty}`, where `-` would wrap."
            ),
            ..StdFunc::default()
        },
        StdFunc {
            name: SmolStr::new(format!("{}.mulChecked", row.prefix)),
            module: path,
            key: SmolStr::new_static("mulChecked"),
            parameters: vec![ty.clone(), ty],
            parameter_names: first_second,
            result: option_ty,
            effects: alloc,
            doc: format!(
                "Multiplies two `{}` values, or gives `None` when the product overflows, where `*` would wrap.",
                row.type_text
            ),
            ..StdFunc::default()
        },
    ]
}

pub(crate) fn int_conversion_funcs() -> Vec<StdFunc> {
    conversion_funcs(find_row("Int"))
}

pub(crate) fn sized_funcs() -> Vec<StdFunc> {
    let mut rows = Vec::new();
    for row in SIZED_ROWS {
        if row.prefix == "Int" {
            continue;
        }
        rows.extend(conversion_funcs(row));
        let ty = row.type_text;
        let path = SmolStr::new_static(row.path);
        rows.push(StdFunc {
            name: SmolStr::new(format!("{}.toString", row.prefix)),
            module: path.clone(),
            key: SmolStr::new_static("toString"),
            parameters: vec![SmolStr::new_static(ty)],
            parameter_names: vec![SmolStr::new_static("value")],
            result: SmolStr::new_static("string"),
            effects: vec![SmolStr::new_static("alloc")],
            doc: "Writes the value in base 10.".to_owned(),
            ..StdFunc::default()
        });
        rows.push(StdFunc {
            name: SmolStr::new(format!("{}.parse", row.prefix)),
            module: path,
            key: SmolStr::new_static("parse"),
            parameters: vec![SmolStr::new_static("string"), SmolStr::new_static("int")],
            parameter_names: vec![SmolStr::new_static("text"), SmolStr::new_static("base")],
            result: SmolStr::new(format!("Result<{ty}, string>")),
            effects: vec![SmolStr::new_static("alloc")],
            check: SmolStr::new_static("fixed"),
            doc: format!(
                "Reads text in `base` (2 to 36) as a value of type `{ty}`. The text is an optional `-` and digits only, with no `+`, spaces or `0x` prefix, and a number outside the range of `{ty}` is an error."
            ),
            ..StdFunc::default()
        });
    }
    rows
}
