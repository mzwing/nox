//! The registry rows of `std/int`

use super::builtins::StdFuncRow;

pub(crate) const INT_FUNCS: &[StdFuncRow] = &[
    StdFuncRow {
        name: "Int.abs",
        module: "std/int",
        key: "abs",
        parameters: &["int"],
        parameter_names: &["value"],
        result: "int",
        doc: "Gives the absolute value. The smallest `int` has no positive counterpart and comes back unchanged.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Int.parse",
        module: "std/int",
        key: "parse",
        parameters: &["string", "int"],
        parameter_names: &["text", "base"],
        result: "Result<int, string>",
        effects: &["alloc"],
        check: "fixed",
        doc: "Reads text in `base` (2 to 36) as an `int`. The text is an optional `-` and digits only, with no `+`, spaces or `0x` prefix, and a number outside 64 bits is an error.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Int.toHex",
        module: "std/int",
        key: "toHex",
        parameters: &["int"],
        parameter_names: &["value"],
        result: "string",
        effects: &["alloc"],
        doc: "Writes the value in lowercase base 16 with no `0x` prefix. A negative value gets a leading `-`, not its two's complement.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Int.toString",
        module: "std/int",
        key: "toString",
        parameters: &["int"],
        parameter_names: &["value"],
        result: "string",
        effects: &["alloc"],
        doc: "Writes the value in base 10, with a leading `-` when it is negative.",
        ..StdFuncRow::DEFAULT
    },
];
