//! The registry rows of `std/char`

use super::builtins::StdFuncRow;

pub(crate) const CHAR_FUNCS: &[StdFuncRow] = &[
    StdFuncRow {
        name: "Char.code",
        module: "std/char",
        key: "code",
        parameters: &["char"],
        parameter_names: &["character"],
        result: "int",
        doc: "Returns the Unicode code point of the character.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Char.fromCode",
        module: "std/char",
        key: "fromCode",
        parameters: &["int"],
        parameter_names: &["code"],
        result: "Option<char>",
        check: "fixed",
        doc: "Returns the character with the code point, or `None` for a value below 0, above U+10FFFF, or a surrogate from U+D800 to U+DFFF.",
        ..StdFuncRow::DEFAULT
    },
];
