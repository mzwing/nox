//! The registry rows of `std/path`

use super::builtins::StdFuncRow;

pub(crate) const PATH_FUNCS: &[StdFuncRow] = &[
    StdFuncRow {
        name: "Path.basename",
        module: "std/path",
        key: "basename",
        parameters: &["string"],
        parameter_names: &["path"],
        result: "string",
        effects: &["alloc"],
        doc: "Gives the last part of the path, ignoring trailing separators. The root `/` gives `\"\"`.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Path.dirname",
        module: "std/path",
        key: "dirname",
        parameters: &["string"],
        parameter_names: &["path"],
        result: "string",
        effects: &["alloc"],
        doc: "Gives the path without its last part, or `.` when it has only one part.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Path.extname",
        module: "std/path",
        key: "extname",
        parameters: &["string"],
        parameter_names: &["path"],
        result: "string",
        effects: &["alloc"],
        doc: "Gives the last part's extension from its last dot, such as `.txt`, or `\"\"` when it has none. A name whose only dot is its first character, such as `.profile`, has none.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Path.join",
        module: "std/path",
        key: "join",
        parameters: &["string", "string"],
        parameter_names: &["first", "second"],
        result: "string",
        effects: &["alloc"],
        doc: "Joins two paths with `/` and normalizes the result, removing `.` parts and resolving `..`. An absolute `second` is still added after `first`, not used alone.",
        ..StdFuncRow::DEFAULT
    },
];
