//! The registry rows of `std/bytes`

use super::builtins::StdFuncRow;

pub(crate) const BYTES_FUNCS: &[StdFuncRow] = &[
    StdFuncRow {
        name: "Bytes.at",
        module: "std/bytes",
        key: "at",
        parameters: &["bytes", "int"],
        parameter_names: &["data", "index"],
        result: "Option<u8>",
        doc: "Returns the byte at `index`, or `None` when the index is outside the data.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Bytes.concat",
        module: "std/bytes",
        key: "concat",
        parameters: &["bytes", "bytes"],
        parameter_names: &["first", "second"],
        result: "bytes",
        effects: &["alloc"],
        doc: "Returns `first` followed by `second` as one `bytes` value.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Bytes.fromArray",
        module: "std/bytes",
        key: "fromArray",
        parameters: &["Array<u8>"],
        parameter_names: &["items"],
        result: "bytes",
        effects: &["alloc"],
        doc: "Copies an array of bytes into a `bytes` value.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Bytes.fromString",
        module: "std/bytes",
        key: "fromString",
        parameters: &["string"],
        parameter_names: &["text"],
        result: "bytes",
        doc: "Returns the UTF-8 bytes of the text, without copying them.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Bytes.length",
        module: "std/bytes",
        key: "length",
        parameters: &["bytes"],
        parameter_names: &["data"],
        result: "int",
        doc: "Returns the number of bytes.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Bytes.slice",
        module: "std/bytes",
        key: "slice",
        parameters: &["bytes", "int", "int"],
        parameter_names: &["data", "start", "end"],
        result: "Option<bytes>",
        effects: &["alloc"],
        doc: "Returns the bytes from `start` up to but not including `end`, or `None` when the range is outside the data or `start` is after `end`.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Bytes.toArray",
        module: "std/bytes",
        key: "toArray",
        parameters: &["bytes"],
        parameter_names: &["data"],
        result: "Array<u8>",
        effects: &["alloc"],
        doc: "Copies the bytes into a new `Array<u8>`.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Bytes.toString",
        module: "std/bytes",
        key: "toString",
        parameters: &["bytes"],
        parameter_names: &["data"],
        result: "Result<string, string>",
        effects: &["alloc"],
        check: "fixed",
        doc: "Returns the bytes as a string, or an error that names the offset of the first byte that is not valid UTF-8.",
        ..StdFuncRow::DEFAULT
    },
];
