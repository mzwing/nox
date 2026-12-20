//! The registry rows of `std/io`

use super::builtins::StdFuncRow;

pub(crate) const IO_FUNCS: &[StdFuncRow] = &[
    StdFuncRow {
        name: "Io.flush",
        module: "std/io",
        key: "flush",
        result: "void",
        effects: &["io"],
        doc: "Sends the text that `write` has buffered to standard output now.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Io.readAll",
        module: "std/io",
        key: "readAll",
        result: "Result<string, string>",
        effects: &["io", "alloc"],
        check: "fixed",
        doc: "Reads the rest of standard input as text. Input that is not valid UTF-8 is an `Err`.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Io.readBytes",
        module: "std/io",
        key: "readBytes",
        parameters: &["int"],
        parameter_names: &["count"],
        result: "Result<string, string>",
        effects: &["io", "alloc"],
        check: "fixed",
        doc: "Reads exactly `count` bytes of standard input as text. Fewer bytes before the input ends, a negative count or text that is not valid UTF-8 is an `Err`.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Io.readLine",
        module: "std/io",
        key: "readLine",
        result: "Result<Option<string>, string>",
        effects: &["io", "alloc"],
        check: "fixed",
        doc: "Reads the next line of standard input without its `\\n`, and gives `Ok(None)` at the end of the input. A `\\r` before the `\\n` stays in the line.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Io.write",
        module: "std/io",
        key: "write",
        parameters: &["string"],
        parameter_names: &["text"],
        result: "void",
        effects: &["io"],
        doc: "Writes text to standard output, without a line end. The text can wait in a buffer until `flush` or the end of the program.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Io.writeError",
        module: "std/io",
        key: "writeError",
        parameters: &["string"],
        parameter_names: &["text"],
        result: "void",
        effects: &["io"],
        doc: "Writes text to standard error, without a line end.",
        ..StdFuncRow::DEFAULT
    },
];
