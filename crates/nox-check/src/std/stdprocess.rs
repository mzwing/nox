//! The registry rows of `std/process`

use super::builtins::StdFuncRow;

pub(crate) const INTERNAL_PROCESS_FUNCS: &[StdFuncRow] = &[StdFuncRow {
    name: "Spawn.run",
    module: "std/internal/process",
    key: "run",
    parameters: &[
        "string",
        "Array<string>",
        "string",
        "bool",
        "Array<string>",
        "Array<string>",
        "string",
        "bool",
    ],
    result: "Result<#[int, string, string], string>",
    effects: &["io", "alloc"],
    ..StdFuncRow::DEFAULT
}];

pub(crate) const PROCESS_FUNCS: &[StdFuncRow] = &[
    StdFuncRow {
        name: "Process.cwd",
        module: "std/process",
        key: "cwd",
        parameters: &[],
        parameter_names: &[],
        result: "Result<string, string>",
        effects: &["io", "alloc"],
        check: "fixed",
        doc: "Gives the absolute path of the working folder. A byte that is not valid UTF-8 becomes U+FFFD.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Process.exit",
        module: "std/process",
        key: "exit",
        parameters: &["int"],
        parameter_names: &["code"],
        result: "void",
        effects: &["io"],
        check: "fixed",
        doc: "Ends the program at once with the exit code, after it writes out buffered output.",
        ..StdFuncRow::DEFAULT
    },
];
