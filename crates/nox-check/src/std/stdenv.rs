//! The registry rows of `std/env`

use super::builtins::StdFuncRow;

pub(crate) const ENV_FUNCS: &[StdFuncRow] = &[
    StdFuncRow {
        name: "Env.args",
        module: "std/env",
        key: "args",
        result: "Array<string>",
        effects: &["io", "alloc"],
        check: "fixed",
        doc: "Gives the command line arguments, the program name first. A byte that is not valid UTF-8 becomes U+FFFD.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Env.get",
        module: "std/env",
        key: "get",
        parameters: &["string"],
        parameter_names: &["name"],
        result: "Option<string>",
        effects: &["io", "alloc"],
        check: "fixed",
        doc: "Gives the value of an environment variable, or `None` when it is not set. A byte that is not valid UTF-8 becomes U+FFFD.",
        ..StdFuncRow::DEFAULT
    },
];
