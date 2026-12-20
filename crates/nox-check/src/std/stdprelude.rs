//! The registry rows of the prelude (`assert`, `copy`, `panic`, `print`)

use super::builtins::StdFuncRow;

pub(crate) const PRELUDE_FUNCS: &[StdFuncRow] = &[
    StdFuncRow {
        name: "assert",
        module: "",
        key: "assert",
        parameters: &["bool"],
        parameter_names: &["condition"],
        result: "void",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "copy",
        module: "",
        key: "copy",
        check: "checkCopy",
        signature: "<T>(value: T): T",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "panic",
        module: "",
        key: "panic",
        parameters: &["string"],
        parameter_names: &["message"],
        result: "void",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "print",
        module: "",
        key: "print",
        parameters: &["string"],
        parameter_names: &["text"],
        result: "void",
        effects: &["io"],
        ..StdFuncRow::DEFAULT
    },
];
