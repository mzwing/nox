//! The registry rows of `std/signal` and `std/internal/signal`

use super::builtins::StdFuncRow;

pub(crate) const SIGNAL_FUNCS: &[StdFuncRow] = &[StdFuncRow::source("std/signal")];

pub(crate) const INTERNAL_SIGNAL_FUNCS: &[StdFuncRow] = &[
    StdFuncRow {
        name: "Signals.start",
        module: "std/internal/signal",
        key: "start",
        parameters: &[],
        result: "int",
        effects: &["io"],
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Signals.take",
        module: "std/internal/signal",
        key: "take",
        parameters: &["int"],
        result: "int",
        effects: &["io"],
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Signals.wait",
        module: "std/internal/signal",
        key: "wait",
        parameters: &["int"],
        result: "Async<int>",
        effects: &["io", "alloc"],
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Signals.message",
        module: "std/internal/signal",
        key: "message",
        parameters: &["int"],
        result: "string",
        effects: &["alloc"],
        ..StdFuncRow::DEFAULT
    },
];
