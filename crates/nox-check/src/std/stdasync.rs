//! The registry rows of `std/async` and `std/internal/async`

use super::builtins::StdFuncRow;

pub(crate) const ASYNC_FUNCS: &[StdFuncRow] = &[StdFuncRow::source("std/async")];

pub(crate) const INTERNAL_ASYNC_FUNCS: &[StdFuncRow] = &[
    StdFuncRow {
        name: "Tasks.idle",
        module: "std/internal/async",
        key: "idle",
        parameters: &[],
        result: "Async<void>",
        effects: &["alloc"],
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Tasks.sleep",
        module: "std/internal/async",
        key: "sleep",
        parameters: &["int"],
        result: "Async<int>",
        effects: &["io", "alloc"],
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Tasks.then",
        module: "std/internal/async",
        key: "then",
        effects: &["alloc"],
        check: "checkTasks",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Tasks.cancel",
        module: "std/internal/async",
        key: "cancel",
        check: "checkTasks",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Tasks.finished",
        module: "std/internal/async",
        key: "finished",
        check: "checkTasks",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Tasks.value",
        module: "std/internal/async",
        key: "value",
        check: "checkTasks",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Tasks.runUntilDone",
        module: "std/internal/async",
        key: "runUntilDone",
        check: "checkTasks",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Tasks.winner",
        module: "std/internal/async",
        key: "winner",
        parameters: &[],
        result: "Async<int>",
        effects: &["alloc"],
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Tasks.keepInputs",
        module: "std/internal/async",
        key: "keepInputs",
        parameters: &[],
        result: "void",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Tasks.observe",
        module: "std/internal/async",
        key: "observe",
        check: "checkTasks",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Tasks.unobserve",
        module: "std/internal/async",
        key: "unobserve",
        check: "checkTasks",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Tasks.next",
        module: "std/internal/async",
        key: "next",
        effects: &["alloc"],
        check: "checkTasks",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Tasks.watch",
        module: "std/internal/async",
        key: "watch",
        effects: &["alloc"],
        check: "checkTasks",
        ..StdFuncRow::DEFAULT
    },
];
