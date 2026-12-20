//! The registry rows of `std/thread` and `std/internal/thread`

use super::builtins::StdFuncRow;

pub(crate) const THREAD_FUNCS: &[StdFuncRow] = &[
    StdFuncRow::source("std/thread"),
    StdFuncRow::source("std/parallel"),
    StdFuncRow::source("std/channel"),
    StdFuncRow::source("std/shared"),
    StdFuncRow::source("std/atomic"),
];

pub(crate) const INTERNAL_THREAD_FUNCS: &[StdFuncRow] = &[
    StdFuncRow {
        name: "Threads.start",
        module: "std/internal/thread",
        key: "start",
        effects: &["alloc"],
        check: "checkThreads",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Threads.join",
        module: "std/internal/thread",
        key: "join",
        parameters: &["int"],
        result: "void",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Threads.cores",
        module: "std/internal/thread",
        key: "cores",
        parameters: &[],
        result: "int",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Threads.sync",
        module: "std/internal/thread",
        key: "sync",
        parameters: &[],
        result: "Sync",
        effects: &["alloc"],
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Threads.end",
        module: "std/internal/thread",
        key: "end",
        parameters: &["Sync", "int"],
        result: "Sync",
        effects: &["alloc"],
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Threads.syncChecked",
        module: "std/internal/thread",
        key: "syncChecked",
        parameters: &[],
        result: "Sync",
        effects: &["alloc"],
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Threads.enter",
        module: "std/internal/thread",
        key: "enter",
        parameters: &["Sync"],
        result: "bool",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Threads.lock",
        module: "std/internal/thread",
        key: "lock",
        parameters: &["Sync"],
        result: "void",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Threads.unlock",
        module: "std/internal/thread",
        key: "unlock",
        parameters: &["Sync"],
        result: "void",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Threads.wait",
        module: "std/internal/thread",
        key: "wait",
        parameters: &["Sync", "int"],
        result: "void",
        effects: &["io"],
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Threads.wakeOne",
        module: "std/internal/thread",
        key: "wakeOne",
        parameters: &["Sync", "int"],
        result: "void",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Threads.wakeAll",
        module: "std/internal/thread",
        key: "wakeAll",
        parameters: &["Sync", "int"],
        result: "void",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Threads.ends",
        module: "std/internal/thread",
        key: "ends",
        parameters: &["Sync", "int"],
        result: "int",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Threads.take",
        module: "std/internal/thread",
        key: "take",
        check: "checkThreads",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Threads.result",
        module: "std/internal/thread",
        key: "result",
        check: "checkThreads",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Threads.share",
        module: "std/internal/thread",
        key: "share",
        check: "checkThreads",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Threads.peek",
        module: "std/internal/thread",
        key: "peek",
        check: "checkThreads",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Threads.atomicLoad",
        module: "std/internal/thread",
        key: "atomicLoad",
        check: "checkThreads",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Threads.atomicStore",
        module: "std/internal/thread",
        key: "atomicStore",
        check: "checkThreads",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Threads.atomicExchange",
        module: "std/internal/thread",
        key: "atomicExchange",
        check: "checkThreads",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Threads.atomicAdd",
        module: "std/internal/thread",
        key: "atomicAdd",
        check: "checkThreads",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Threads.atomicCompareExchange",
        module: "std/internal/thread",
        key: "atomicCompareExchange",
        check: "checkThreads",
        ..StdFuncRow::DEFAULT
    },
];
