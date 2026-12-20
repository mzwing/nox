//! The registry rows of `std/net` and `std/internal/asyncio`

use super::builtins::StdFuncRow;

pub(crate) const ASYNC_IO_FUNCS: &[StdFuncRow] = &[StdFuncRow::source("std/net")];

pub(crate) const INTERNAL_ASYNC_IO_FUNCS: &[StdFuncRow] = &[
    StdFuncRow {
        name: "Handles.listen",
        module: "std/internal/asyncio",
        key: "listen",
        parameters: &["string", "int"],
        result: "Handle",
        effects: &["io", "alloc"],
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Handles.connect",
        module: "std/internal/asyncio",
        key: "connect",
        parameters: &["string", "int"],
        result: "Handle",
        effects: &["io", "alloc"],
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Handles.connected",
        module: "std/internal/asyncio",
        key: "connected",
        parameters: &["Handle"],
        result: "int",
        effects: &["io"],
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Handles.lookup",
        module: "std/internal/asyncio",
        key: "lookup",
        parameters: &["string"],
        result: "Handle",
        effects: &["io", "alloc"],
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Handles.lookupResult",
        module: "std/internal/asyncio",
        key: "lookupResult",
        parameters: &["Handle"],
        result: "string",
        effects: &["io", "alloc"],
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Handles.isNumeric",
        module: "std/internal/asyncio",
        key: "isNumeric",
        parameters: &["string"],
        result: "bool",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Handles.accept",
        module: "std/internal/asyncio",
        key: "accept",
        parameters: &["Handle"],
        result: "Handle",
        effects: &["io", "alloc"],
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Handles.localPort",
        module: "std/internal/asyncio",
        key: "localPort",
        parameters: &["Handle"],
        result: "int",
        effects: &["io"],
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Handles.read",
        module: "std/internal/asyncio",
        key: "read",
        parameters: &["Handle", "int"],
        result: "bytes",
        effects: &["io", "alloc"],
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Handles.write",
        module: "std/internal/asyncio",
        key: "write",
        parameters: &["Handle", "bytes", "int"],
        result: "int",
        effects: &["io"],
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Handles.wait",
        module: "std/internal/asyncio",
        key: "wait",
        parameters: &["Handle", "bool"],
        result: "Async<int>",
        effects: &["io", "alloc"],
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Handles.cancelled",
        module: "std/internal/asyncio",
        key: "cancelled",
        parameters: &[],
        result: "bool",
        effects: &["io"],
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Handles.error",
        module: "std/internal/asyncio",
        key: "error",
        parameters: &[],
        result: "int",
        effects: &["io"],
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Handles.retry",
        module: "std/internal/asyncio",
        key: "retry",
        parameters: &["int"],
        result: "bool",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Handles.acceptAgain",
        module: "std/internal/asyncio",
        key: "acceptAgain",
        parameters: &["int"],
        result: "bool",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Handles.busy",
        module: "std/internal/asyncio",
        key: "busy",
        parameters: &["int"],
        result: "bool",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Handles.pending",
        module: "std/internal/asyncio",
        key: "pending",
        parameters: &["int"],
        result: "bool",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Handles.message",
        module: "std/internal/asyncio",
        key: "message",
        parameters: &["int"],
        result: "string",
        effects: &["alloc"],
        ..StdFuncRow::DEFAULT
    },
];
