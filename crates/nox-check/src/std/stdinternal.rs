//! The registry rows of `std/internal` (cell, coroutine, float, probe, math, clock, terminal, entropy)

use smol_str::SmolStr;

use super::builtins::{StdFunc, StdFuncRow};

pub(crate) const INTERNAL_CELL_FUNCS: &[StdFuncRow] = &[StdFuncRow {
    name: "CellSlot.store",
    module: "std/internal/cell",
    key: "store",
    check: "checkCellStore",
    ..StdFuncRow::DEFAULT
}];

pub(crate) const INTERNAL_COROUTINE_FUNCS: &[StdFuncRow] = &[
    StdFuncRow {
        name: "Co.next",
        module: "std/internal/coroutine",
        key: "next",
        mutables: &[true],
        effects: &["alloc"],
        check: "checkCoResume",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Co.panicMessage",
        module: "std/internal/coroutine",
        key: "panicMessage",
        parameters: &[],
        result: "string",
        effects: &["alloc"],
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Co.panicked",
        module: "std/internal/coroutine",
        key: "panicked",
        parameters: &[],
        result: "bool",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Co.resume",
        module: "std/internal/coroutine",
        key: "resume",
        mutables: &[true, false],
        effects: &["alloc"],
        check: "checkCoResume",
        ..StdFuncRow::DEFAULT
    },
];

pub(crate) const INTERNAL_FLOAT_FUNCS: &[StdFuncRow] = &[StdFuncRow {
    name: "FloatText.parse",
    module: "std/internal/float",
    key: "parse",
    parameters: &["string"],
    result: "f64",
    ..StdFuncRow::DEFAULT
}];

pub(crate) const INTERNAL_PROBE_FUNCS: &[StdFuncRow] = &[StdFuncRow {
    name: "Probe.code",
    module: "std/internal/probe",
    key: "code",
    parameters: &["char"],
    result: "int",
    ..StdFuncRow::DEFAULT
}];

const MATH_UNARY_NAMES: &[&str] = &[
    "floor", "ceil", "round", "trunc", "sin", "cos", "tan", "exp", "log",
];

const MATH_BINARY_NAMES: &[&str] = &["atan2", "pow"];

pub(crate) fn internal_math_funcs() -> Vec<StdFunc> {
    let mut rows = Vec::new();
    for &key in MATH_UNARY_NAMES {
        rows.push(StdFunc {
            name: SmolStr::new(format!("Libm.{key}")),
            module: SmolStr::new_static("std/internal/math"),
            key: SmolStr::new(key),
            parameters: vec![SmolStr::new_static("f64")],
            result: SmolStr::new_static("f64"),
            ..StdFunc::default()
        });
    }
    for &key in MATH_BINARY_NAMES {
        rows.push(StdFunc {
            name: SmolStr::new(format!("Libm.{key}")),
            module: SmolStr::new_static("std/internal/math"),
            key: SmolStr::new(key),
            parameters: vec![SmolStr::new_static("f64"), SmolStr::new_static("f64")],
            result: SmolStr::new_static("f64"),
            ..StdFunc::default()
        });
    }
    rows
}

pub(crate) const INTERNAL_CLOCK_FUNCS: &[StdFuncRow] = &[
    StdFuncRow {
        name: "Clock.monotonicNanos",
        module: "std/internal/clock",
        key: "monotonicNanos",
        parameters: &[],
        result: "int",
        effects: &["io"],
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Clock.wallMillis",
        module: "std/internal/clock",
        key: "wallMillis",
        parameters: &[],
        result: "int",
        effects: &["io"],
        ..StdFuncRow::DEFAULT
    },
];

pub(crate) const INTERNAL_TERMINAL_FUNCS: &[StdFuncRow] = &[
    StdFuncRow {
        name: "Tty.isTerminal",
        module: "std/internal/terminal",
        key: "isTerminal",
        parameters: &["int"],
        result: "bool",
        effects: &["io"],
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Tty.columns",
        module: "std/internal/terminal",
        key: "columns",
        parameters: &["int"],
        result: "int",
        effects: &["io"],
        ..StdFuncRow::DEFAULT
    },
];

pub(crate) const INTERNAL_ENTROPY_FUNCS: &[StdFuncRow] = &[StdFuncRow {
    name: "Entropy.seed",
    module: "std/internal/entropy",
    key: "seed",
    parameters: &[],
    result: "int",
    effects: &["io"],
    ..StdFuncRow::DEFAULT
}];
