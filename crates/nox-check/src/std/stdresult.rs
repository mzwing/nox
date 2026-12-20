//! The registry rows of `std/result`

use super::builtins::StdFuncRow;

pub(crate) const RESULT_FUNCS: &[StdFuncRow] = &[
    StdFuncRow {
        name: "Result.andThen",
        module: "std/result",
        key: "andThen",
        effects: &["alloc"],
        callbacks: &[1],
        check: "checkResultAndThen",
        signature: "<T, U, E>(result: Result<T, E>, next: (T) => Result<U, E>): Result<U, E>",
        doc: "Returns the result that `next(value)` gives for `Ok(value)`, and passes an `Err` on without calling next.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Result.err",
        module: "std/result",
        key: "err",
        effects: &["alloc"],
        check: "checkResultToOption",
        signature: "<T, E>(result: Result<T, E>): Option<E>",
        doc: "Returns `Some(error)` for `Err(error)`, and `None` for an `Ok`.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Result.map",
        module: "std/result",
        key: "map",
        effects: &["alloc"],
        callbacks: &[1],
        check: "checkResultMap",
        signature: "<T, U, E>(result: Result<T, E>, transform: (T) => U): Result<U, E>",
        doc: "Returns `Ok(transform(value))` for `Ok(value)`, and passes an `Err` on without calling transform.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Result.mapErr",
        module: "std/result",
        key: "mapErr",
        effects: &["alloc"],
        callbacks: &[1],
        check: "checkResultMap",
        signature: "<T, E, F>(result: Result<T, E>, transform: (E) => F): Result<T, F>",
        doc: "Returns `Err(transform(error))` for `Err(error)`, and passes an `Ok` on without calling transform.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Result.ok",
        module: "std/result",
        key: "ok",
        effects: &["alloc"],
        check: "checkResultToOption",
        signature: "<T, E>(result: Result<T, E>): Option<T>",
        doc: "Returns `Some(value)` for `Ok(value)`, and `None` for an `Err`.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Result.withDefault",
        module: "std/result",
        key: "withDefault",
        check: "checkResultWithDefault",
        signature: "<T, E>(result: Result<T, E>, fallback: T): T",
        doc: "Returns the value of an `Ok`, or fallback for an `Err`.",
        ..StdFuncRow::DEFAULT
    },
];
