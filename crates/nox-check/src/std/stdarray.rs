//! The registry rows of `std/array`

use super::builtins::StdFuncRow;

const LOOP_SOURCE_NOTE: &str = "only as the source of a for ... of loop";

pub(crate) const ARRAY_FUNCS: &[StdFuncRow] = &[
    StdFuncRow {
        name: "Array.entries",
        module: "std/array",
        key: "entries",
        check: "checkArrayLength",
        signature: "<T>(items: Array<T>): Array<#[int, T]>",
        note: LOOP_SOURCE_NOTE,
        doc: "Gives each index with its item, and can only be the source of a `for ... of` loop.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Array.filled",
        module: "std/array",
        key: "filled",
        effects: &["alloc"],
        check: "checkArrayFilled",
        signature: "<T>(value: T, count: int): Option<Array<T>>",
        doc: "Returns an array of count copies of value, or `None` when count is negative.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Array.length",
        module: "std/array",
        key: "length",
        check: "checkArrayLength",
        signature: "<T>(items: Array<T>): int",
        doc: "Returns the number of items in the array.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Array.push",
        module: "std/array",
        key: "push",
        mutables: &[true, false],
        effects: &["alloc"],
        check: "checkArrayPush",
        signature: "<T>(mutable items: Array<T>, item: T)",
        doc: "Adds item at the end of the array.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Array.truncate",
        module: "std/array",
        key: "truncate",
        mutables: &[true, false],
        check: "checkArrayTruncate",
        signature: "<T>(mutable items: Array<T>, length: int)",
        doc: "Shortens the array to its first length items, and leaves it unchanged when it is not longer than that. A negative length empties it.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Array.withCapacity",
        module: "std/array",
        key: "withCapacity",
        effects: &["alloc"],
        check: "checkArrayWithCapacity",
        signature: "<T>(count: int): Array<T>",
        doc: "Creates an empty array with room for count items before it grows. The element type comes from the expected type, so the call needs a type annotation.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Array.values",
        module: "std/array",
        key: "values",
        check: "checkArrayLength",
        signature: "<T>(items: Array<T>): Array<T>",
        note: LOOP_SOURCE_NOTE,
        doc: "Gives each item of the array, and can only be the source of a `for ... of` loop.",
        ..StdFuncRow::DEFAULT
    },
];
