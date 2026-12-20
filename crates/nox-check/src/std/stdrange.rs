//! The registry rows of `std/range`

use super::builtins::StdFuncRow;

pub(crate) const RANGE_FUNCS: &[StdFuncRow] = &[
    StdFuncRow {
        name: "Range.between",
        module: "std/range",
        key: "between",
        check: "checkRangeBetween",
        signature: "(start: int, end: int): Range",
        doc: "Counts from start up to but not including end, and is empty when end is not above start.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Range.stepped",
        module: "std/range",
        key: "stepped",
        check: "checkRangeStepped",
        signature: "(start: int, end: int, step: int): Range",
        doc: "Counts from start by step, up to but not including end, and counts down when step is negative. A step of 0 known only at run time gives an empty range.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Range.upTo",
        module: "std/range",
        key: "upTo",
        check: "checkRangeUpTo",
        signature: "(count: int): Range",
        doc: "Counts from 0 up to but not including count.",
        ..StdFuncRow::DEFAULT
    },
];
