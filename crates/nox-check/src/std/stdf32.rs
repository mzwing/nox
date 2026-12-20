//! The registry rows of `std/f32`

use super::builtins::StdFuncRow;

pub(crate) const F32_FUNCS: &[StdFuncRow] = &[
    StdFuncRow {
        name: "F32.from",
        module: "std/f32",
        key: "from",
        check: "checkF32From",
        signature: "<T>(value: T): f32",
        doc: "Converts an `f64` or an integer to `f32`, rounding to the nearest `f32`.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "F32.truncate",
        module: "std/f32",
        key: "truncate",
        parameters: &["f32"],
        parameter_names: &["value"],
        result: "Option<int>",
        doc: "Drops the fraction and gives the `int`. Gives `None` for NaN, the infinities and any value outside the `int` range.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "F32.toString",
        module: "std/f32",
        key: "toString",
        parameters: &["f32"],
        parameter_names: &["value"],
        result: "string",
        effects: &["alloc"],
        doc: "Writes the shortest text that reads back as the same `f32`, in plain form (`0.5`, `3.0`) with at least one digit after the point, or in exponent form (`1e+21`, `5e-324`) for magnitudes of 1e21 and above or below 1e-6, which has no point when one digit is enough. NaN and the infinities are `nan`, `inf` and `-inf`.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Float.from",
        module: "std/float",
        key: "from",
        check: "checkF32FloatFrom",
        signature: "<T>(value: T): f64",
        doc: "Converts an `f32` or an integer to `f64`. An `f32` converts exactly, and an integer beyond 2 to the power 53 rounds to the nearest `f64`.",
        ..StdFuncRow::DEFAULT
    },
];
