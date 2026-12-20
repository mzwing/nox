//! The registry rows of `std/float`

use super::builtins::StdFuncRow;

pub(crate) const FLOAT_FUNCS: &[StdFuncRow] = &[
    StdFuncRow {
        name: "Float.fromInt",
        module: "std/float",
        key: "fromInt",
        parameters: &["int"],
        parameter_names: &["value"],
        result: "f64",
        doc: "Converts an `int` to `f64`. An integer beyond 2 to the power 53 rounds to the nearest `f64`.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Float.sqrt",
        module: "std/float",
        key: "sqrt",
        parameters: &["f64"],
        parameter_names: &["value"],
        result: "f64",
        doc: "Gives the square root. A negative value gives NaN.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Float.toString",
        module: "std/float",
        key: "toString",
        parameters: &["f64"],
        parameter_names: &["value"],
        result: "string",
        effects: &["alloc"],
        doc: "Writes the shortest text that reads back as the same value, in plain form (`0.5`, `3.0`) with at least one digit after the point, or in exponent form (`1e+21`, `5e-324`) for magnitudes of 1e21 and above or below 1e-6, which has no point when one digit is enough. NaN and the infinities are `nan`, `inf` and `-inf`.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Float.toFixed",
        module: "std/float",
        key: "toFixed",
        parameters: &["f64", "int"],
        parameter_names: &["value", "digits"],
        result: "Option<string>",
        effects: &["alloc"],
        doc: "Writes the value with `digits` digits after the point, rounded. Gives `None` when `digits` is below 0 or above 20.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Float.truncate",
        module: "std/float",
        key: "truncate",
        parameters: &["f64"],
        parameter_names: &["value"],
        result: "Option<int>",
        doc: "Drops the fraction and gives the `int`. Gives `None` for NaN, the infinities and any value outside the `int` range.",
        ..StdFuncRow::DEFAULT
    },
];
