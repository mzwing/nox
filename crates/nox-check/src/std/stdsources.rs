//! The registry rows of source-only std modules, `std/build`, and `std/cstring`

use super::builtins::StdFuncRow;

pub(crate) const CELL_FUNCS: &[StdFuncRow] = &[StdFuncRow::source("std/cell")];
pub(crate) const COROUTINE_FUNCS: &[StdFuncRow] = &[StdFuncRow::source("std/coroutine")];
pub(crate) const JSON_FUNCS: &[StdFuncRow] = &[StdFuncRow::source("std/json")];
pub(crate) const LOG_FUNCS: &[StdFuncRow] = &[StdFuncRow::source("std/log")];
pub(crate) const HASH_FUNCS: &[StdFuncRow] = &[StdFuncRow::source("std/hash")];
pub(crate) const MATH_FUNCS: &[StdFuncRow] = &[StdFuncRow::source("std/math")];
pub(crate) const TIME_FUNCS: &[StdFuncRow] = &[StdFuncRow::source("std/time")];
pub(crate) const RANDOM_FUNCS: &[StdFuncRow] = &[StdFuncRow::source("std/random")];
pub(crate) const OPTION_FUNCS: &[StdFuncRow] = &[StdFuncRow::source("std/option")];
pub(crate) const SHAPE_FUNCS: &[StdFuncRow] = &[StdFuncRow::source("std/shape")];
pub(crate) const PROPERTY_FUNCS: &[StdFuncRow] = &[StdFuncRow::source("std/test/property")];
pub(crate) const FIXED_ARRAY_FUNCS: &[StdFuncRow] = &[StdFuncRow::source("std/fixedarray")];
pub(crate) const TEMPLATE_FUNCS: &[StdFuncRow] = &[StdFuncRow::source("std/template")];
pub(crate) const ITERATOR_FUNCS: &[StdFuncRow] = &[StdFuncRow::source("std/iterator")];
pub(crate) const ARGS_FUNCS: &[StdFuncRow] = &[StdFuncRow::source("std/args")];
pub(crate) const ARENA_FUNCS: &[StdFuncRow] = &[StdFuncRow::source("std/arena")];
pub(crate) const SET_FUNCS: &[StdFuncRow] = &[StdFuncRow::source("std/set")];
pub(crate) const DIGEST_FUNCS: &[StdFuncRow] = &[StdFuncRow::source("std/digest")];
pub(crate) const SEMVER_FUNCS: &[StdFuncRow] = &[StdFuncRow::source("std/semver")];
pub(crate) const TOML_FUNCS: &[StdFuncRow] = &[StdFuncRow::source("std/toml")];
pub(crate) const TERMINAL_FUNCS: &[StdFuncRow] = &[StdFuncRow::source("std/terminal")];
pub(crate) const REGEX_FUNCS: &[StdFuncRow] = &[StdFuncRow::source("std/regex")];
pub(crate) const UNICODE_FUNCS: &[StdFuncRow] = &[
    StdFuncRow::source("std/unicode"),
    StdFuncRow::source("std/internal/unicode"),
];
pub(crate) const URL_FUNCS: &[StdFuncRow] = &[StdFuncRow::source("std/url")];

pub(crate) const BUILD_FUNCS: &[StdFuncRow] = &[
    StdFuncRow::source("std/build"),
    StdFuncRow {
        name: "Host.os",
        module: "std/internal/host",
        key: "os",
        parameters: &[],
        result: "int",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Host.arch",
        module: "std/internal/host",
        key: "arch",
        parameters: &[],
        result: "int",
        ..StdFuncRow::DEFAULT
    },
];

pub(crate) const CSTRING_FUNCS: &[StdFuncRow] = &[
    StdFuncRow::source("std/cstring"),
    StdFuncRow {
        name: "CText.pointer",
        module: "std/internal/cstring",
        key: "pointer",
        parameters: &["string"],
        result: "Ptr<u8>",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "CText.read",
        module: "std/internal/cstring",
        key: "read",
        parameters: &["Ptr<u8>"],
        result: "bytes",
        effects: &["alloc", "unsafe"],
        ..StdFuncRow::DEFAULT
    },
];
