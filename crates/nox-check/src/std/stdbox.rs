//! The registry rows of `std/box`

use super::builtins::StdFuncRow;

pub(crate) const BOX_FUNCS: &[StdFuncRow] = &[StdFuncRow {
    name: "Box.new",
    module: "std/box",
    key: "new",
    effects: &["alloc"],
    check: "checkBoxNew",
    signature: "<T>(value: T): Box<T>",
    doc: "Puts value in a new box, read back with `box.value`, so a struct can hold a value of its own type.",
    ..StdFuncRow::DEFAULT
}];
