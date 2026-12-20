//! The registry rows of `std/ptr`

use smol_str::SmolStr;

use super::builtins::{StdFuncRow, StdType};

pub(crate) const POINTER_FUNCS: &[StdFuncRow] = &[
    StdFuncRow {
        name: "Ptr.alloc",
        module: "std/ptr",
        key: "alloc",
        effects: &["alloc", "unsafe"],
        check: "checkPtrAlloc",
        signature: "<T>(count: int): Ptr<T>",
        doc: "Allocates zeroed memory for `count` values of `T` and gives a pointer to the first. It stays allocated until `Ptr.free`.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Ptr.cast",
        module: "std/ptr",
        key: "cast",
        effects: &["unsafe"],
        check: "checkPtrCast",
        signature: "<T, U>(pointer: Ptr<T>): Ptr<U>",
        doc: "Gives the same address as a pointer to `U`. Nothing checks that the memory holds a `U`.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Ptr.element",
        module: "std/ptr",
        key: "element",
        effects: &["unsafe"],
        check: "checkPtrElement",
        signature: "<T, const N: int>(pointer: Ptr<FixedArray<T, N>>, index: int): Ptr<T>",
        note: "index: a constant or a name proven to be 0 to N - 1",
        doc: "Gives a pointer to element `index` of the `FixedArray` the pointer points at.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Ptr.free",
        module: "std/ptr",
        key: "free",
        effects: &["unsafe"],
        check: "checkPtrFree",
        signature: "<T>(pointer: Ptr<T>)",
        doc: "Frees memory that `Ptr.alloc` gave. A null pointer does nothing, and any later use of the pointer is undefined.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Ptr.isNull",
        module: "std/ptr",
        key: "isNull",
        check: "checkPtrIsNull",
        signature: "<T>(pointer: Ptr<T>): bool",
        doc: "Tells whether the pointer is null. It reads no memory, so it needs no `unsafe` block.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Ptr.null",
        module: "std/ptr",
        key: "null",
        check: "checkPtrNull",
        signature: "<T>(): Ptr<T>",
        doc: "Gives a null pointer. It reads no memory, so it needs no `unsafe` block.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Ptr.offset",
        module: "std/ptr",
        key: "offset",
        effects: &["unsafe"],
        check: "checkPtrOffset",
        signature: "<T>(pointer: Ptr<T>, count: int): Ptr<T>",
        doc: "Gives the pointer moved by `count` values of `T`, which may be negative. Nothing checks that the result is inside the allocation.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Ptr.read",
        module: "std/ptr",
        key: "read",
        effects: &["unsafe"],
        check: "checkPtrRead",
        signature: "<T>(pointer: Ptr<T>): T",
        doc: "Reads the value the pointer points at. Nothing checks that the pointer is valid or not null.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Ptr.write",
        module: "std/ptr",
        key: "write",
        effects: &["unsafe"],
        check: "checkPtrWrite",
        signature: "<T>(pointer: Ptr<T>, value: T)",
        doc: "Writes `value` where the pointer points. Nothing checks that the pointer is valid or not null.",
        ..StdFuncRow::DEFAULT
    },
];

pub(crate) fn list_pointer_types() -> Vec<StdType> {
    let functions = POINTER_FUNCS
        .iter()
        .map(|builtin| SmolStr::new(builtin.key))
        .collect();
    vec![StdType {
        module: SmolStr::new_static("std/ptr"),
        name: SmolStr::new_static("Ptr"),
        type_parameters: SmolStr::new_static("<T>"),
        functions,
        doc: "The address of a `T`, with no reference count. `T` must hold no counted value, such as a string or an array.".to_owned(),
    }]
}
