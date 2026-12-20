//! The registry rows of `std/map`

use super::builtins::StdFuncRow;

pub(crate) const MAP_FUNCS: &[StdFuncRow] = &[
    StdFuncRow {
        name: "Map.entries",
        module: "std/map",
        key: "entries",
        effects: &["alloc"],
        check: "checkMapIter",
        signature: "<K, V>(map: Map<K, V>): Array<#[K, V]>",
        doc: "Returns each key with its value as a new array, in the order the keys were added.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Map.keys",
        module: "std/map",
        key: "keys",
        effects: &["alloc"],
        check: "checkMapIter",
        signature: "<K, V>(map: Map<K, V>): Array<K>",
        doc: "Returns the keys as a new array, in the order they were added.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Map.remove",
        module: "std/map",
        key: "remove",
        mutables: &[true, false],
        effects: &["alloc"],
        check: "checkMapRemove",
        signature: "<K, V>(mutable map: Map<K, V>, key: K): bool",
        doc: "Removes the entry of key and returns `true`, or returns `false` when the map has no such key.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Map.update",
        module: "std/map",
        key: "update",
        mutables: &[true, false, false, false],
        effects: &["alloc"],
        callbacks: &[3],
        check: "checkMapUpdate",
        signature: "<K, V>(mutable map: Map<K, V>, key: K, initial: V, change: (V) => V)",
        doc: "Stores `change(value)` for key, where value is the stored value, or initial when the map has no such key.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Map.size",
        module: "std/map",
        key: "size",
        check: "checkMapSize",
        signature: "<K, V>(map: Map<K, V>): int",
        doc: "Returns the number of entries in the map.",
        ..StdFuncRow::DEFAULT
    },
];
