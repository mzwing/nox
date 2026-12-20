//! The registry rows of `std/simd` (D112)

use smol_str::SmolStr;

use super::builtins::{StdFuncRow, StdType};

const SIMD_NOTE: &str = "V: a vector type such as I32x4 (listed above), M: the signed integer vector of the same shape (its mask), L: the lane type of V, N: its lane count";
const SIMD_SHIFT_NOTE: &str = "V: a vector type such as I32x4 (listed above), M: the signed integer vector of the same shape (its mask), L: the lane type of V, N: its lane count; count: a constant from 0 to the lane bits - 1, or a name checked against both ends";
const SIMD_SHUFFLE_NOTE: &str = "V: a vector type such as I32x4 (listed above), M: the signed integer vector of the same shape (its mask), L: the lane type of V, N: its lane count; lanes: a list literal of constants, one per lane";
const SIMD_LANE_NOTE: &str = "V: a vector type such as I32x4 (listed above), M: the signed integer vector of the same shape (its mask), L: the lane type of V, N: its lane count; index: a constant or a name proven to be 0 to N - 1";

pub(crate) const SIMD_FUNCS: &[StdFuncRow] = &[
    StdFuncRow {
        name: "Simd.abs",
        module: "std/simd",
        key: "abs",
        check: "checkSimdAbs",
        signature: "<V>(vector: V): V",
        note: SIMD_NOTE,
        doc: "Gives the absolute value of each lane. On integer lanes the most negative value stays negative, because the negation wraps.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Simd.all",
        module: "std/simd",
        key: "all",
        check: "checkSimdTest",
        signature: "<M>(mask: M): bool",
        note: SIMD_NOTE,
        doc: "Tells whether every lane of the mask is not zero.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Simd.any",
        module: "std/simd",
        key: "any",
        check: "checkSimdTest",
        signature: "<M>(mask: M): bool",
        note: SIMD_NOTE,
        doc: "Tells whether at least one lane of the mask is not zero.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Simd.equal",
        module: "std/simd",
        key: "equal",
        check: "checkSimdCompare",
        signature: "<V, M>(first: V, second: V): M",
        note: SIMD_NOTE,
        doc: "Gives a mask with `-1` in each lane where they are equal and `0` elsewhere. A NaN lane is never equal.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Simd.fromFixed",
        module: "std/simd",
        key: "fromFixed",
        check: "checkSimdFromFixed",
        signature: "<L, const N: int, V>(values: FixedArray<L, N>): V",
        note: SIMD_NOTE,
        doc: "Makes a vector from a `FixedArray` with the same lane type and lane count, lane 0 first.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Simd.greater",
        module: "std/simd",
        key: "greater",
        check: "checkSimdCompare",
        signature: "<V, M>(first: V, second: V): M",
        note: SIMD_NOTE,
        doc: "Gives a mask with `-1` in each lane where the first is greater and `0` elsewhere. A NaN lane gives `0`.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Simd.greaterOrEqual",
        module: "std/simd",
        key: "greaterOrEqual",
        check: "checkSimdCompare",
        signature: "<V, M>(first: V, second: V): M",
        note: SIMD_NOTE,
        doc: "Gives a mask with `-1` in each lane where the first is greater or equal and `0` elsewhere. A NaN lane gives `0`.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Simd.less",
        module: "std/simd",
        key: "less",
        check: "checkSimdCompare",
        signature: "<V, M>(first: V, second: V): M",
        note: SIMD_NOTE,
        doc: "Gives a mask with `-1` in each lane where the first is less and `0` elsewhere. A NaN lane gives `0`.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Simd.lessOrEqual",
        module: "std/simd",
        key: "lessOrEqual",
        check: "checkSimdCompare",
        signature: "<V, M>(first: V, second: V): M",
        note: SIMD_NOTE,
        doc: "Gives a mask with `-1` in each lane where the first is less or equal and `0` elsewhere. A NaN lane gives `0`.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Simd.load",
        module: "std/simd",
        key: "load",
        check: "checkSimdLoad",
        signature: "<V, L>(items: Array<L>, start: int): Option<V>",
        note: SIMD_NOTE,
        doc: "Reads one vector from `items` starting at index `start`, or gives `None` when the lanes do not all fit inside the array.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Simd.max",
        module: "std/simd",
        key: "max",
        check: "checkSimdMinMax",
        signature: "<V>(first: V, second: V): V",
        note: SIMD_NOTE,
        doc: "Gives the larger lane of the two vectors in each position. Where either lane is NaN, the result takes the lane of `second`.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Simd.min",
        module: "std/simd",
        key: "min",
        check: "checkSimdMinMax",
        signature: "<V>(first: V, second: V): V",
        note: SIMD_NOTE,
        doc: "Gives the smaller lane of the two vectors in each position. Where either lane is NaN, the result takes the lane of `second`.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Simd.notEqual",
        module: "std/simd",
        key: "notEqual",
        check: "checkSimdCompare",
        signature: "<V, M>(first: V, second: V): M",
        note: SIMD_NOTE,
        doc: "Gives a mask with `-1` in each lane where they differ and `0` elsewhere. A NaN lane always differs.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Simd.select",
        module: "std/simd",
        key: "select",
        check: "checkSimdSelect",
        signature: "<M, V>(mask: M, ifTrue: V, ifFalse: V): V",
        note: SIMD_NOTE,
        doc: "Takes the bits of `ifTrue` where the mask bits are set and the bits of `ifFalse` elsewhere. A mask from a comparison picks whole lanes.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Simd.shiftLeft",
        module: "std/simd",
        key: "shiftLeft",
        check: "checkSimdShift",
        signature: "<V>(vector: V, count: int): V",
        note: SIMD_SHIFT_NOTE,
        doc: "Shifts every lane left by `count` bits. The bits shifted out of the lane are lost.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Simd.shiftRight",
        module: "std/simd",
        key: "shiftRight",
        check: "checkSimdShift",
        signature: "<V>(vector: V, count: int): V",
        note: SIMD_SHIFT_NOTE,
        doc: "Shifts every lane right by `count` bits. Signed lanes copy their sign bit and unsigned lanes fill with zeros.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Simd.shuffle",
        module: "std/simd",
        key: "shuffle",
        check: "checkSimdShuffle",
        signature: "<V>(vector: V, lanes: Array<int>): V",
        note: SIMD_SHUFFLE_NOTE,
        doc: "Gives a vector whose lane `i` is the lane of `vector` named by `lanes[i]`.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Simd.splat",
        module: "std/simd",
        key: "splat",
        check: "checkSimdSplat",
        signature: "<V, L>(value: L): V",
        note: SIMD_NOTE,
        doc: "Makes a vector with `value` in every lane.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Simd.store",
        module: "std/simd",
        key: "store",
        mutables: &[true, false, false],
        check: "checkSimdStore",
        signature: "<V, L>(mutable items: Array<L>, start: int, vector: V): bool",
        note: SIMD_NOTE,
        doc: "Writes the lanes into `items` from index `start` and gives `true`. When the lanes do not all fit, it writes nothing and gives `false`.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Simd.sum",
        module: "std/simd",
        key: "sum",
        check: "checkSimdSum",
        signature: "<V, L>(vector: V): L",
        note: SIMD_NOTE,
        doc: "Adds all the lanes. Integer lanes wrap, and float lanes are added in pairs, so rounding can differ from a left to right sum.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Simd.toFixed",
        module: "std/simd",
        key: "toFixed",
        check: "checkSimdToFixed",
        signature: "<V, L, const N: int>(vector: V): FixedArray<L, N>",
        note: SIMD_NOTE,
        doc: "Copies the lanes of the vector into a `FixedArray`, lane 0 first.",
        ..StdFuncRow::DEFAULT
    },
    StdFuncRow {
        name: "Simd.withLane",
        module: "std/simd",
        key: "withLane",
        check: "checkSimdWithLane",
        signature: "<V, L>(vector: V, index: int, value: L): V",
        note: SIMD_LANE_NOTE,
        doc: "Gives a copy of the vector with lane `index` set to `value`.",
        ..StdFuncRow::DEFAULT
    },
];

struct LaneSpec {
    kind: &'static str,
    name: &'static str,
    lane_bytes: i32,
    base_count: i32,
    is_unsigned: bool,
    is_float: bool,
}

const LANE_SPECS: &[LaneSpec] = &[
    LaneSpec {
        kind: "I",
        name: "i8",
        lane_bytes: 1,
        base_count: 16,
        is_unsigned: false,
        is_float: false,
    },
    LaneSpec {
        kind: "U",
        name: "u8",
        lane_bytes: 1,
        base_count: 16,
        is_unsigned: true,
        is_float: false,
    },
    LaneSpec {
        kind: "I",
        name: "i16",
        lane_bytes: 2,
        base_count: 8,
        is_unsigned: false,
        is_float: false,
    },
    LaneSpec {
        kind: "U",
        name: "u16",
        lane_bytes: 2,
        base_count: 8,
        is_unsigned: true,
        is_float: false,
    },
    LaneSpec {
        kind: "I",
        name: "i32",
        lane_bytes: 4,
        base_count: 4,
        is_unsigned: false,
        is_float: false,
    },
    LaneSpec {
        kind: "U",
        name: "u32",
        lane_bytes: 4,
        base_count: 4,
        is_unsigned: true,
        is_float: false,
    },
    LaneSpec {
        kind: "I",
        name: "int",
        lane_bytes: 8,
        base_count: 2,
        is_unsigned: false,
        is_float: false,
    },
    LaneSpec {
        kind: "U",
        name: "u64",
        lane_bytes: 8,
        base_count: 2,
        is_unsigned: true,
        is_float: false,
    },
    LaneSpec {
        kind: "F",
        name: "f32",
        lane_bytes: 4,
        base_count: 4,
        is_unsigned: false,
        is_float: true,
    },
    LaneSpec {
        kind: "F",
        name: "f64",
        lane_bytes: 8,
        base_count: 2,
        is_unsigned: false,
        is_float: true,
    },
];

pub(crate) fn list_simd_types() -> Vec<StdType> {
    let mut types = Vec::new();
    for factor in [1, 2] {
        for spec in LANE_SPECS {
            let count = spec.base_count * factor;
            let functions = SIMD_FUNCS
                .iter()
                .map(|builtin| builtin.key)
                .filter(|&key| {
                    if key == "abs" && spec.is_unsigned {
                        return false;
                    }
                    let integer_only = matches!(key, "any" | "all" | "shiftLeft" | "shiftRight");
                    !(integer_only && spec.is_float)
                })
                .map(SmolStr::new_static)
                .collect();
            let lane_bits = spec.lane_bytes * 8;
            let total_bits = spec.lane_bytes * count * 8;
            let name = SmolStr::new(format!("{}{lane_bits}x{count}", spec.kind));
            let doc = if spec.is_float {
                format!(
                    "A {total_bits}-bit vector of {count} `{}` lanes.",
                    spec.name
                )
            } else {
                format!(
                    "A {total_bits}-bit vector of {count} `{}` lanes. `+`, `-` and `*` wrap in each lane.",
                    spec.name
                )
            };
            types.push(StdType {
                module: SmolStr::new_static("std/simd"),
                name,
                type_parameters: SmolStr::default(),
                functions,
                doc,
            });
        }
    }
    types
}
