//! Table of std slot-storing calls read by the shared-write check (`check/slotstores.nra`)

use nox_syntax::ast::NodeId;

use crate::check::check::{BodyRef, Checker, get_ref};
use crate::types::Type;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct SlotStore {
    pub holder: i32,
    pub value: i32,
}

struct SlotRow {
    module: &'static str,
    name: &'static str,
    holder: i32,
    value: i32,
}

const SLOT_ROWS: &[SlotRow] = &[
    SlotRow {
        module: "std/cell",
        name: "create",
        holder: -1,
        value: 0,
    },
    SlotRow {
        module: "std/cell",
        name: "set",
        holder: 0,
        value: 1,
    },
    SlotRow {
        module: "std/shared",
        name: "create",
        holder: -1,
        value: 0,
    },
    SlotRow {
        module: "std/shared",
        name: "set",
        holder: 0,
        value: 1,
    },
    SlotRow {
        module: "std/channel",
        name: "send",
        holder: 0,
        value: 1,
    },
    SlotRow {
        module: "std/arena",
        name: "insert",
        holder: 0,
        value: 1,
    },
    SlotRow {
        module: "std/arena",
        name: "set",
        holder: 0,
        value: 2,
    },
];

#[must_use]
pub(crate) fn find_slot_store(checker: &Checker, node_id: NodeId) -> Option<SlotStore> {
    if let BodyRef::Function(index) = get_ref(checker, node_id) {
        let info = &checker.functions[*index];
        for row in SLOT_ROWS {
            if row.module == info.module && row.name == info.name {
                return Some(SlotStore {
                    holder: row.holder,
                    value: row.value,
                });
            }
        }
    }
    None
}

#[must_use]
pub(crate) fn is_slot_handle(checker: &Checker, ty: &Type) -> bool {
    if let Type::TStruct(index) = ty {
        let info = &checker.structs[*index];
        if info.module == "std/cell" || info.module == "std/shared" {
            return true;
        }
        return info.module == "std/channel" && (info.name == "Sender" || info.name == "Receiver");
    }
    false
}
