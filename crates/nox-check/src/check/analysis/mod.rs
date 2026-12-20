//! Post-body static analysis, const evaluation, effects, sharing, and hygiene passes

use nox_syntax::ast::NodeId;

use crate::check::check::{BodyRef, Checker, find_body_slot};
use crate::types::Type;

pub mod consteval;
pub(crate) mod constfunctions;
pub(crate) mod conststd;
pub(crate) mod deadcode;
pub mod effects;
pub(crate) mod externs;
pub(crate) mod sharedresults;
pub mod sharedwrites;
pub(crate) mod unused;

pub(super) fn read_body_ref(checker: &Checker, body_index: i32, node_id: NodeId) -> &BodyRef {
    if body_index < 0 {
        return &BodyRef::Unresolved;
    }
    let body = &checker.bodies[body_index];
    let slot = find_body_slot(body, node_id);
    if slot < 0 {
        &BodyRef::Unresolved
    } else {
        body.refs.get(slot).unwrap_or(&BodyRef::Unresolved)
    }
}

pub(super) fn find_body_node_type(
    checker: &Checker,
    body_index: i32,
    node_id: NodeId,
) -> Option<&Type> {
    if body_index < 0 {
        return None;
    }
    let body = &checker.bodies[body_index];
    let slot = find_body_slot(body, node_id);
    if slot < 0 {
        None
    } else {
        body.types.get(slot).and_then(Option::as_ref)
    }
}

pub(super) fn read_body_type(checker: &Checker, body_index: i32, node_id: NodeId) -> &Type {
    find_body_node_type(checker, body_index, node_id).unwrap_or(&Type::TVoid)
}

pub(super) fn find_body_declared_local(checker: &Checker, body_index: i32, node_id: NodeId) -> i32 {
    if body_index < 0 {
        return -1;
    }
    let body = &checker.bodies[body_index];
    let slot = find_body_slot(body, node_id);
    if slot < 0 {
        -1
    } else {
        body.declared.get(slot).copied().unwrap_or(-1)
    }
}
