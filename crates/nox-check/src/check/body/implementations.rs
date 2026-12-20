//! Trait implementation lookup and generic instance registration (`check/implementations.nra`)

use nox_syntax::ast::NodeId;

use crate::check::body::instances::add_func_instance;
use crate::check::check::{BodyRef, Checker, ProgramFunc, contains_type_parameter, set_ref};
use crate::check::genericimpl::find_implement_member;
use crate::check::traits::impl_func;
use crate::check::typebounds::type_bounds_hold;
use crate::collections::Map;
use crate::types::{Type, type_keys};

struct GenericInstance {
    generic: i32,
    arguments: Vec<Type>,
}

/// Finds an implementation of `name` in `trait_index` for `ty`, returning `None` if absent
pub fn find_implementation(
    checker: &mut Checker,
    ty: &Type,
    trait_index: i32,
    name: &str,
) -> Option<ProgramFunc> {
    if let Some(implementation) = impl_func(checker, ty, trait_index, name) {
        return Some(ProgramFunc::ImplFunc(
            implementation.block,
            implementation.index,
        ));
    }
    let member = find_generic_member(checker, ty, trait_index, name);
    if member < 0 {
        return None;
    }
    let instance = find_generic_instance(checker, ty);
    if !type_bounds_hold(checker, instance.generic, &instance.arguments) {
        return None;
    }
    let index = add_func_instance(checker, member, &instance.arguments);
    Some(ProgramFunc::InstanceFunc(index))
}

/// Looks up an implementation of `name` in `trait_index` for `ty` without mutating state
#[must_use]
pub fn lookup_implementation(
    checker: &Checker,
    ty: &Type,
    trait_index: i32,
    name: &str,
) -> Option<ProgramFunc> {
    if let Some(implementation) = impl_func(checker, ty, trait_index, name) {
        return Some(ProgramFunc::ImplFunc(
            implementation.block,
            implementation.index,
        ));
    }
    let member = find_generic_member(checker, ty, trait_index, name);
    if member < 0 {
        return None;
    }
    let instance = find_generic_instance(checker, ty);
    let key = format!("{member}|{}", type_keys(&instance.arguments));
    checker
        .func_instances
        .get(&key)
        .copied()
        .map(ProgramFunc::InstanceFunc)
}

/// Records the resolved trait implementation reference for call node `node_id`
pub fn set_implementation_ref(checker: &mut Checker, node_id: NodeId, program: ProgramFunc) {
    match program {
        ProgramFunc::ImplFunc(block, index) => {
            set_ref(checker, node_id, BodyRef::Implementation(block, index));
        }
        ProgramFunc::InstanceFunc(instance) => {
            let func_index = checker.instance_list[instance].func_index;
            set_ref(checker, node_id, BodyRef::Function(func_index));
            let body = checker.body;
            checker.bodies[body].instance_refs.insert(node_id, instance);
        }
        ProgramFunc::PlainFunc(func_index) => {
            set_ref(checker, node_id, BodyRef::Function(func_index));
        }
    }
}

/// Registers monomorphized instances for generic `implement` blocks
pub fn add_implement_instances(checker: &mut Checker) {
    let mut members: Map<i32, Vec<i32>> = Map::default();
    for implementation in &checker.implementations {
        let instance = find_generic_instance(checker, &implementation.for_type);
        if instance.generic < 0 {
            continue;
        }
        let found = members.entry(instance.generic).or_default();
        for member_fn in &implementation.functions {
            let member =
                find_implement_member(checker, implementation.scope, member_fn.declaration.pos);
            if member >= 0 {
                found.push(member);
            }
        }
    }
    if members.is_empty() {
        return;
    }
    for index in 0..checker.structs.len() {
        add_members_for(checker, &Type::TStruct(index), &members);
    }
    for index in 0..checker.enums.len() {
        add_members_for(checker, &Type::TEnum(index), &members);
    }
}

fn add_members_for(checker: &mut Checker, ty: &Type, members: &Map<i32, Vec<i32>>) {
    let instance = find_generic_instance(checker, ty);
    if instance.generic < 0 || contains_type_parameter(checker, ty) {
        return;
    }
    if let Some(found) = members.get(&instance.generic).cloned() {
        if !type_bounds_hold(checker, instance.generic, &instance.arguments) {
            return;
        }
        for member in found {
            add_func_instance(checker, member, &instance.arguments);
        }
    }
}

fn find_generic_member(checker: &Checker, ty: &Type, trait_index: i32, name: &str) -> i32 {
    let generic = find_generic_instance(checker, ty).generic;
    if generic < 0 {
        return -1;
    }
    let generic_info = &checker.generics[generic];
    let key = format!("{}|{}", generic_info.module, generic_info.name);
    let Some(&entry_index) = checker.type_trait_index.get(&key) else {
        return -1;
    };
    let Some(&block) = checker.type_traits[entry_index].blocks.get(&trait_index) else {
        return -1;
    };
    // Rejected implement blocks are stored as -1
    if block < 0 {
        return -1;
    }
    let impl_info = &checker.implementations[block];
    for implementation in &impl_info.functions {
        if implementation.name == name {
            return find_implement_member(checker, impl_info.scope, implementation.declaration.pos);
        }
    }
    -1
}

fn find_generic_instance(checker: &Checker, ty: &Type) -> GenericInstance {
    match ty {
        Type::TStruct(index) => GenericInstance {
            generic: checker.structs[*index].generic,
            arguments: checker.structs[*index].arguments.clone(),
        },
        Type::TEnum(index) => GenericInstance {
            generic: checker.enums[*index].generic,
            arguments: checker.enums[*index].arguments.clone(),
        },
        _ => GenericInstance {
            generic: -1,
            arguments: Vec::new(),
        },
    }
}
