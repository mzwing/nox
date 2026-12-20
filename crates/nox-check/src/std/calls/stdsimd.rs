//! Call checks for `std/simd` (`std/stdsimd.nra`)

use std::sync::Arc;

use nox_syntax::arena::{AstArena, ExprId};
use nox_syntax::ast::{Arg, Expr, Pos};

use crate::check::check::{
    Checker, Walker, get_expression_pos, intern_composite, report_error, type_string,
};
use crate::check::operands::{check_shift_count, find_typed_constant};
use crate::check::simdtypes::{
    find_mask_type, find_unsigned_twin, find_vector_for, is_float_vector, is_unsigned_vector,
};
use crate::std::stdcheckhelp::{check_argument_against, check_argument_count, make_prelude_enum};
use crate::types::{Type, find_lane_size};

fn check_vector_argument(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    argument: &Arg,
    name: &str,
) -> Option<Type> {
    let found = walker.check_expression(checker, arena, argument.value, None);
    if matches!(found, Type::TVector(_, _)) {
        return Some(found);
    }
    if found != Type::TVoid {
        let found_text = type_string(checker, &found);
        report_error(
            checker,
            get_expression_pos(arena, argument.value),
            "E1256",
            &format!("{name} takes a vector, found {found_text}"),
        );
    }

    None
}

fn check_simd_splat(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    pos: Pos,
    arguments: &[Arg],
    name: &str,
    want: Option<&Type>,
) -> Type {
    if !check_argument_count(checker, walker, arena, pos, arguments, name, 1) {
        return Type::TVoid;
    }
    if let Some(vector @ Type::TVector(lane, _)) = want {
        check_argument_against(checker, walker, arena, arguments[0].value, lane);

        return vector.clone();
    }
    walker.check_arguments_loosely(checker, arena, arguments);
    report_error(
        checker,
        pos,
        "E1254",
        &format!(
            "{name} takes its vector type from where the result goes or from a type argument, as in `const ones: F32x4 = Simd.splat(1.0)` or `Simd.splat<F32x4>(1.0)`"
        ),
    );

    Type::TVoid
}

fn check_simd_from_fixed(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    pos: Pos,
    arguments: &[Arg],
    name: &str,
    want: Option<&Type>,
) -> Type {
    if !check_argument_count(checker, walker, arena, pos, arguments, name, 1) {
        return Type::TVoid;
    }
    // An expected vector type gives a literal argument its FixedArray type
    let argument_want = match want {
        Some(Type::TVector(lane, count)) => Some(intern_composite(
            checker,
            Type::TFixedArray(Arc::new((
                lane.as_ref().clone(),
                Type::TConst(i64::from(*count)),
            ))),
        )),
        _ => None,
    };
    let found = walker.check_expression(checker, arena, arguments[0].value, argument_want.as_ref());
    let argument_pos = get_expression_pos(arena, arguments[0].value);
    if let Type::TFixedArray(pair) = &found
        && let Type::TConst(len_value) = &pair.1
    {
        if let Ok(count) = i32::try_from(*len_value)
            && let Some(vector) = find_vector_for(&pair.0, count)
        {
            return intern_composite(checker, vector);
        }
        let fixed_text = type_string(checker, &found);
        report_error(
            checker,
            argument_pos,
            "E1255",
            &format!(
                "{fixed_text} has no vector type: a vector holds 16 or 32 bytes of i8 to u64, f32 or f64 lanes"
            ),
        );
        return Type::TVoid;
    }
    if found != Type::TVoid {
        let found_text = type_string(checker, &found);
        report_error(
            checker,
            argument_pos,
            "E1255",
            &format!("{name} takes a FixedArray of known length, found {found_text}"),
        );
    }

    Type::TVoid
}

fn check_simd_to_fixed(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    pos: Pos,
    arguments: &[Arg],
    name: &str,
) -> Type {
    if !check_argument_count(checker, walker, arena, pos, arguments, name, 1) {
        return Type::TVoid;
    }
    if let Some(Type::TVector(lane, count)) =
        check_vector_argument(checker, walker, arena, &arguments[0], name)
    {
        return intern_composite(
            checker,
            Type::TFixedArray(Arc::new((
                lane.as_ref().clone(),
                Type::TConst(i64::from(count)),
            ))),
        );
    }

    Type::TVoid
}

fn check_simd_with_lane(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    pos: Pos,
    arguments: &[Arg],
    name: &str,
) -> Type {
    if !check_argument_count(checker, walker, arena, pos, arguments, name, 3) {
        return Type::TVoid;
    }
    let found = check_vector_argument(checker, walker, arena, &arguments[0], name);
    // The lane index is proven like `v[i]`
    let index = arguments[1].value;
    let index_type = walker.check_expression(checker, arena, index, Some(&Type::TInt));
    walker.expect_type(
        checker,
        get_expression_pos(arena, index),
        Some(&Type::TInt),
        &index_type,
    );
    if let Some(vector) = found {
        if index_type == Type::TInt {
            walker.check_fixed_index(checker, arena, &vector, index);
        }
        if let Type::TVector(lane, _) = &vector {
            check_argument_against(checker, walker, arena, arguments[2].value, lane);
        }
        return vector;
    }
    walker.check_expression(checker, arena, arguments[2].value, None);

    Type::TVoid
}

fn report_vector_rejected(checker: &mut Checker, pos: Pos, name: &str, vector: &Type) {
    let text = type_string(checker, vector);
    if is_float_vector(vector) {
        report_error(
            checker,
            pos,
            "E1261",
            &format!(
                "{name} does not take {text}, whose lanes are floats; it takes integer vectors"
            ),
        );
    } else {
        report_error(
            checker,
            pos,
            "E1261",
            &format!(
                "{name} does not take {text}, which is unsigned; it takes signed and float vectors"
            ),
        );
    }
}

fn check_vector_pair(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    pos: Pos,
    arguments: &[Arg],
    name: &str,
) -> Option<Type> {
    if !check_argument_count(checker, walker, arena, pos, arguments, name, 2) {
        return None;
    }
    let found = check_vector_argument(checker, walker, arena, &arguments[0], name);
    if let Some(vector) = &found {
        check_argument_against(checker, walker, arena, arguments[1].value, vector);

        return found;
    }
    walker.check_expression(checker, arena, arguments[1].value, None);

    None
}

fn check_simd_compare(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    pos: Pos,
    arguments: &[Arg],
    name: &str,
) -> Type {
    if let Some(vector) = check_vector_pair(checker, walker, arena, pos, arguments, name) {
        return intern_composite(checker, find_mask_type(vector));
    }

    Type::TVoid
}

fn check_simd_min_max(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    pos: Pos,
    arguments: &[Arg],
    name: &str,
) -> Type {
    if let Some(vector) = check_vector_pair(checker, walker, arena, pos, arguments, name) {
        // The emitted blend needs the mask type registered in checker composites
        intern_composite(checker, find_mask_type(vector.clone()));
        return vector;
    }

    Type::TVoid
}

fn check_simd_select(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    pos: Pos,
    arguments: &[Arg],
    name: &str,
) -> Type {
    if !check_argument_count(checker, walker, arena, pos, arguments, name, 3) {
        return Type::TVoid;
    }
    let mask = check_vector_argument(checker, walker, arena, &arguments[0], name);
    let found = check_vector_argument(checker, walker, arena, &arguments[1], name);
    if let Some(vector) = found {
        check_argument_against(checker, walker, arena, arguments[2].value, &vector);
        // The mask is the signed integer vector of the same shape
        let wanted = intern_composite(checker, find_mask_type(vector.clone()));
        if let Some(mask_type) = mask
            && mask_type != wanted
        {
            let wanted_text = type_string(checker, &wanted);
            let vector_text = type_string(checker, &vector);
            let mask_text = type_string(checker, &mask_type);
            report_error(
                checker,
                get_expression_pos(arena, arguments[0].value),
                "E1261",
                &format!(
                    "{name} takes the mask {wanted_text} for {vector_text}, found {mask_text}"
                ),
            );
        }
        return vector;
    }
    walker.check_expression(checker, arena, arguments[2].value, None);

    Type::TVoid
}

fn check_simd_test(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    pos: Pos,
    arguments: &[Arg],
    name: &str,
) -> Type {
    // `any` and `all` read integer lanes
    if !check_argument_count(checker, walker, arena, pos, arguments, name, 1) {
        return Type::TVoid;
    }
    if let Some(vector) = check_vector_argument(checker, walker, arena, &arguments[0], name)
        && is_float_vector(&vector)
    {
        report_vector_rejected(
            checker,
            get_expression_pos(arena, arguments[0].value),
            name,
            &vector,
        );
    }

    Type::TBool
}

fn find_load_type(checker: &Checker, want: Option<&Type>) -> Option<Type> {
    // A type argument gives V directly; an annotation gives Option<V>
    if let Some(vector @ Type::TVector(..)) = want {
        return Some(vector.clone());
    }
    if let Some(Type::TEnum(enum_index)) = want {
        let wanted = &checker.enums[*enum_index];
        if wanted.name == "Option"
            && wanted.arguments.len() == 1
            && let Some(vector @ Type::TVector(..)) = wanted.arguments.first()
        {
            return Some(vector.clone());
        }
    }

    None
}

fn check_simd_load(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    pos: Pos,
    arguments: &[Arg],
    name: &str,
    want: Option<&Type>,
) -> Type {
    if !check_argument_count(checker, walker, arena, pos, arguments, name, 2) {
        return Type::TVoid;
    }
    if let Some(vector) = find_load_type(checker, want)
        && let Type::TVector(lane, _) = &vector
    {
        let array_type = intern_composite(checker, Type::TArray(Arc::clone(lane)));
        let source_type =
            walker.check_expression(checker, arena, arguments[0].value, Some(&array_type));
        let source_pos = get_expression_pos(arena, arguments[0].value);
        if matches!(source_type, Type::TFixedArray(_)) {
            let message = format!(
                "expected {}, found {}; `Simd.fromFixed` makes a vector from a FixedArray",
                type_string(checker, &array_type),
                type_string(checker, &source_type),
            );
            report_error(checker, source_pos, "E0119", &message);
        } else {
            walker.expect_type(checker, source_pos, Some(&array_type), &source_type);
        }
        check_argument_against(checker, walker, arena, arguments[1].value, &Type::TInt);
        let interned = intern_composite(checker, vector);

        return make_prelude_enum(checker, "Option", vec![interned]);
    }
    walker.check_arguments_loosely(checker, arena, arguments);
    report_error(
        checker,
        pos,
        "E1254",
        &format!(
            "{name} takes its vector type from where the result goes or from a type argument, as in `const lanes: Option<F32x8> = Simd.load(items, 0)` or `Simd.load<F32x8>(items, 0)`"
        ),
    );

    Type::TVoid
}

fn check_simd_store(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    pos: Pos,
    arguments: &[Arg],
    name: &str,
) -> Type {
    if !check_argument_count(checker, walker, arena, pos, arguments, name, 3) {
        return Type::TBool;
    }
    if !arguments[0].is_mutable {
        report_error(
            checker,
            pos,
            "E0312",
            &format!("{name} changes its argument; write `mutable` before it"),
        );
    }
    let array_type = walker.check_expression(checker, arena, arguments[0].value, None);
    if arguments[0].is_mutable {
        // Checked after check_expression so local resolution has run
        walker.check_mutable_argument(checker, arena, arguments[0].value);
    }
    check_argument_against(checker, walker, arena, arguments[1].value, &Type::TInt);
    let found = check_vector_argument(checker, walker, arena, &arguments[2], name);
    walker.check_exclusive(checker, arena, arguments, &[0]);
    if let Some(vector) = found
        && let Type::TVector(lane, _) = &vector
        && array_type != Type::TVoid
        && !matches!(&array_type, Type::TArray(actual_lane) if actual_lane.as_ref() == lane.as_ref())
    {
        let vector_text = type_string(checker, &vector);
        let lane_text = type_string(checker, lane);
        let array_text = type_string(checker, &array_type);
        report_error(
            checker,
            get_expression_pos(arena, arguments[0].value),
            "E1261",
            &format!("{name} writes {vector_text} into an Array<{lane_text}>, found {array_text}"),
        );
    }

    Type::TBool
}

fn check_simd_shuffle(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    pos: Pos,
    arguments: &[Arg],
    name: &str,
) -> Type {
    if !check_argument_count(checker, walker, arena, pos, arguments, name, 2) {
        return Type::TVoid;
    }
    let found = check_vector_argument(checker, walker, arena, &arguments[0], name);
    let lanes = arguments[1].value;
    if let Expr::ArrayLit {
        pos: lanes_pos,
        elements,
        is_tuple: false,
        ..
    } = &arena[lanes]
    {
        // Check each lane as int first so named constants resolve
        for &element in elements {
            check_argument_against(checker, walker, arena, element, &Type::TInt);
        }
        if let Some(vector) = found {
            if let Type::TVector(_, count) = &vector {
                check_shuffle_lanes(checker, arena, *lanes_pos, name, &vector, *count, elements);
            }
            return vector;
        }
        return Type::TVoid;
    }
    walker.check_expression(checker, arena, lanes, None);
    report_error(
        checker,
        get_expression_pos(arena, lanes),
        "E1260",
        &format!(
            "the lanes of {name} are a list literal of constants, one per lane, as in `Simd.shuffle(v, [3, 2, 1, 0])`"
        ),
    );

    found.unwrap_or(Type::TVoid)
}

fn check_shuffle_lanes(
    checker: &mut Checker,
    arena: &AstArena,
    pos: Pos,
    name: &str,
    vector: &Type,
    count: i32,
    elements: &[ExprId],
) {
    let vector_text = type_string(checker, vector);
    if i32::try_from(elements.len()).ok() != Some(count) {
        report_error(
            checker,
            pos,
            "E1260",
            &format!(
                "{name} takes {count} lanes for {vector_text}, found {}",
                elements.len()
            ),
        );
        return;
    }
    for &element in elements {
        let element_pos = get_expression_pos(arena, element);
        if let Some(lane) = find_typed_constant(checker, arena, element, &Type::TInt) {
            if lane < 0 || lane >= i64::from(count) {
                report_error(
                    checker,
                    element_pos,
                    "E1260",
                    &format!(
                        "lane {lane} is out of range for {vector_text}, whose lanes are 0 to {}",
                        count - 1
                    ),
                );
            }
        } else {
            report_error(
                checker,
                element_pos,
                "E1260",
                &format!(
                    "a lane of {name} must be a constant, as in `Simd.shuffle(v, [3, 2, 1, 0])`"
                ),
            );
        }
    }
}

fn check_simd_sum(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    pos: Pos,
    arguments: &[Arg],
    name: &str,
) -> Type {
    if !check_argument_count(checker, walker, arena, pos, arguments, name, 1) {
        return Type::TVoid;
    }
    if let Some(vector) = check_vector_argument(checker, walker, arena, &arguments[0], name) {
        // Integer lanes are added on the unsigned twin, which wraps
        intern_composite(checker, find_unsigned_twin(vector.clone()));
        if let Type::TVector(lane, _) = vector {
            return lane.as_ref().clone();
        }
    }

    Type::TVoid
}

fn check_simd_abs(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    pos: Pos,
    arguments: &[Arg],
    name: &str,
) -> Type {
    if !check_argument_count(checker, walker, arena, pos, arguments, name, 1) {
        return Type::TVoid;
    }
    if let Some(vector) = check_vector_argument(checker, walker, arena, &arguments[0], name) {
        if is_unsigned_vector(&vector) {
            report_vector_rejected(
                checker,
                get_expression_pos(arena, arguments[0].value),
                name,
                &vector,
            );
        }
        // Float abs clears the sign bit through the mask type's unsigned twin
        intern_composite(checker, find_mask_type(vector.clone()));
        return vector;
    }

    Type::TVoid
}

fn check_simd_shift(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    pos: Pos,
    arguments: &[Arg],
    name: &str,
) -> Type {
    if !check_argument_count(checker, walker, arena, pos, arguments, name, 2) {
        return Type::TVoid;
    }
    let found = check_vector_argument(checker, walker, arena, &arguments[0], name);
    let count = arguments[1].value;
    let count_type = walker.check_expression(checker, arena, count, Some(&Type::TInt));
    walker.expect_type(
        checker,
        get_expression_pos(arena, count),
        Some(&Type::TInt),
        &count_type,
    );
    if let Some(vector) = found {
        if is_float_vector(&vector) {
            report_vector_rejected(
                checker,
                get_expression_pos(arena, arguments[0].value),
                name,
                &vector,
            );
        } else if count_type == Type::TInt {
            check_lane_shift_count(checker, arena, count, &vector);
        }
        // Left shift runs on the unsigned twin, since signed C shifts can overflow
        intern_composite(checker, find_unsigned_twin(vector.clone()));
        return vector;
    }

    Type::TVoid
}

fn check_lane_shift_count(checker: &mut Checker, arena: &AstArena, count: ExprId, vector: &Type) {
    // Use the signed lane type so negative int counts fail proof checks even on unsigned vectors
    if let Type::TVector(signed_lane, _) = find_mask_type(vector.clone()) {
        if let Some(value) = find_typed_constant(checker, arena, count, &Type::TInt) {
            let width = find_lane_size(&signed_lane) * 8;
            if value < 0 || value >= i64::from(width) {
                report_error(
                    checker,
                    get_expression_pos(arena, count),
                    "E0980",
                    &format!(
                        "the shift count must be a constant from 0 to {} or a name checked against both ends first; this constant is out of range",
                        width - 1
                    ),
                );
            }
            return;
        }
        check_shift_count(checker, arena, count, &signed_lane);
    }
}

/// Checks a call into `std/simd`
///
/// # Panics
///
/// Panics if `kind` is not a `std/simd` builtin check
#[expect(
    clippy::too_many_arguments,
    reason = "checks builtin call with arena-allocated argument expressions"
)]
pub(crate) fn check_simd_call(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    pos: Pos,
    arguments: &[Arg],
    name: &str,
    kind: &str,
    want: Option<&Type>,
) -> Type {
    match kind {
        "checkSimdSplat" => check_simd_splat(checker, walker, arena, pos, arguments, name, want),
        "checkSimdFromFixed" => {
            check_simd_from_fixed(checker, walker, arena, pos, arguments, name, want)
        }
        "checkSimdToFixed" => check_simd_to_fixed(checker, walker, arena, pos, arguments, name),
        "checkSimdWithLane" => check_simd_with_lane(checker, walker, arena, pos, arguments, name),
        "checkSimdCompare" => check_simd_compare(checker, walker, arena, pos, arguments, name),
        "checkSimdMinMax" => check_simd_min_max(checker, walker, arena, pos, arguments, name),
        "checkSimdSelect" => check_simd_select(checker, walker, arena, pos, arguments, name),
        "checkSimdTest" => check_simd_test(checker, walker, arena, pos, arguments, name),
        "checkSimdLoad" => check_simd_load(checker, walker, arena, pos, arguments, name, want),
        "checkSimdStore" => check_simd_store(checker, walker, arena, pos, arguments, name),
        "checkSimdShuffle" => check_simd_shuffle(checker, walker, arena, pos, arguments, name),
        "checkSimdSum" => check_simd_sum(checker, walker, arena, pos, arguments, name),
        "checkSimdAbs" => check_simd_abs(checker, walker, arena, pos, arguments, name),
        "checkSimdShift" => check_simd_shift(checker, walker, arena, pos, arguments, name),
        _ => panic!("checkStdCall: no port of the check {kind} ({name})"),
    }
}
