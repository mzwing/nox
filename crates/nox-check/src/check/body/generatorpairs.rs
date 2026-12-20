//! Pairing nested generators across structurally matching types (`check/generatorpairs.nra`)

use crate::check::check::Checker;
use crate::types::Type;

/// Collects structurally paired nested generator types from `want` and `got`, returning false on mismatch
pub fn collect_generator_pairs(
    checker: &Checker,
    want: &Type,
    got: &Type,
    wants: &mut Vec<Type>,
    gots: &mut Vec<Type>,
) -> bool {
    if want == got {
        return true;
    }
    match (want, got) {
        (Type::TGenerator(want_gen), Type::TGenerator(got_gen)) => {
            if want_gen.input != got_gen.input
                || !collect_generator_pairs(
                    checker,
                    &want_gen.element,
                    &got_gen.element,
                    wants,
                    gots,
                )
            {
                return false;
            }
            wants.push(want.clone());
            gots.push(got.clone());
            true
        }
        (Type::TAsyncGenerator(want_stream), Type::TAsyncGenerator(got_stream)) => {
            if !collect_generator_pairs(
                checker,
                &want_stream.element,
                &got_stream.element,
                wants,
                gots,
            ) {
                return false;
            }
            wants.push(want.clone());
            gots.push(got.clone());
            true
        }
        (Type::TArray(want_item), Type::TArray(got_item))
        | (Type::TBox(want_item), Type::TBox(got_item))
        | (Type::TAsync(want_item), Type::TAsync(got_item)) => {
            collect_generator_pairs(checker, want_item, got_item, wants, gots)
        }
        (Type::TEnum(want_enum), Type::TEnum(got_enum)) => {
            let want_info = &checker.enums[*want_enum];
            let got_info = &checker.enums[*got_enum];
            if want_info.generic != got_info.generic || want_info.generic < 0 {
                return false;
            }
            collect_pairs_of_lists(
                checker,
                &want_info.arguments,
                &got_info.arguments,
                wants,
                gots,
            )
        }
        (Type::TStruct(want_struct), Type::TStruct(got_struct)) => {
            let want_info = &checker.structs[*want_struct];
            let got_info = &checker.structs[*got_struct];
            if want_info.generic != got_info.generic
                || want_info.tuple != got_info.tuple
                || (want_info.generic < 0 && !want_info.tuple)
            {
                return false;
            }
            collect_pairs_of_lists(
                checker,
                &want_info.arguments,
                &got_info.arguments,
                wants,
                gots,
            )
        }
        _ => false,
    }
}

fn collect_pairs_of_lists(
    checker: &Checker,
    want_types: &[Type],
    got_types: &[Type],
    wants: &mut Vec<Type>,
    gots: &mut Vec<Type>,
) -> bool {
    if want_types.len() != got_types.len() {
        return false;
    }
    want_types
        .iter()
        .zip(got_types)
        .all(|(want, got)| collect_generator_pairs(checker, want, got, wants, gots))
}
