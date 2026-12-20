//! The standard library's registry (upstream `std/stdlib.nra`)

use std::sync::{Arc, OnceLock};

use super::builtins::{Registry, StdFunc, StdFuncRow, StdType, register, register_type};
use super::{
    stdarray, stdasync, stdasyncio, stdbox, stdbytes, stdchar, stdenv, stdf32, stdfloat, stdfs,
    stdint, stdinternal, stdio, stdmap, stdpath, stdprelude, stdprocess, stdptr, stdrange,
    stdresult, stdsignal, stdsimd, stdsized, stdsources, stdstring, stdtest, stdthread,
};

fn register_all(registry: &mut Registry, table: &[StdFuncRow]) {
    for &row in table {
        register(registry, row.into());
    }
}

fn register_dynamic(registry: &mut Registry, table: Vec<StdFunc>) {
    for builtin in table {
        register(registry, builtin);
    }
}

fn register_types(registry: &mut Registry, types: Vec<StdType>) {
    for builtin_type in types {
        register_type(registry, builtin_type);
    }
}

/// Shared process-wide std registry
#[must_use]
pub fn shared_std_registry() -> Arc<Registry> {
    static REGISTRY: OnceLock<Arc<Registry>> = OnceLock::new();
    Arc::clone(REGISTRY.get_or_init(|| Arc::new(std_registry())))
}

/// Builds a fresh std registry in upstream registration order
#[must_use]
pub fn std_registry() -> Registry {
    let mut registry = Registry::new();
    register_all(&mut registry, stdprelude::PRELUDE_FUNCS);
    register_all(&mut registry, stdint::INT_FUNCS);
    register_dynamic(&mut registry, stdsized::int_conversion_funcs());
    register_all(&mut registry, stdfloat::FLOAT_FUNCS);
    register_all(&mut registry, stdstring::STRING_FUNCS);
    register_all(&mut registry, stdarray::ARRAY_FUNCS);
    register_all(&mut registry, stdbox::BOX_FUNCS);
    register_all(&mut registry, stdptr::POINTER_FUNCS);
    register_all(&mut registry, stdsources::CELL_FUNCS);
    register_all(&mut registry, stdchar::CHAR_FUNCS);
    register_all(&mut registry, stdsources::COROUTINE_FUNCS);
    register_all(&mut registry, stdinternal::INTERNAL_COROUTINE_FUNCS);
    register_all(&mut registry, stdinternal::INTERNAL_CELL_FUNCS);
    register_all(&mut registry, stdenv::ENV_FUNCS);
    register_all(&mut registry, stdfs::FS_FUNCS);
    register_all(&mut registry, stdinternal::INTERNAL_CLOCK_FUNCS);
    register_all(&mut registry, stdinternal::INTERNAL_TERMINAL_FUNCS);
    register_all(&mut registry, stdinternal::INTERNAL_ENTROPY_FUNCS);
    register_all(&mut registry, stdinternal::INTERNAL_FLOAT_FUNCS);
    register_dynamic(&mut registry, stdinternal::internal_math_funcs());
    register_all(&mut registry, stdinternal::INTERNAL_PROBE_FUNCS);
    register_all(&mut registry, stdio::IO_FUNCS);
    register_all(&mut registry, stdsources::HASH_FUNCS);
    register_all(&mut registry, stdsources::JSON_FUNCS);
    register_all(&mut registry, stdsources::LOG_FUNCS);
    register_all(&mut registry, stdsources::MATH_FUNCS);
    register_all(&mut registry, stdmap::MAP_FUNCS);
    register_all(&mut registry, stdsources::OPTION_FUNCS);
    register_all(&mut registry, stdpath::PATH_FUNCS);
    register_all(&mut registry, stdprocess::INTERNAL_PROCESS_FUNCS);
    register_all(&mut registry, stdprocess::PROCESS_FUNCS);
    register_all(&mut registry, stdrange::RANGE_FUNCS);
    register_all(&mut registry, stdsources::RANDOM_FUNCS);
    register_all(&mut registry, stdresult::RESULT_FUNCS);
    register_all(&mut registry, stdsources::SHAPE_FUNCS);
    register_all(&mut registry, stdtest::TEST_FUNCS);
    register_all(&mut registry, stdsources::PROPERTY_FUNCS);
    register_all(&mut registry, stdsources::TIME_FUNCS);
    register_all(&mut registry, stdsources::BUILD_FUNCS);
    register_dynamic(&mut registry, stdsized::sized_funcs());
    register_all(&mut registry, stdf32::F32_FUNCS);
    register_all(&mut registry, stdbytes::BYTES_FUNCS);
    register_all(&mut registry, stdsources::FIXED_ARRAY_FUNCS);
    register_all(&mut registry, stdsources::TEMPLATE_FUNCS);
    register_all(&mut registry, stdsources::CSTRING_FUNCS);
    register_all(&mut registry, stdasync::ASYNC_FUNCS);
    register_all(&mut registry, stdasync::INTERNAL_ASYNC_FUNCS);
    register_all(&mut registry, stdasyncio::ASYNC_IO_FUNCS);
    register_all(&mut registry, stdasyncio::INTERNAL_ASYNC_IO_FUNCS);
    register_all(&mut registry, stdthread::THREAD_FUNCS);
    register_all(&mut registry, stdthread::INTERNAL_THREAD_FUNCS);
    register_all(&mut registry, stdsimd::SIMD_FUNCS);
    register_all(&mut registry, stdsources::ITERATOR_FUNCS);
    register_all(&mut registry, stdsources::ARGS_FUNCS);
    register_all(&mut registry, stdsources::ARENA_FUNCS);
    register_all(&mut registry, stdsources::SET_FUNCS);
    register_all(&mut registry, stdsources::DIGEST_FUNCS);
    register_all(&mut registry, stdsources::SEMVER_FUNCS);
    register_all(&mut registry, stdsources::TOML_FUNCS);
    register_all(&mut registry, stdsources::TERMINAL_FUNCS);
    register_all(&mut registry, stdsignal::SIGNAL_FUNCS);
    register_all(&mut registry, stdsignal::INTERNAL_SIGNAL_FUNCS);
    register_all(&mut registry, stdsources::REGEX_FUNCS);
    register_all(&mut registry, stdsources::UNICODE_FUNCS);
    register_all(&mut registry, stdsources::URL_FUNCS);
    register_types(&mut registry, stdstring::list_string_types());
    register_types(&mut registry, stdptr::list_pointer_types());
    register_types(&mut registry, stdsimd::list_simd_types());
    registry
}

/// Reports display metadata mismatches in non-internal builtins
#[must_use]
pub fn list_display_problems(registry: &Registry) -> Vec<String> {
    let mut problems = Vec::new();
    for builtin in &registry.functions {
        if builtin.module.starts_with("std/internal/") {
            continue;
        }
        let has_check = !builtin.check.is_empty() && builtin.check != "fixed";
        if has_check && builtin.signature.is_empty() {
            problems.push(format!(
                "display {}: a check function and no signature",
                builtin.name
            ));
        }
        if builtin.signature.is_empty() && builtin.parameter_names.len() != builtin.parameters.len()
        {
            problems.push(format!(
                "display {}: {} parameter names for {} parameters",
                builtin.name,
                builtin.parameter_names.len(),
                builtin.parameters.len()
            ));
        }
    }
    problems
}

#[cfg(test)]
mod tests {
    use std::process::Command;

    use super::{list_display_problems, std_registry};
    use crate::std::builtins::dump;

    #[test]
    fn builtins_dump_matches_narrac() {
        let registry = std_registry();
        assert_eq!(list_display_problems(&registry), Vec::<String>::new());
        let got = dump(&registry);
        assert!(!got.is_empty(), "std registry dump must not be empty");
        let Ok(output) = Command::new("narrac").arg("builtins").output() else {
            println!("stdlib: skipped narrac comparison (narrac not on PATH)");
            return;
        };
        assert!(
            output.status.success(),
            "narrac builtins failed: {:?}",
            output.status
        );
        let want = String::from_utf8(output.stdout).expect("narrac builtins stdout must be utf-8");
        assert_eq!(got, want, "std registry dump differs from narrac builtins");
    }
}
