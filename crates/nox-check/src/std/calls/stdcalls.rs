//! Dispatch of custom std call checks (`std/stdcalls.nra`)

use nox_syntax::arena::AstArena;
use nox_syntax::ast::{Arg, Pos};

use crate::check::check::{Checker, Walker};
use crate::std::calls::stdarray::check_array_call;
use crate::std::calls::stdasync::check_tasks_call;
use crate::std::calls::stdbox::check_box_call;
use crate::std::calls::stdf32::check_f32_call;
use crate::std::calls::stdinternal::check_internal_call;
use crate::std::calls::stdmap::check_map_call;
use crate::std::calls::stdptr::check_pointer_call;
use crate::std::calls::stdrange::check_range_call;
use crate::std::calls::stdresult::check_result_call;
use crate::std::calls::stdsimd::check_simd_call;
use crate::std::calls::stdsized::check_sized_call;
use crate::std::calls::stdtest::check_test_call;
use crate::std::calls::stdthread::check_threads_call;
use crate::types::Type;

/// Dispatches custom type and argument checks for standard-library builtins
///
/// # Panics
///
/// Panics if `kind` names an unported builtin check
#[expect(
    clippy::too_many_arguments,
    reason = "dispatches custom builtin call checks across std submodules"
)]
pub(crate) fn check_std_call(
    checker: &mut Checker,
    walker: &(impl Walker + ?Sized),
    arena: &AstArena,
    pos: Pos,
    arguments: &[Arg],
    name: &str,
    kind: &str,
    want: Option<&Type>,
) -> Type {
    if kind.starts_with("checkArray") {
        check_array_call(checker, walker, arena, pos, arguments, name, kind, want)
    } else if kind.starts_with("checkBox") {
        check_box_call(checker, walker, arena, pos, arguments, name, kind, want)
    } else if kind.starts_with("checkPtr") {
        check_pointer_call(checker, walker, arena, pos, arguments, name, kind, want)
    } else if kind.starts_with("checkSimd") {
        check_simd_call(checker, walker, arena, pos, arguments, name, kind, want)
    } else if kind.starts_with("checkCell") || kind.starts_with("checkCo") {
        check_internal_call(checker, walker, arena, pos, arguments, name, kind)
    } else if kind.starts_with("checkMap") {
        check_map_call(checker, walker, arena, pos, arguments, name, kind)
    } else if kind.starts_with("checkRange") {
        check_range_call(checker, walker, arena, pos, arguments, name, kind)
    } else if kind.starts_with("checkResult") {
        check_result_call(checker, walker, arena, pos, arguments, name, kind, want)
    } else if kind.starts_with("checkTest") {
        check_test_call(checker, walker, arena, pos, arguments, name, kind)
    } else if kind.starts_with("checkF32") {
        check_f32_call(checker, walker, arena, pos, arguments, name, kind)
    } else if kind == "checkTasks" {
        check_tasks_call(checker, walker, arena, pos, arguments, name)
    } else if kind == "checkThreads" {
        check_threads_call(checker, walker, arena, pos, arguments, name)
    } else if kind.starts_with("checkSized") {
        check_sized_call(checker, walker, arena, pos, arguments, name, kind)
    } else {
        panic!("checkStdCall: no port of the check {kind} ({name})")
    }
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;

    use nox_project::modules::Package;
    use nox_syntax::arena::{ExprId, PatId};
    use nox_syntax::ast::{Block, Expr, FieldInit, NodeId};

    use super::*;
    use crate::check::check::intern_composite;
    use crate::check::declare::declare_package;
    use crate::std::stdlib::shared_std_registry;

    struct StubWalker {
        expr_type: Type,
    }

    impl StubWalker {
        const fn with_type(expr_type: Type) -> Self {
            Self { expr_type }
        }
    }

    impl Walker for StubWalker {
        fn check_expression(
            &self,
            _: &mut Checker,
            _: &AstArena,
            _: ExprId,
            _: Option<&Type>,
        ) -> Type {
            self.expr_type.clone()
        }

        fn check_block(&self, _: &mut Checker, _: &AstArena, _: &Block) {}

        fn resolve_pattern(&self, _: &mut Checker, _: &AstArena, _: PatId, _: &Type) {}

        fn check_patterns(
            &self,
            _: &mut Checker,
            _: &AstArena,
            _: ExprId,
            _: Option<&Type>,
        ) -> Type {
            Type::TVoid
        }

        fn check_map_literal(
            &self,
            _: &mut Checker,
            _: &AstArena,
            _: ExprId,
            _: Option<&Type>,
        ) -> Type {
            Type::TVoid
        }

        fn check_tuple(
            &self,
            _: &mut Checker,
            _: &AstArena,
            _: Pos,
            _: &[ExprId],
            _: Option<&Type>,
        ) -> Type {
            Type::TVoid
        }

        fn check_spread(
            &self,
            _: &mut Checker,
            _: &AstArena,
            _: Pos,
            _: &str,
            _: &[FieldInit],
            _: ExprId,
            _: Option<&Type>,
        ) -> Type {
            Type::TVoid
        }

        fn check_map_index(
            &self,
            _: &mut Checker,
            _: &AstArena,
            _: NodeId,
            _: ExprId,
            _: &Type,
            _: &Type,
        ) -> Type {
            Type::TVoid
        }

        fn check_call(
            &self,
            _: &mut Checker,
            _: &AstArena,
            _: NodeId,
            _: Pos,
            _: ExprId,
            _: &[Arg],
            _: Option<&Type>,
        ) -> Type {
            Type::TVoid
        }

        fn check_constructor_name(
            &self,
            _: &mut Checker,
            _: NodeId,
            _: Pos,
            _: &str,
            _: &str,
            _: Option<&Type>,
        ) -> Option<Type> {
            None
        }

        fn check_block_expression(
            &self,
            _: &mut Checker,
            _: &AstArena,
            _: ExprId,
            _: Option<&Type>,
        ) -> Type {
            Type::TVoid
        }

        fn check_block_body(
            &self,
            _: &mut Checker,
            _: &AstArena,
            _: Pos,
            _: &Block,
            _: Option<&Type>,
        ) -> Type {
            Type::TVoid
        }

        fn check_arrow(&self, _: &mut Checker, _: &AstArena, _: ExprId, _: Option<&Type>) -> Type {
            Type::TVoid
        }

        fn check_std_call(
            &self,
            _: &mut Checker,
            _: &AstArena,
            _: Pos,
            _: &[Arg],
            _: &str,
            _: &str,
            _: Option<&Type>,
        ) -> Type {
            Type::TVoid
        }

        fn expect_type(&self, _: &mut Checker, _: Pos, _: Option<&Type>, _: &Type) {}

        fn check_arrow_argument(
            &self,
            _: &mut Checker,
            _: &AstArena,
            _: ExprId,
            _: &[Type],
            _: Option<&Type>,
        ) -> Type {
            Type::TVoid
        }

        fn check_fixed_index(&self, _: &mut Checker, _: &AstArena, _: &Type, _: ExprId) {}

        fn check_stream_next(
            &self,
            _: &mut Checker,
            _: &AstArena,
            _: Pos,
            _: &[Arg],
            _: &str,
        ) -> Type {
            Type::TVoid
        }

        fn check_exclusive(&self, _: &mut Checker, _: &AstArena, _: &[Arg], _: &[usize]) {}

        fn check_mutable_argument(&self, _: &mut Checker, _: &AstArena, _: ExprId) {}

        fn check_borrowed(&self, _: &mut Checker, _: &AstArena, _: &[Arg]) {}

        fn check_arguments_loosely(&self, _: &mut Checker, _: &AstArena, _: &[Arg]) {}

        fn check_fixed_call(
            &self,
            _: &mut Checker,
            _: &AstArena,
            _: Pos,
            _: &[Arg],
            _: &str,
            _: &[Type],
            result: &Type,
        ) -> Type {
            result.clone()
        }
    }

    fn test_checker() -> Checker {
        let empty_package = Package {
            name: String::new(),
            directory: String::new(),
            modules: Vec::new(),
            binaries: Vec::new(),
            search: Vec::new(),
            next_id: 0,
            single: true,
            dependency_names: Vec::new(),
            c_packages: Vec::new(),
        };
        let checker = declare_package(&empty_package);
        assert!(
            checker.errors.is_empty(),
            "prelude declare failed: {:?}",
            checker.errors
        );
        checker
    }

    fn int_arg(arena: &mut AstArena, pos: Pos, text: &str) -> Arg {
        let value = arena.alloc_expr(Expr::IntLit {
            id: 0,
            pos,
            text: text.into(),
        });
        Arg {
            pos,
            name: None,
            is_mutable: false,
            value,
        }
    }

    fn error_codes(checker: &Checker) -> Vec<&str> {
        checker
            .errors
            .iter()
            .map(|error| error.code.as_str())
            .collect()
    }

    fn reset_errors(checker: &mut Checker) {
        checker.errors.clear();
        checker.error_keys.clear();
    }

    #[test]
    fn every_registry_custom_check_dispatches_without_panicking() {
        let registry = shared_std_registry();
        let mut checker = test_checker();
        let walker = StubWalker::with_type(Type::TVoid);
        let pos = Pos { line: 1, column: 1 };

        let arena = AstArena::new();
        for func in &registry.functions {
            let kind = func.check.as_str();
            if kind.is_empty() || matches!(kind, "fixed" | "source" | "checkCopy") {
                continue;
            }
            drop(check_std_call(
                &mut checker,
                &walker,
                &arena,
                pos,
                &[],
                &func.name,
                kind,
                None,
            ));
        }
    }

    #[test]
    fn std_call_checks_validate_arguments_and_want_types() {
        let mut checker = test_checker();
        let mut arena = AstArena::new();
        let pos = Pos { line: 1, column: 1 };
        let one = int_arg(&mut arena, pos, "1");
        let zero = int_arg(&mut arena, pos, "0");

        let int_array = intern_composite(&mut checker, Type::TArray(Arc::new(Type::TInt)));
        let int_walker = StubWalker::with_type(Type::TInt);
        assert_eq!(
            check_std_call(
                &mut checker,
                &int_walker,
                &arena,
                pos,
                std::slice::from_ref(&one),
                "Array.withCapacity",
                "checkArrayWithCapacity",
                Some(&int_array),
            ),
            int_array
        );
        assert_eq!(error_codes(&checker), Vec::<&str>::new());

        assert_eq!(
            check_std_call(
                &mut checker,
                &int_walker,
                &arena,
                pos,
                std::slice::from_ref(&one),
                "Array.withCapacity",
                "checkArrayWithCapacity",
                None,
            ),
            Type::TVoid
        );
        assert_eq!(error_codes(&checker), vec!["E0302"]);

        reset_errors(&mut checker);
        let ptr_int = intern_composite(&mut checker, Type::TPtr(Arc::new(Type::TInt)));
        let ptr_u8 = intern_composite(&mut checker, Type::TPtr(Arc::new(Type::TU8)));
        let ptr_walker = StubWalker::with_type(ptr_int);
        assert_eq!(
            check_std_call(
                &mut checker,
                &int_walker,
                &arena,
                pos,
                std::slice::from_ref(&one),
                "Ptr.read",
                "checkPtrRead",
                None,
            ),
            Type::TVoid
        );
        assert_eq!(error_codes(&checker), vec!["E0998"]);

        reset_errors(&mut checker);
        assert_eq!(
            check_std_call(
                &mut checker,
                &ptr_walker,
                &arena,
                pos,
                std::slice::from_ref(&one),
                "Ptr.read",
                "checkPtrRead",
                None,
            ),
            Type::TInt
        );
        assert_eq!(
            check_std_call(
                &mut checker,
                &ptr_walker,
                &arena,
                pos,
                std::slice::from_ref(&one),
                "Ptr.cast",
                "checkPtrCast",
                Some(&ptr_u8),
            ),
            ptr_u8
        );
        assert_eq!(error_codes(&checker), Vec::<&str>::new());

        assert_eq!(
            check_std_call(
                &mut checker,
                &ptr_walker,
                &arena,
                pos,
                std::slice::from_ref(&one),
                "Ptr.cast",
                "checkPtrCast",
                None,
            ),
            Type::TVoid
        );
        assert_eq!(error_codes(&checker), vec!["E0998"]);

        reset_errors(&mut checker);
        let f32x4 = intern_composite(&mut checker, Type::TVector(Arc::new(Type::TF32), 4));
        let f32_walker = StubWalker::with_type(Type::TF32);
        assert_eq!(
            check_std_call(
                &mut checker,
                &f32_walker,
                &arena,
                pos,
                std::slice::from_ref(&one),
                "Simd.splat",
                "checkSimdSplat",
                Some(&f32x4),
            ),
            f32x4
        );
        assert_eq!(error_codes(&checker), Vec::<&str>::new());
        assert_eq!(
            check_std_call(
                &mut checker,
                &f32_walker,
                &arena,
                pos,
                std::slice::from_ref(&one),
                "Simd.splat",
                "checkSimdSplat",
                None,
            ),
            Type::TVoid
        );
        assert_eq!(error_codes(&checker), vec!["E1254"]);

        reset_errors(&mut checker);
        assert_eq!(
            check_std_call(
                &mut checker,
                &int_walker,
                &arena,
                pos,
                &[zero.clone(), one.clone(), zero],
                "Ranges.stepped",
                "checkRangeStepped",
                None,
            ),
            Type::TRange
        );
        assert_eq!(error_codes(&checker), vec!["E1270"]);

        reset_errors(&mut checker);
        let bool_walker = StubWalker::with_type(Type::TBool);
        assert_eq!(
            check_std_call(
                &mut checker,
                &bool_walker,
                &arena,
                pos,
                std::slice::from_ref(&one),
                "F32.from",
                "checkF32From",
                None,
            ),
            Type::TF32
        );
        assert_eq!(error_codes(&checker), vec!["E0941"]);

        reset_errors(&mut checker);
        assert_eq!(
            check_std_call(
                &mut checker,
                &int_walker,
                &arena,
                pos,
                std::slice::from_ref(&one),
                "I8.from",
                "checkSizedFrom",
                None,
            ),
            Type::TI8
        );
        assert_eq!(error_codes(&checker), vec!["E0940"]);

        reset_errors(&mut checker);
        assert_eq!(
            check_std_call(
                &mut checker,
                &int_walker,
                &arena,
                pos,
                std::slice::from_ref(&one),
                "I8.wrap",
                "checkSizedWrap",
                None,
            ),
            Type::TI8
        );
        assert_eq!(error_codes(&checker), Vec::<&str>::new());

        assert_eq!(
            check_std_call(
                &mut checker,
                &int_walker,
                &arena,
                pos,
                &[one.clone(), one],
                "Test.eq",
                "checkTestCompare",
                None,
            ),
            Type::TVoid
        );
        assert_eq!(error_codes(&checker), vec!["E0907"]);
    }
}
