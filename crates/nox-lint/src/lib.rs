#![forbid(unsafe_code)]
//! Native Narra linter implementing `@mzwing/oxc-config` presets, ignore directives, and
//! AST/type-aware rules

mod catalog;
pub mod config;
mod directives;
mod engine;
mod rules;

pub use catalog::{
    AST_RULES_MASK, DIRECTIVE_RULES_MASK, FixFilter, FixKind, LintCategory, LintPreset,
    RULE_CATALOG, RuleId, RuleMeta, SEMANTIC_RULES_MASK, Severity, TYPE_AWARE_RULES_MASK,
    UNUSED_DISABLE_RULE, find_rule_meta,
};
pub use config::{
    LintConfig, LintOverride, LoadedLintConfig, discover_lint_config, glob_matches,
    load_lint_config_file, parse_lint_config, parse_narra_toml_lint, parse_nox_toml_lint,
};
pub use engine::{LintDiagnostic, apply_convergent_fixes, apply_fixes, lint_file, lint_module};
pub use rules::{AstLintContext, LintEdit, LintFix, RawLint, SemanticContext};
