//! Tests for `nox-lint` config parsing, glob overrides, ignore directives, autofixes, and
//! semantic/type-aware rules

#[cfg(test)]
mod tests {
    use std::fs;
    use std::path::{Path, PathBuf};
    use std::sync::Arc;
    use std::sync::atomic::{AtomicU64, Ordering};

    use nox_check::check::analysis::effects;
    use nox_check::check::body;
    use nox_lint::config::UNUSED_DISABLE_RULE;
    use nox_lint::{
        AST_RULES_MASK, DIRECTIVE_RULES_MASK, FixFilter, FixKind, LintCategory, LintConfig,
        LintDiagnostic, LintEdit, LintFix, LintPreset, RULE_CATALOG, RuleId, SEMANTIC_RULES_MASK,
        Severity, TYPE_AWARE_RULES_MASK,
    };
    use nox_project::modules::{self, Overlay};
    use nox_syntax::ast::Pos;
    use nox_syntax::line_index::LineIndex;

    static TEMP_SEQ: AtomicU64 = AtomicU64::new(0);

    struct TempDir(PathBuf);

    impl Drop for TempDir {
        fn drop(&mut self) {
            drop(fs::remove_dir_all(&self.0));
        }
    }

    fn temp_dir(label: &str) -> TempDir {
        let id = TEMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("nox_lint_{label}_{}_{id}", std::process::id()));
        fs::create_dir_all(&dir).expect("create temp dir");
        TempDir(dir)
    }

    fn lint_source_file(source: &str, rel_path: &str, config: &LintConfig) -> Vec<LintDiagnostic> {
        let parsed =
            modules::parse_source(Arc::from(source), 0, 0, rel_path, true).expect("parse source");
        nox_lint::lint_file(&parsed, rel_path, config)
    }

    fn lint_source_typed(source: &str, rel_path: &str, config: &LintConfig) -> Vec<LintDiagnostic> {
        lint_source_typed_allowing(source, rel_path, config, &[])
    }

    fn lint_source_typed_allowing(
        source: &str,
        rel_path: &str,
        config: &LintConfig,
        allowed_error_codes: &[&str],
    ) -> Vec<LintDiagnostic> {
        let mut overlay = Overlay::new();
        let abs = format!("/virtual/{rel_path}");
        overlay.insert(abs.as_str(), source);
        let package = modules::load_with(&abs, &overlay).expect("load virtual module");
        let mut checker = body::check_package(&package);
        let unexpected: Vec<_> = checker
            .errors
            .iter()
            .filter(|err| !allowed_error_codes.contains(&err.code.as_str()))
            .collect();
        assert_eq!(
            unexpected,
            Vec::<&_>::new(),
            "source had unexpected check errors: {source}"
        );
        let effects = effects::check_effects(&mut checker, &|| {});
        let unexpected_effects: Vec<_> = checker
            .errors
            .iter()
            .filter(|err| !allowed_error_codes.contains(&err.code.as_str()))
            .collect();
        assert_eq!(
            unexpected_effects,
            Vec::<&_>::new(),
            "source effects had unexpected errors: {source}"
        );
        let user_module = package
            .modules
            .last()
            .expect("user module must exist in loaded package");
        nox_lint::lint_module(&checker, &effects, user_module, config)
    }

    fn rule_names(diags: &[LintDiagnostic]) -> Vec<&str> {
        diags.iter().map(|d| d.rule.as_str()).collect()
    }

    #[test]
    fn toml_config_presets_categories_and_overrides_work() {
        let cfg = nox_lint::parse_lint_config(
            r#"
preset = "recommended"
fixKind = "safe_fix_or_suggestion"
typeAware = false
reportUnusedDisableDirectives = "warn"
ignores = ["**/generated/**", "vendor"]

[categories]
style = "warn"

[rules]
"prefer-template" = "error"
"no-self-compare" = "off"

[[overrides]]
files = ["**/cli/**", "**/*.test.nra"]

[overrides.rules]
"no-debug-print" = "off"
"prefer-template" = "off"
"unused-disable-directive" = "off"
"#,
        )
        .expect("parse lint toml");

        assert_eq!(cfg.preset, LintPreset::Recommended);
        assert_eq!(cfg.fix_kind, FixFilter::SafeFixOrSuggestion);
        assert!(!cfg.type_aware);
        assert_eq!(cfg.report_unused_disable_directives, Severity::Warn);
        assert!(cfg.is_ignored("src/generated/out.nra"));
        assert!(cfg.is_ignored("vendor/mod.nra"));
        assert!(!cfg.is_ignored("src/main.nra"));

        assert_eq!(
            cfg.effective_severity("no-unmodified-loop-condition", "src/app.nra"),
            Severity::Error
        );
        assert_eq!(
            cfg.effective_severity("no-self-compare", "src/app.nra"),
            Severity::Off
        );
        assert_eq!(
            cfg.effective_severity("prefer-template", "src/app.nra"),
            Severity::Error
        );
        assert_eq!(
            cfg.effective_severity("prefer-template", "src/cli/main.nra"),
            Severity::Off
        );
        assert_eq!(
            cfg.effective_severity("yoda", "src/app.nra"),
            Severity::Warn
        );
        assert_eq!(
            cfg.effective_severity(UNUSED_DISABLE_RULE, "src/app.nra"),
            Severity::Warn
        );
        assert_eq!(
            cfg.effective_severity(UNUSED_DISABLE_RULE, "src/cli/main.nra"),
            Severity::Off
        );
    }

    #[test]
    fn preset_none_recommended_mzwing_and_hash_behave_as_expected() {
        let none = LintConfig::from_preset(LintPreset::None);
        assert_eq!(
            none.effective_severity("no-self-compare", "src/a.nra"),
            Severity::Off
        );
        assert_eq!(
            none.effective_severity("unused-disable-directive", "src/a.nra"),
            Severity::Off
        );

        let rec = LintConfig::from_preset(LintPreset::Recommended);
        assert_eq!(
            rec.effective_severity("no-self-compare", "src/a.nra"),
            Severity::Error
        );
        assert_eq!(
            rec.effective_severity("prefer-template", "src/a.nra"),
            Severity::Off
        );

        let mzw = LintConfig::default();
        assert_eq!(mzw.preset, LintPreset::Mzwing);
        assert_eq!(
            mzw.effective_severity("no-debug-print", "src/lib.nra"),
            Severity::Warn
        );
        for disabled_path in [
            "scripts/build.nra",
            "src/cli/cmd.nra",
            "cli.nra",
            "src/cli.nra",
            "bin/tool.nra",
            "main.nra",
            "src/main.nra",
            "examples/hello.nra",
        ] {
            assert_eq!(
                mzw.effective_severity("no-debug-print", disabled_path),
                Severity::Off,
                "expected no-debug-print off for {disabled_path}"
            );
        }
        assert_ne!(mzw.config_hash(), rec.config_hash());
        assert_eq!(mzw.config_hash(), LintConfig::default().config_hash());
    }

    #[test]
    fn discovery_precedence_and_narra_toml_fallback_work() {
        let dir = temp_dir("discovery");
        let root = &dir.0;
        let sub = root.join("pkg/src");
        fs::create_dir_all(&sub).expect("create subdirs");
        fs::write(
            root.join("narra.toml"),
            "[workspace]\nmembers = [\"pkg\"]\n\n[lint]\npreset = \"none\"\n",
        )
        .expect("write workspace narra.toml");
        fs::write(
            root.join("pkg/narra.toml"),
            "[package]\nname = \"pkg\"\nversion = \"0.1.0\"\n\n[lint]\npreset = \"recommended\"\n",
        )
        .expect("write pkg narra.toml");

        let from_manifest = nox_lint::discover_lint_config(&sub).expect("discover manifest lint");
        assert_eq!(from_manifest.config.preset, LintPreset::Recommended);
        assert!(
            from_manifest
                .config_file
                .as_ref()
                .is_some_and(|p| p.ends_with("pkg/narra.toml"))
        );

        fs::write(root.join("pkg/.narra-lint.toml"), "preset = \"mzwing\"\n")
            .expect("write hidden lint config");
        let from_hidden = nox_lint::discover_lint_config(&sub).expect("discover .narra-lint.toml");
        assert_eq!(from_hidden.config.preset, LintPreset::Mzwing);

        fs::write(
            root.join("pkg/narra-lint.toml"),
            "preset = \"recommended\"\ntypeAware = false\n",
        )
        .expect("write narra-lint.toml");
        let from_main = nox_lint::discover_lint_config(&sub).expect("discover narra-lint.toml");
        assert_eq!(from_main.config.preset, LintPreset::Recommended);
        assert!(!from_main.config.type_aware);

        // `nox.toml` with only `[fmt]` does not shadow `narra-lint.toml`
        fs::write(root.join("pkg/nox.toml"), "[fmt]\npreset = \"mzwing\"\n")
            .expect("write fmt-only nox.toml");
        let skip_fmt_only = nox_lint::discover_lint_config(&sub).expect("skip fmt-only nox.toml");
        assert!(
            skip_fmt_only
                .config_file
                .as_ref()
                .is_some_and(|p| p.ends_with("pkg/narra-lint.toml"))
        );

        fs::write(
            root.join("pkg/.nox.toml"),
            "ignores = [\"top/**\"]\n\n[lint]\npreset = \"mzwing\"\nignores = [\"sub/**\"]\n\n[lint.rules]\n\"yoda\" = \"off\"\n\n[fmt]\ntabWidth = 2\n",
        )
        .expect("write .nox.toml");
        let from_hidden_nox = nox_lint::discover_lint_config(&sub).expect("discover .nox.toml");
        assert_eq!(from_hidden_nox.config.preset, LintPreset::Mzwing);
        assert!(from_hidden_nox.config.is_ignored("top/a.nra"));
        assert!(from_hidden_nox.config.is_ignored("sub/a.nra"));
        assert_eq!(
            from_hidden_nox
                .config
                .effective_severity("yoda", "src/a.nra"),
            Severity::Off
        );

        fs::write(
            root.join("pkg/nox.toml"),
            concat!(
                "ignores = [\"vendor/**\"]\n\n",
                "[fmt]\npreset = \"mzwing\"\n\n",
                "[fmt.sortImports]\nenable = true\n\n",
                "[lint]\npreset = \"recommended\"\ntypeAware = false\n\n",
                "[lint.categories]\nstyle = \"warn\"\n\n",
                "[lint.rules]\n\"yoda\" = \"error\"\n\n",
                "[[lint.overrides]]\nfiles = [\"scripts/**\"]\n\n",
                "[lint.overrides.rules]\n\"yoda\" = \"off\"\n",
            ),
        )
        .expect("write nox.toml");
        let from_nox = nox_lint::discover_lint_config(&sub).expect("discover nox.toml");
        assert!(
            from_nox
                .config_file
                .as_ref()
                .is_some_and(|p| p.ends_with("pkg/nox.toml"))
        );
        assert_eq!(from_nox.config.preset, LintPreset::Recommended);
        assert!(!from_nox.config.type_aware);
        assert!(from_nox.config.is_ignored("vendor/mod.nra"));
        assert_eq!(
            from_nox.config.effective_severity("yoda", "src/a.nra"),
            Severity::Error
        );
        assert_eq!(
            from_nox.config.effective_severity("yoda", "scripts/a.nra"),
            Severity::Off
        );
        assert_eq!(
            from_nox.config.effective_severity("no-empty", "src/a.nra"),
            Severity::Warn
        );

        let custom_sectioned = root.join("custom_unified.toml");
        fs::write(
            &custom_sectioned,
            "ignores = [\"gen/**\"]\n\n[fmt]\ntabWidth = 4\n\n[lint]\npreset = \"none\"\n\n[lint.rules]\n\"yoda\" = \"warn\"\n",
        )
        .expect("write custom sectioned config");
        let loaded_custom_sec =
            nox_lint::load_lint_config_file(&custom_sectioned).expect("load sectioned -c");
        assert_eq!(loaded_custom_sec.preset, LintPreset::None);
        assert!(loaded_custom_sec.is_ignored("gen/a.nra"));
        assert_eq!(
            loaded_custom_sec.effective_severity("yoda", "src/a.nra"),
            Severity::Warn
        );

        let custom_flat = root.join("custom_flat.toml");
        fs::write(
            &custom_flat,
            "preset = \"recommended\"\n[rules]\n\"yoda\" = \"error\"\n",
        )
        .expect("write custom flat config");
        let loaded_custom_flat =
            nox_lint::load_lint_config_file(&custom_flat).expect("load flat -c");
        assert_eq!(loaded_custom_flat.preset, LintPreset::Recommended);
        assert_eq!(
            loaded_custom_flat.effective_severity("yoda", "src/a.nra"),
            Severity::Error
        );

        let loaded =
            nox_lint::load_lint_config_file(&root.join("narra.toml")).expect("load narra.toml");
        assert_eq!(loaded.preset, LintPreset::None);
        assert!(
            nox_lint::parse_narra_toml_lint("[package]\nname = \"x\"\n")
                .expect("no lint")
                .is_none()
        );
        assert!(
            nox_lint::parse_nox_toml_lint("[fmt]\npreset = \"mzwing\"\n")
                .expect("fmt-only nox.toml")
                .is_none()
        );
        let err = nox_lint::parse_nox_toml_lint("preset = \"none\"\n[lint]\n")
            .expect_err("top-level preset outside [lint] must error");
        assert!(err.contains("unknown top-level key"));
    }

    #[test]
    fn glob_matching_handles_double_star_single_star_and_braces() {
        assert!(nox_lint::glob_matches("**/cli/**", "cli/run.nra"));
        assert!(nox_lint::glob_matches("**/cli/**", "src/cli/sub/run.nra"));
        assert!(nox_lint::glob_matches("**/cli.nra", "cli.nra"));
        assert!(nox_lint::glob_matches("**/cli.nra", "src/cli.nra"));
        assert!(!nox_lint::glob_matches("**/cli.nra", "src/client.nra"));
        assert!(nox_lint::glob_matches("src/*.{nra,toml}", "src/app.nra"));
        assert!(nox_lint::glob_matches("src/?.nra", "src/a.nra"));
        assert!(!nox_lint::glob_matches("src/?.nra", "src/ab.nra"));

        // Bounded brace expansion and consecutive `**` collapsing prevent exponential hangs
        let brace_bomb = format!("{}{{a,b}}.nra", "{a,b}".repeat(24));
        assert!(!nox_lint::glob_matches(
            &brace_bomb,
            "zzzzzzzzzzzzzzzzzzzzzzzzz.nra"
        ));
        let star_bomb = format!("{}target.nra", "**/".repeat(32));
        let deep_miss = format!("{}other.nra", "dir/".repeat(48));
        assert!(!nox_lint::glob_matches(&star_bomb, &deep_miss));
    }

    #[test]
    fn rules_17_to_20_ignore_directives_and_autofixes() {
        let cfg = LintConfig::default();

        // 17: comments/no-unlimited-disable still suppresses the line while flagging unlimited
        let unlimited_src = "\
function f(x: int): bool {
  // nox-ignore-next-line
  return x == x
}
";
        let diags = lint_source_file(unlimited_src, "src/a.nra", &cfg);
        assert_eq!(rule_names(&diags), vec!["comments/no-unlimited-disable"]);
        assert!(diags[0].message.contains("`// nox-ignore-next-line`"));

        // 18: comments/no-duplicate-disable + SafeFix preserves `-- reason`
        let dup_src = "\
function f(x: int): bool {
  // nox-ignore-next-line no-self-compare, no-self-compare -- NaN check
  return x == x
}
";
        let dup_diags = lint_source_file(dup_src, "src/a.nra", &cfg);
        assert_eq!(
            rule_names(&dup_diags),
            vec!["comments/no-duplicate-disable"]
        );
        let (fixed_dup, count) = nox_lint::apply_fixes(dup_src, &dup_diags, FixFilter::SafeFix);
        assert_eq!(count, 1);
        assert!(fixed_dup.contains("// nox-ignore-next-line no-self-compare -- NaN check"));
        assert_eq!(lint_source_file(&fixed_dup, "src/a.nra", &cfg), Vec::new());

        // 19: comments/require-ignore-description (off by default, configurable via rule/category)
        let missing_desc_src = "\
function f(x: int): bool {
  return x == x // nox-ignore no-self-compare
}
";
        assert_eq!(
            lint_source_file(missing_desc_src, "src/a.nra", &cfg),
            Vec::new()
        );
        let mut req_desc_cfg = LintConfig::default();
        req_desc_cfg.rules.insert(
            "comments/require-ignore-description".to_owned(),
            Severity::Error,
        );
        assert_eq!(
            rule_names(&lint_source_file(
                missing_desc_src,
                "src/a.nra",
                &req_desc_cfg
            )),
            vec!["comments/require-ignore-description"]
        );

        // 20: unused-disable-directive (full removal and partial removal) + SafeFix
        let unused_src = "\
function f(x: int, y: int): bool {
  // nox-ignore-next-line no-self-compare, import/no-duplicates
  const ok = x == x
  // nox-ignore-next-line no-self-compare
  return x == y
}
";
        let unused_diags = lint_source_file(unused_src, "src/a.nra", &cfg);
        assert_eq!(
            rule_names(&unused_diags),
            vec!["unused-disable-directive", "unused-disable-directive"]
        );
        assert!(unused_diags.iter().all(|d| d.unnecessary));
        let (fixed_unused, applied) =
            nox_lint::apply_fixes(unused_src, &unused_diags, FixFilter::SafeFix);
        assert_eq!(applied, 2);
        assert!(fixed_unused.contains("// nox-ignore-next-line no-self-compare\n"));
        assert!(!fixed_unused.contains("import/no-duplicates"));
        assert_eq!(
            lint_source_file(&fixed_unused, "src/a.nra", &cfg),
            Vec::new()
        );

        // reportUnusedDisableDirectives = "off" suppresses rule 20
        let quiet_unused = LintConfig {
            report_unused_disable_directives: Severity::Off,
            ..Default::default()
        };
        assert_eq!(
            lint_source_file(unused_src, "src/a.nra", &quiet_unused),
            Vec::new()
        );

        // Legacy `// narra-ignore` & `// narra-ignore-next-line` aliases remain supported
        let alias_src = "\
function aliasCase(x: int, y: int): bool {
  // narra-ignore-next-line no-self-compare, no-self-compare -- ok
  const a = x == x
  return a && (x == y) // narra-ignore no-self-compare
}
";
        let (alias_fixed, alias_applied) =
            nox_lint::apply_convergent_fixes(alias_src, FixFilter::SafeFix, 4, |txt| {
                lint_source_file(txt, "src/a.nra", &cfg)
            });
        assert_eq!(alias_applied, 2);
        assert!(alias_fixed.contains("// narra-ignore-next-line no-self-compare -- ok\n"));
        assert_eq!(
            lint_source_file(&alias_fixed, "src/a.nra", &cfg),
            Vec::new()
        );

        // CRLF `\r\n` endings remain intact across duplicate, partial-unused, and inline directive edits
        let crlf_src = concat!(
            "function crlf(x: int, y: int): bool {\r\n",
            "  // nox-ignore-next-line no-self-compare, no-self-compare -- ok\r\n",
            "  const a = x == x\r\n",
            "  const b = x == y // nox-ignore no-self-compare\r\n",
            "  return a && b\r\n",
            "}\r\n",
        );
        let (crlf_fixed, crlf_applied) =
            nox_lint::apply_convergent_fixes(crlf_src, FixFilter::SafeFix, 4, |txt| {
                lint_source_file(txt, "src/a.nra", &cfg)
            });
        assert!(crlf_applied >= 2);
        assert_eq!(
            crlf_fixed,
            concat!(
                "function crlf(x: int, y: int): bool {\r\n",
                "  // nox-ignore-next-line no-self-compare -- ok\r\n",
                "  const a = x == x\r\n",
                "  const b = x == y\r\n",
                "  return a && b\r\n",
                "}\r\n",
            )
        );
    }

    #[test]
    fn rule_21_no_self_compare_with_type_aware_nan_hint() {
        let cfg = LintConfig::default();
        let src = "\
function next(): int {
  return 1
}
export function checkFloats(a: f64, b: f32, i: int): bool {
  const x = a == a
  const y = b != b
  const z = i < i
  const callDiff = next() == next()
  return x && y && z && callDiff
}
";
        let diags = lint_source_typed(src, "src/a.nra", &cfg);
        let self_cmps: Vec<&LintDiagnostic> = diags
            .iter()
            .filter(|d| d.rule == "no-self-compare")
            .collect();
        assert_eq!(self_cmps.len(), 3);
        assert!(
            self_cmps[0]
                .hint
                .as_deref()
                .is_some_and(|h| h.contains("Float.isNan"))
        );
        assert!(
            self_cmps[1]
                .hint
                .as_deref()
                .is_some_and(|h| h.contains("Float.isNan"))
        );
        assert!(self_cmps[2].hint.is_none());

        let no_types = LintConfig {
            type_aware: false,
            ..Default::default()
        };
        let untyped = lint_source_file(src, "src/a.nra", &no_types);
        assert_eq!(
            untyped
                .iter()
                .filter(|d| d.rule == "no-self-compare")
                .count(),
            3
        );
        assert!(untyped.iter().all(|d| d.hint.is_none()));
    }

    #[test]
    fn rule_22_no_unmodified_loop_condition_positive_and_negative() {
        let cfg = LintConfig::default();
        let bad = "\
export function bad(flag: bool, limit: int): int {
  while (flag && limit > 0) {
    const _ = 1
  }
  return 0
}
export function nestedBreak(flag: bool): int {
  while (flag) {
    for (let i = 0; i < 3; i++) {
      break
    }
  }
  return 0
}
";
        let bad_diags = lint_source_typed(bad, "src/a.nra", &cfg);
        assert_eq!(
            bad_diags
                .iter()
                .filter(|d| d.rule == "no-unmodified-loop-condition")
                .count(),
            2
        );

        let good = "\
struct Counter {
  value: int
}
function advance(mutable c: Counter) {
  c.value += 1
}
function poll(): bool {
  return false
}
export function ok(limit: int): int uses alloc {
  let i = 0
  while (i < limit) {
    i++
  }
  let m = Counter { value: 0 }
  while (m.value < limit) {
    advance(mutable m)
  }
  const flag = true
  while (flag) {
    break
  }
  while (poll()) {
    const _ = 1
  }
  return i + m.value
}
export function okEarlyReturn(flag: bool): int {
  while (flag) {
    return 1
  }
  return 0
}
export function okLabeledBreak(flag: bool): int {
  outer: while (flag) {
    for (let i = 0; i < 3; i++) {
      break outer
    }
  }
  return 0
}
export function okAlwaysReturn(): int {
  while (true) {
    return 2
  }
}
";
        let good_diags = lint_source_typed(good, "src/a.nra", &cfg);
        assert!(
            !good_diags
                .iter()
                .any(|d| d.rule == "no-unmodified-loop-condition"),
            "unexpected unmodified loop diagnostic: {good_diags:?}"
        );
    }

    #[test]
    fn rule_23_import_no_duplicates_and_autofix_skips_derives_shape() {
        let cfg = LintConfig::default();
        let src = "\
import { contains } from \"std/string\"
import {
  length,
  startsWith as sw,
} from \"std/string\"
import * as Str from \"std/string\"

export struct Boxed derives Shape {
  label: string
}

export function checkDup(text: string): bool uses alloc {
  return contains(text, \"a\") && sw(text, \"b\") && length(text) > 0 && Str.endsWith(text, \"c\")
}
";
        let diags = lint_source_typed(src, "src/a.nra", &cfg);
        assert_eq!(
            diags
                .iter()
                .filter(|d| d.rule == "import/no-duplicates")
                .count(),
            1
        );
        let (fixed, applied) = nox_lint::apply_fixes(src, &diags, FixFilter::SafeFix);
        assert_eq!(applied, 1);
        assert!(
            fixed.contains("import { contains, length, startsWith as sw } from \"std/string\"")
        );
        assert_eq!(fixed.matches("from \"std/string\"").count(), 2);
        assert_eq!(lint_source_typed(&fixed, "src/a.nra", &cfg), Vec::new());
    }

    #[test]
    fn rule_24_prefer_template_positive_negative_and_autofix() {
        let cfg = LintConfig::default();
        let src = "\
export function greet(name: string, n: int): string uses alloc {
  const sum = n + 1
  const msg = \"hello, \" + name + \"!\"
  return sum > 0 ? msg : \"x\"
}
";
        let diags = lint_source_typed_allowing(src, "src/a.nra", &cfg, &["E0216"]);
        assert_eq!(
            diags.iter().filter(|d| d.rule == "prefer-template").count(),
            1
        );
        let (fixed, applied) = nox_lint::apply_fixes(src, &diags, FixFilter::SafeFix);
        assert_eq!(applied, 1);
        assert!(fixed.contains("const msg = `hello, ${name}!`"));
        assert_eq!(lint_source_typed(&fixed, "src/a.nra", &cfg), Vec::new());

        let neg_src = "\
export function okStrings(name: string, n: int): string uses alloc {
  const okStatic = \"hello \" + \"world\"
  const okEmpty = \"\" + name
  const sum = n + 1
  return sum > 0 ? `${okStatic}:${okEmpty}` : \"x\"
}
";
        assert_eq!(
            lint_source_typed_allowing(neg_src, "src/a.nra", &cfg, &["E0216"])
                .iter()
                .filter(|d| d.rule == "prefer-template")
                .count(),
            0
        );

        let no_types = LintConfig {
            type_aware: false,
            ..Default::default()
        };
        assert_eq!(
            lint_source_file(src, "src/a.nra", &no_types)
                .iter()
                .filter(|d| d.rule == "prefer-template")
                .count(),
            1
        );
        assert_eq!(
            lint_source_file(neg_src, "src/a.nra", &no_types)
                .iter()
                .filter(|d| d.rule == "prefer-template")
                .count(),
            0
        );

        // Asymmetric parens, nested TemplateLit parts (${n}, ${123}), and LHS of non-`+` binary ops
        let paren_and_nested = "\
function cases(s: string, n: string): bool {
  const p1 = \"hi \" + (s)
  const p2 = (s) + \" hi\"
  const t1 = \"n=\" + `${n}` + s
  const t2 = \"n=\" + `${123}` + s
  const cmp1 = (\"hi \" + s) == \"hi a\"
  const cmp2 = \"hi \" + s == \"hi a\"
  return p1 == p2 && t1 == t2 && cmp1 && cmp2
}
";
        let pn_diags = lint_source_file(paren_and_nested, "src/a.nra", &no_types);
        assert_eq!(
            pn_diags
                .iter()
                .filter(|d| d.rule == "prefer-template")
                .count(),
            6,
            "unexpected prefer-template diagnostics: {pn_diags:?}"
        );
        let (pn_fixed, pn_applied) =
            nox_lint::apply_fixes(paren_and_nested, &pn_diags, FixFilter::SafeFix);
        assert_eq!(pn_applied, 6);
        modules::parse_source(Arc::from(pn_fixed.as_str()), 0, 0, "src/a.nra", true)
            .expect("rewritten parens and templates must parse");
        assert!(pn_fixed.contains("const p1 = `hi ${s}`\n"));
        assert!(pn_fixed.contains("const p2 = `${s} hi`\n"));
        assert!(pn_fixed.contains("const t1 = `n=${n}${s}`\n"));
        assert!(pn_fixed.contains("const t2 = `n=${123}${s}`\n"));
        assert!(pn_fixed.contains("const cmp1 = (`hi ${s}`) == \"hi a\"\n"));
        assert!(pn_fixed.contains("const cmp2 = `hi ${s}` == \"hi a\"\n"));
    }

    #[test]
    fn rules_25_and_26_prefer_includes_and_starts_ends_with() {
        let cfg = LintConfig::default();
        let src = "\
import * as Arrays from \"std/array\"
import * as Str from \"std/string\"

export function checks(text: string, pat: string, items: Array<int>): bool uses alloc {
  const a = Str.indexOf(text, \"hi\") is Some(_)
  const b = Str.indexOf(text, \"no\") is None
  const c = Arrays.indexOf(items, 42) != None
  const d = Arrays.indexOf(items, 7) == None
  const e = Str.indexOf(text, pat) is Some(0)
  const f = Str.indexOf(text, pat) == Some(0)
  const g = Str.slice(text, Str.length(text) - Str.length(pat), Str.length(text)) == Some(pat)
  const h = Str.indexOf(text, \"opt\") is Option.None
  let bound = false
  if (Str.indexOf(text, \"k\") is Some(idx)) {
    bound = idx >= 0
  }
  return a && b && c && d && e && f && g && h && bound
}
";
        let diags = lint_source_typed(src, "src/a.nra", &cfg);
        assert_eq!(
            diags.iter().filter(|d| d.rule == "prefer-includes").count(),
            5
        );
        assert_eq!(
            diags
                .iter()
                .filter(|d| d.rule == "prefer-string-starts-ends-with")
                .count(),
            3
        );
        let (fixed, applied) = nox_lint::apply_fixes(src, &diags, FixFilter::SafeFix);
        assert_eq!(applied, 8);
        assert!(fixed.contains("const a = Str.contains(text, \"hi\")"));
        assert!(fixed.contains("const b = !Str.contains(text, \"no\")"));
        assert!(fixed.contains("const c = Arrays.contains(items, 42)"));
        assert!(fixed.contains("const d = !Arrays.contains(items, 7)"));
        assert!(fixed.contains("const e = Str.startsWith(text, pat)"));
        assert!(fixed.contains("const f = Str.startsWith(text, pat)"));
        assert!(fixed.contains("const g = Str.endsWith(text, pat)"));
        assert!(fixed.contains("const h = !Str.contains(text, \"opt\")"));
        assert_eq!(lint_source_typed(&fixed, "src/a.nra", &cfg), Vec::new());

        // C-style -1 / >= 0 / == 0 and asymmetric paren forms in AST-only mode (skipped for Arrays == 0)
        let ast_only_src = "\
import * as Str from \"std/string\"
import * as Arrays from \"std/array\"

function astChecks(s: string, p: string, xs: Array<int>): bool {
  const a = (Str.indexOf(s, p)) != -1
  const b = Str.indexOf(s, p) != (-1)
  const c = Str.indexOf(s, p) >= 0
  const d = (Str.indexOf(s, p)) == 0
  const e = Str.indexOf(s, p) == (0)
  const f = Arrays.indexOf(xs, 0) == 0
  return a && b && c && d && e && f
}
";
        let ast_cfg = LintConfig {
            type_aware: false,
            ..Default::default()
        };
        let ast_diags = lint_source_file(ast_only_src, "src/a.nra", &ast_cfg);
        assert_eq!(
            ast_diags
                .iter()
                .filter(|d| d.rule == "prefer-includes")
                .count(),
            3
        );
        assert_eq!(
            ast_diags
                .iter()
                .filter(|d| d.rule == "prefer-string-starts-ends-with")
                .count(),
            2
        );
        let (ast_fixed, ast_applied) =
            nox_lint::apply_fixes(ast_only_src, &ast_diags, FixFilter::SafeFix);
        assert_eq!(ast_applied, 5);
        modules::parse_source(Arc::from(ast_fixed.as_str()), 0, 0, "src/a.nra", true)
            .expect("rewritten ast_only indexOf parens must parse");
        assert!(ast_fixed.contains("const a = Str.contains(s, p)\n"));
        assert!(ast_fixed.contains("const b = Str.contains(s, p)\n"));
        assert!(ast_fixed.contains("const d = Str.startsWith(s, p)\n"));
        assert!(ast_fixed.contains("const e = Str.startsWith(s, p)\n"));
    }

    #[test]
    fn rule_27_prefer_static_regex_inside_loop_only() {
        let cfg = LintConfig::default();
        let src = "\
import * as Regex from \"std/regex\"

export function matchAll(lines: Array<string>, dynPat: string): int uses alloc {
  const outside = Regex.compile(\"^[a-z]+$\")
  let hits = outside is Ok(_) ? 0 : 1
  for (const line of lines) {
    if (Regex.compile(\"[0-9]+\") is Ok(re)) {
      if (Regex.matches(re, line)) {
        hits++
      }
    }
    if (Regex.compile(dynPat) is Ok(_)) {
      hits++
    }
  }
  return hits
}
";
        let diags = lint_source_typed(src, "src/a.nra", &cfg);
        assert_eq!(
            rule_names(&diags),
            vec!["prefer-static-regex"],
            "expected only constant Regex.compile inside loop: {diags:?}"
        );
    }

    #[test]
    fn fix_filter_and_convergent_fixes_respect_kind_and_utf8() {
        let source = "const _ = \"héllo\" // nox-ignore-next-line no-self-compare\nfunction f(x: int): bool { return x == x }\n";
        let line_index = LineIndex::new(source);
        assert_eq!(line_index.line_count(), 3);

        let suggestion = LintDiagnostic {
            rule: "no-template-curly-in-string".into(),
            category: LintCategory::Suspicious,
            severity: Severity::Error,
            pos: Pos { line: 1, column: 1 },
            end: Pos { line: 1, column: 2 },
            message: "s".to_owned(),
            hint: None,
            unnecessary: false,
            fix: Some(LintFix::new(
                "suggest",
                FixKind::Suggestion,
                vec![LintEdit::new(
                    Pos {
                        line: 1,
                        column: 11,
                    },
                    Pos {
                        line: 1,
                        column: 18,
                    },
                    "`héllo`",
                )],
            )),
        };

        let (_, none_count) = nox_lint::apply_fixes(
            source,
            std::slice::from_ref(&suggestion),
            FixFilter::SafeFix,
        );
        assert_eq!(none_count, 0);

        let (updated, sugg_count) = nox_lint::apply_fixes(
            source,
            std::slice::from_ref(&suggestion),
            FixFilter::SafeFixOrSuggestion,
        );
        assert_eq!(sugg_count, 1);
        assert!(updated.starts_with("const _ = `héllo`"));
        assert!(nox_lint::find_rule_meta("prefer-static-regex").is_some());

        // Convergent multi-pass fix removes unused + duplicate directives cleanly
        let cascaded = "\
function f(x: int): bool {
  // nox-ignore-next-line import/no-duplicates, no-self-compare, no-self-compare
  return x == 1
}
";
        let cfg = LintConfig::default();
        let (converged, total) =
            nox_lint::apply_convergent_fixes(cascaded, FixFilter::SafeFix, 5, |txt| {
                lint_source_file(txt, "src/a.nra", &cfg)
            });
        assert!(total >= 1);
        assert_eq!(lint_source_file(&converged, "src/a.nra", &cfg), Vec::new());
    }

    #[test]
    fn catalog_and_ast_rules_integrate_with_directives_overrides_and_autofixes() {
        assert_eq!(RULE_CATALOG.len(), 27);
        let mut names = std::collections::BTreeSet::new();
        for meta in RULE_CATALOG {
            assert!(
                names.insert(meta.name),
                "duplicate rule name in RULE_CATALOG: {}",
                meta.name
            );
            assert_eq!(nox_lint::find_rule_meta(meta.name), Some(*meta));
        }

        let cfg = LintConfig::default();
        let src = "\
import { contains as contains } from \"std/string\"
struct Pair { x: int }
function check(x: int): Pair {
  // nox-ignore-next-line yoda -- preserve intentional literal left order
  const ok = 0 == x
  const bad = 1 == x
  if (ok && bad) {
    print(\"dbg\")
  }
  return Pair { x: x }
}
test \"prints ok\" {
  print(\"in test\")
}
";
        let lib_diags = lint_source_file(src, "src/lib.nra", &cfg);
        assert_eq!(
            rule_names(&lib_diags),
            vec![
                "no-useless-rename",
                "yoda",
                "no-debug-print",
                "struct-field-shorthand",
            ]
        );
        // `no-debug-print` is disabled automatically for CLI/main entry paths in mzwing preset
        let cli_diags = lint_source_file(src, "src/cli/main.nra", &cfg);
        assert_eq!(
            rule_names(&cli_diags),
            vec!["no-useless-rename", "yoda", "struct-field-shorthand"]
        );

        let (converged, fixed_count) =
            nox_lint::apply_convergent_fixes(src, FixFilter::SafeFix, 5, |txt| {
                lint_source_file(txt, "src/cli/main.nra", &cfg)
            });
        assert_eq!(fixed_count, 3);
        assert!(converged.contains("import { contains } from \"std/string\""));
        assert!(converged.contains("const bad = x == 1"));
        assert!(converged.contains("Pair { x }"));
        assert_eq!(
            lint_source_file(&converged, "src/cli/main.nra", &cfg),
            Vec::new()
        );
    }

    fn verify_package_lint_invariants(package: &modules::Package, config: &LintConfig) {
        let mut checker = body::check_package(package);
        let effects = effects::check_effects(&mut checker, &|| {});
        for module in &package.modules {
            let diags = nox_lint::lint_module(&checker, &effects, module, config);
            for diag in &diags {
                assert!(diag.pos.line >= 1 && diag.pos.column >= 1);
                assert!(
                    (diag.pos.line, diag.pos.column) <= (diag.end.line, diag.end.column),
                    "inverted span in {}: {diag:?}",
                    module.file
                );
                assert!(
                    nox_lint::find_rule_meta(&diag.rule).is_some(),
                    "unknown rule metadata `{}` in {}",
                    diag.rule,
                    module.file
                );
            }
            if !diags.is_empty() {
                // Every SafeFix must keep real-world Narra source parseable (Suggestion fixes may rewrite prose `${...}`)
                let (rewritten, applied) =
                    nox_lint::apply_fixes(&module.parsed.text, &diags, FixFilter::SafeFix);
                if applied > 0 {
                    assert!(
                        modules::parse_source(
                            Arc::from(rewritten.as_str()),
                            0,
                            0,
                            &module.file,
                            true
                        )
                        .is_ok(),
                        "autofixed module `{}` failed to parse cleanly",
                        module.file
                    );
                }
            }
        }
    }

    #[test]
    fn lint_runs_cleanly_across_selfhost_and_unimusic_without_crashing() {
        let cfg = LintConfig::default();
        let narra_src =
            PathBuf::from(std::env::var_os("NARRA_SRC").expect("NARRA_SRC must be set in devenv"));
        let selfhost_pkg = modules::load(
            narra_src
                .join("selfhost")
                .to_str()
                .expect("UTF-8 selfhost path"),
        )
        .expect("load selfhost");
        verify_package_lint_invariants(&selfhost_pkg, &cfg);

        let unimusic = Path::new("/Users/mzwing/repos/LiteUni/UniMusic/app");
        if unimusic.exists() {
            let pkg =
                modules::load(unimusic.to_str().expect("UTF-8 path")).expect("load unimusic app");
            verify_package_lint_invariants(&pkg, &cfg);
        }
    }

    #[test]
    fn rule_masks_gating_and_no_type_aware_local_scopes() {
        for (&rule_id, meta) in RuleId::ALL.iter().zip(RULE_CATALOG.iter()) {
            assert_eq!(RuleId::from_name(meta.name), Some(rule_id));
            assert_eq!(
                (TYPE_AWARE_RULES_MASK & rule_id.bit()) != 0,
                meta.type_aware
            );
        }

        let none_cfg = LintConfig::from_preset(LintPreset::None);
        assert_eq!(none_cfg.enabled_rule_mask("src/app.nra"), 0);
        assert!(!none_cfg.has_enabled_directive_rules("src/app.nra"));
        let src = "\
function f(x: int): bool {
  // nox-ignore-next-line no-self-compare
  return 1 == x && x == x
}
";
        assert_eq!(lint_source_file(src, "src/app.nra", &none_cfg), Vec::new());

        let mut dir_only = LintConfig::from_preset(LintPreset::None);
        dir_only.report_unused_disable_directives = Severity::Error;
        assert_eq!(
            dir_only.enabled_rule_mask("src/app.nra"),
            RuleId::UnusedDisableDirective.bit()
        );
        assert!(dir_only.has_enabled_directive_rules("src/app.nra"));
        assert_eq!(
            rule_names(&lint_source_file(src, "src/app.nra", &dir_only)),
            vec!["unused-disable-directive"]
        );

        let mut ast_only = LintConfig::from_preset(LintPreset::None);
        ast_only.rules.insert("yoda".to_owned(), Severity::Error);
        assert_eq!(
            rule_names(&lint_source_file(src, "src/app.nra", &ast_only)),
            vec!["yoda"]
        );

        let mut sem_only = LintConfig::from_preset(LintPreset::None);
        sem_only
            .rules
            .insert("no-self-compare".to_owned(), Severity::Error);
        assert_eq!(
            rule_names(&lint_source_file(
                "function g(x: int): bool { return 1 == x && x == x }\n",
                "src/app.nra",
                &sem_only,
            )),
            vec!["no-self-compare"]
        );

        let rec_cfg = LintConfig::from_preset(LintPreset::Recommended);
        assert!(!rec_cfg.has_enabled_directive_rules("src/app.nra"));
        assert_eq!(
            rec_cfg.enabled_rule_mask("src/app.nra") & DIRECTIVE_RULES_MASK,
            0
        );

        let mzw_cfg = LintConfig::default();
        assert_ne!(
            mzw_cfg.enabled_rule_mask("src/lib.nra") & RuleId::NoDebugPrint.bit(),
            0
        );
        assert_eq!(
            mzw_cfg.enabled_rule_mask("src/cli/main.nra") & RuleId::NoDebugPrint.bit(),
            0
        );
        assert_ne!(
            mzw_cfg.enabled_rule_mask("src/lib.nra") & (AST_RULES_MASK | SEMANTIC_RULES_MASK),
            0
        );

        let disabled = LintConfig {
            enable: false,
            ..Default::default()
        };
        assert_eq!(disabled.enabled_rule_mask("src/lib.nra"), 0);
        assert!(!disabled.has_enabled_directive_rules("src/lib.nra"));

        // Flat scope stack must truncate sibling block locals so global `globalFlag` does not leak
        let untyped_cfg = LintConfig {
            type_aware: false,
            ..Default::default()
        };
        let scope_src = "\
const globalFlag = true
function scoped(paramFlag: bool) {
  if (true) {
    const globalFlag = false
    if (globalFlag) {}
  }
  while (globalFlag) {
    const _ = 1
  }
  while (paramFlag) {
    const _ = 2
  }
}
";
        let loop_hits = lint_source_file(scope_src, "src/a.nra", &untyped_cfg);
        assert_eq!(
            loop_hits
                .iter()
                .filter(|d| d.rule == "no-unmodified-loop-condition")
                .count(),
            1,
            "sibling block local must not leak to outer while condition: {loop_hits:?}"
        );
    }
}
