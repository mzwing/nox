//! M7 and Wave 2 tests for `nox-fmt`: presets, `nox.toml` / `narra-fmt.toml` discovery, explicit `-c`, `ignores`, `sortImports`, `organize_imports`, `nox-fmt-ignore`, line diffs, and range formatting

#[cfg(test)]
mod tests {
    use std::fs;
    use std::path::PathBuf;
    use std::sync::atomic::{AtomicU64, Ordering};

    use nox_fmt::{FmtConfig, FmtPreset, LineEdit, SortOrder};

    static NEXT_TMP_ID: AtomicU64 = AtomicU64::new(0);

    struct TempDir {
        path: PathBuf,
    }

    impl TempDir {
        fn new(prefix: &str) -> Self {
            let id = NEXT_TMP_ID.fetch_add(1, Ordering::Relaxed);
            let path = std::env::temp_dir().join(format!("nox-fmt-m7-{prefix}-{id}"));
            drop(fs::remove_dir_all(&path));
            fs::create_dir_all(&path).expect("create temp dir");
            Self { path }
        }
    }

    impl Drop for TempDir {
        fn drop(&mut self) {
            drop(fs::remove_dir_all(&self.path));
        }
    }

    #[test]
    fn defaults_and_presets_preserve_backward_compatibility() {
        let def = nox_fmt::create_default_config();
        assert_eq!(def.print_width, 100);
        assert_eq!(def.tab_width, 2);
        assert!(!def.use_tabs);
        assert!(def.trailing_comma);
        assert_eq!(def.preset, FmtPreset::Default);
        assert!(!def.sort_imports.enable);
        assert!(!def.sort_imports.newlines_between);
        assert_eq!(def.sort_imports.order, SortOrder::Asc);
        assert_eq!(def.ignores, Vec::<String>::new());
        assert_eq!(FmtConfig::default(), def);

        let mz = nox_fmt::create_preset_config(FmtPreset::Mzwing);
        assert_eq!(mz.print_width, 120);
        assert_eq!(mz.tab_width, 2);
        assert!(!mz.use_tabs);
        assert!(mz.trailing_comma);
        assert_eq!(mz.preset, FmtPreset::Mzwing);
        assert!(mz.sort_imports.enable);
        assert!(!mz.sort_imports.newlines_between);
        assert_eq!(mz.sort_imports.order, SortOrder::Asc);
    }

    #[test]
    fn parses_narra_fmt_toml_order_independent_preset_and_arrays() {
        let after_override = "\
printWidth = 80
preset = \"mzwing\"
ignores = [
  \"generated/**\", # trailing comment
  '*.gen.nra',
]
[sortImports]
newlinesBetween = true
order = \"desc\"
";
        let cfg = nox_fmt::parse_narra_fmt_toml(after_override).expect("parse standalone config");
        assert_eq!(cfg.preset, FmtPreset::Mzwing);
        assert_eq!(cfg.print_width, 80);
        assert!(cfg.sort_imports.enable);
        assert!(cfg.sort_imports.newlines_between);
        assert_eq!(cfg.sort_imports.order, SortOrder::Desc);
        assert_eq!(
            cfg.ignores,
            vec!["generated/**".to_owned(), "*.gen.nra".to_owned()]
        );

        let inline_cfg = nox_fmt::parse_narra_fmt_toml(
            "sortImports = { newlinesBetween = true, order = \"asc\" }\n",
        )
        .expect("parse inline sortImports");
        assert!(inline_cfg.sort_imports.enable);
        assert!(inline_cfg.sort_imports.newlines_between);
        assert_eq!(inline_cfg.sort_imports.order, SortOrder::Asc);

        let narra_toml_cfg = nox_fmt::parse_fmt_config(
            "[package]\nname = \"app\"\n[fmt]\npreset = \"mzwing\"\n[fmt.sortImports]\nnewlinesBetween = true\n",
        )
        .expect("parse narra.toml [fmt]");
        assert_eq!(narra_toml_cfg.print_width, 120);
        assert!(narra_toml_cfg.sort_imports.enable);
        assert!(narra_toml_cfg.sort_imports.newlines_between);
        assert_eq!(narra_toml_cfg.package_name.as_deref(), Some("app"));

        let err_unknown_sec = nox_fmt::parse_narra_fmt_toml("[bogus]\nprintWidth = 80\n")
            .expect_err("unknown section");
        assert!(
            err_unknown_sec.contains("narra-fmt.toml:1:"),
            "{err_unknown_sec}"
        );

        let err_unclosed =
            nox_fmt::parse_narra_fmt_toml("ignores = [\n\"a\"\n").expect_err("unclosed array");
        assert!(err_unclosed.contains("narra-fmt.toml:1:"), "{err_unclosed}");
    }

    #[test]
    fn config_discovery_and_ignore_globs_work_across_workspace() {
        let scratch = TempDir::new("discover");
        let root = fs::canonicalize(&scratch.path).expect("canonical");
        let pkg_a = root.join("pkg_a/src");
        let pkg_b = root.join("pkg_b/src");
        fs::create_dir_all(&pkg_a).expect("mkdir pkg_a");
        fs::create_dir_all(&pkg_b).expect("mkdir pkg_b");

        fs::write(
            root.join("narra-fmt.toml"),
            "preset = \"mzwing\"\nignores = [\"**/gen/**\", \"*.snap.nra\"]\n",
        )
        .expect("write ws narra-fmt.toml");
        fs::write(
            root.join("pkg_a/narra.toml"),
            "[package]\nname = \"alpha\"\n",
        )
        .expect("write pkg_a narra.toml");
        fs::write(
            root.join("pkg_b/narra.toml"),
            "[package]\nname = \"beta\"\n",
        )
        .expect("write pkg_b narra.toml");
        fs::write(root.join("pkg_b/.narra-fmt.toml"), "printWidth = 72\n")
            .expect("write pkg_b .narra-fmt.toml");

        let root_str = nox_fmt::get_directory(root.to_str().expect("utf8"), true);
        let dir_a = nox_fmt::get_directory(pkg_a.join("main.nra").to_str().expect("utf8"), false);
        let (cfg_a, cfg_dir_a) = nox_fmt::find_config_with_dir(&dir_a, |_| Some(root_str.clone()))
            .expect("find pkg_a config");
        assert_eq!(cfg_a.preset, FmtPreset::Mzwing);
        assert_eq!(cfg_a.print_width, 120);
        assert_eq!(cfg_a.package_name.as_deref(), Some("alpha"));
        assert_eq!(cfg_dir_a.as_deref(), Some(root_str.as_str()));
        assert!(cfg_a.is_ignored_in(
            pkg_a.join("gen/foo.nra").to_str().expect("utf8"),
            cfg_dir_a.as_deref()
        ));
        assert!(cfg_a.is_ignored_in("out.snap.nra", cfg_dir_a.as_deref()));
        assert!(!cfg_a.is_ignored_in(
            pkg_a.join("main.nra").to_str().expect("utf8"),
            cfg_dir_a.as_deref()
        ));

        let dir_b = nox_fmt::get_directory(pkg_b.join("lib.nra").to_str().expect("utf8"), false);
        let (cfg_b, _) =
            nox_fmt::find_config_with_dir(&dir_b, |_| Some(root_str)).expect("find pkg_b config");
        assert_eq!(cfg_b.print_width, 72);
        assert_eq!(cfg_b.package_name.as_deref(), Some("beta"));
    }

    #[test]
    fn sort_imports_groups_merges_and_preserves_comments_and_headers() {
        let input = "\
// Copyright header

// comment on internal
import { z, b as b2, a } from \"app/zeta\" // tail app
import * as UI from \"sapling/ui\"
import { x, a } from \"app/zeta\"
import {
  /* inner */
  m,
  m,
} from \"app/zeta\"
import * as Str from \"std/string\" // tail std
import * as AppZeta from \"app/zeta\"

function main() {
  const   v   =   1
}
";
        let mut cfg = nox_fmt::create_preset_config(FmtPreset::Mzwing);
        cfg.package_name = Some(String::from("app"));
        cfg.sort_imports.newlines_between = true;

        let formatted = nox_fmt::format_source(input, cfg.clone()).expect("format sorted imports");
        let want = "\
// Copyright header

import * as Str from \"std/string\" // tail std

import * as UI from \"sapling/ui\"

import * as AppZeta from \"app/zeta\"
// comment on internal
import {
  /* inner */
  a,
  b as b2,
  m,
  x,
  z,
} from \"app/zeta\" // tail app

function main() {
  const v = 1
}
";
        assert_eq!(formatted, want);
        assert_eq!(
            nox_fmt::format_source(&formatted, cfg).expect("idempotent"),
            want
        );
    }

    #[test]
    fn organize_imports_works_independently_and_leaves_body_untouched() {
        let input = "\
import { b, a } from \"std/set\"
import * as Mod from \"other/mod\"
import { a } from \"std/set\"

function messy() {  const   x   =   1+2  }
";
        // Uses default config where sort_imports.enable is false
        let out = nox_fmt::organize_imports(input, nox_fmt::create_default_config())
            .expect("organize imports");
        let want = "\
import { a, b } from \"std/set\"
import * as Mod from \"other/mod\"

function messy() {  const   x   =   1+2  }
";
        assert_eq!(out, want);

        let no_imports = "function untouched() { const  x = 1 }\n";
        assert_eq!(
            nox_fmt::organize_imports(no_imports, nox_fmt::create_default_config())
                .expect("no imports"),
            no_imports
        );
    }

    #[test]
    fn ignore_directives_preserve_exact_slices() {
        let input = "\
// narra-fmt-ignore
const   MATRIX   =   [
    1,   0,
    0,   1,
] // after matrix

// narra-fmt-ignore-next-line
function   untouched(  a: i32  ) {  return   a+1  }

// narra-fmt-ignore-next-line

const   FORMATTED   =   1+2

function mixed() {
  // narra-fmt-ignore: alignment
  const   keep   =   [   1,   2   ]
  const   fix   =   1+2
  const elems = [
    // narra-fmt-ignore
    [  1,    2  ],
    [  3,    4  ],
  ]
}
";
        let formatted = nox_fmt::format_source(input, nox_fmt::create_default_config())
            .expect("format ignores");
        let want = "\
// narra-fmt-ignore
const   MATRIX   =   [
    1,   0,
    0,   1,
] // after matrix

// narra-fmt-ignore-next-line
function   untouched(  a: i32  ) {  return   a+1  }

// narra-fmt-ignore-next-line

const FORMATTED = 1 + 2

function mixed() {
  // narra-fmt-ignore: alignment
  const   keep   =   [   1,   2   ]
  const fix = 1 + 2
  const elems = [
    // narra-fmt-ignore
    [  1,    2  ],
    [3, 4],
  ]
}
";
        assert_eq!(formatted, want);
        assert_eq!(
            nox_fmt::format_source(&formatted, nox_fmt::create_default_config())
                .expect("idempotent"),
            want
        );
    }

    #[test]
    fn diff_line_edits_produces_minimal_reconstructible_hunks() {
        assert_eq!(nox_fmt::diff_line_edits("a\nb\n", "a\nb\n"), Vec::new());

        let old = "line0\nline1_old\nline2\nline3_old\nline4\n";
        let new = "line0\nline1_new\nline2\nline3_new\nline4\n";
        let edits = nox_fmt::diff_line_edits(old, new);
        assert_eq!(
            edits,
            vec![
                LineEdit {
                    start_line: 1,
                    end_line: 2,
                    start_col: 0,
                    end_col: 0,
                    new_text: "line1_new\n".to_owned(),
                },
                LineEdit {
                    start_line: 3,
                    end_line: 4,
                    start_col: 0,
                    end_col: 0,
                    new_text: "line3_new\n".to_owned(),
                },
            ]
        );
        assert_eq!(nox_fmt::apply_line_edits(old, &edits), new);

        // No trailing newline at EOF + Unicode multi-byte line
        let no_nl_old = "const a = \"αβγ\"";
        let no_nl_new = "const a = \"αβγ\"\n";
        let eof_edits = nox_fmt::diff_line_edits(no_nl_old, no_nl_new);
        assert_eq!(nox_fmt::apply_line_edits(no_nl_old, &eof_edits), no_nl_new);

        // Insertion + deletion round-trip
        let mix_old = "keep1\ndrop1\ndrop2\nkeep2\n";
        let mix_new = "keep1\nadded\nkeep2\ntail\n";
        let mix_edits = nox_fmt::diff_line_edits(mix_old, mix_new);
        assert_eq!(nox_fmt::apply_line_edits(mix_old, &mix_edits), mix_new);
    }

    #[test]
    fn format_range_only_edits_requested_lines() {
        let input = "\
const   top   =   1

function demo() {
  const   first   =   1+2
  const   target   =   3+4
  const   third   =   5+6
}

const   bottom   =   2
";
        assert_eq!(
            nox_fmt::format_range(input, nox_fmt::create_default_config(), 3, 3).expect("empty"),
            Vec::new()
        );

        // Line 4 (0-based) is `  const   target   =   3+4`
        let edits = nox_fmt::format_range(input, nox_fmt::create_default_config(), 4, 5)
            .expect("range format");
        assert_eq!(
            edits,
            vec![LineEdit {
                start_line: 4,
                end_line: 5,
                start_col: 0,
                end_col: 0,
                new_text: "  const target = 3 + 4\n".to_owned(),
            }]
        );
        let applied = nox_fmt::apply_line_edits(input, &edits);
        assert!(applied.contains("const   top   =   1"));
        assert!(applied.contains("const   first   =   1+2"));
        assert!(applied.contains("const target = 3 + 4"));
        assert!(applied.contains("const   third   =   5+6"));
        assert!(applied.contains("const   bottom   =   2"));

        // Expanding one selected line into multiple lines preserves siblings
        let mut narrow = nox_fmt::create_default_config();
        narrow.print_width = 24;
        let wrap_in = "const   a   =   1\nconst values = [100, 200, 300]\nconst   b   =   2\n";
        let wrap_edits = nox_fmt::format_range(wrap_in, narrow, 1, 2).expect("wrap range");
        let wrapped = nox_fmt::apply_line_edits(wrap_in, &wrap_edits);
        assert_eq!(
            wrapped,
            "const   a   =   1\nconst values = [\n  100,\n  200,\n  300,\n]\nconst   b   =   2\n"
        );
    }

    #[test]
    fn sort_imports_desc_and_ignored_imports_and_special_decls() {
        let desc_in = "\
import { a, c, b } from \"std/set\"
// narra-fmt-ignore
import {   z,   a   } from \"app/pinned\"
import * as M from \"app/zeta\"
import * as A from \"app/alpha\"
";
        let mut desc_cfg = nox_fmt::create_preset_config(FmtPreset::Mzwing);
        desc_cfg.package_name = Some(String::from("app"));
        desc_cfg.sort_imports.order = SortOrder::Desc;
        let desc_out = nox_fmt::format_source(desc_in, desc_cfg).expect("desc format");
        assert_eq!(
            desc_out,
            "\
import { c, b, a } from \"std/set\"
// narra-fmt-ignore
import {   z,   a   } from \"app/pinned\"
import * as M from \"app/zeta\"
import * as A from \"app/alpha\"
"
        );

        let special_in = "\
// narra-fmt-ignore
@trusted
export async function   weird(  x: i32  ): i32 {   return   x+1   }

// narra-fmt-ignore
extern {  function   raw(  )  } from \"c\"

function helper(flag: bool): i32 {
  // narra-fmt-ignore
  unsafe {  const   u  =  1  }
  // narra-fmt-ignore
  return   flag ?   1 :   2
}
";
        let special_out = nox_fmt::format_source(special_in, nox_fmt::create_default_config())
            .expect("special decls");
        assert_eq!(special_out, special_in);

        let mut glob_cfg = nox_fmt::create_default_config();
        glob_cfg.ignores = vec![String::from("dir/"), String::from("item_?.nra")];
        assert!(glob_cfg.is_ignored("dir/sub/a.nra"));
        assert!(glob_cfg.is_ignored("item_1.nra"));
        assert!(!glob_cfg.is_ignored("item_12.nra"));
    }

    #[test]
    fn parses_nox_toml_with_sibling_sections_and_combined_ignores() {
        let unified = "\
ignores = [\"dist/**\", \"gen/**\"]

[package]
name = \"ignored-here\"

[lint]
enable = true

[lint.rules]
unused = \"warn\"

[fmt]
preset = \"mzwing\"
printWidth = 96
ignores = [\"gen/**\", \"*.snap.nra\"]

[[lint.overrides]]
files = [\"tests/**\"]
rules = { unused = \"off\" }

[fmt.sortImports]
newlinesBetween = true
order = \"desc\"
";
        let cfg = nox_fmt::parse_nox_toml(unified).expect("parse unified nox.toml");
        assert_eq!(cfg.preset, FmtPreset::Mzwing);
        assert_eq!(cfg.print_width, 96);
        assert!(cfg.sort_imports.enable);
        assert!(cfg.sort_imports.newlines_between);
        assert_eq!(cfg.sort_imports.order, SortOrder::Desc);
        assert_eq!(
            cfg.ignores,
            vec![
                "dist/**".to_owned(),
                "gen/**".to_owned(),
                "*.snap.nra".to_owned(),
            ]
        );
        assert_eq!(cfg.package_name, None);

        let top_ignores_only =
            nox_fmt::parse_nox_toml("ignores = [\"out/**\"]\n[lint]\nenable = true\n")
                .expect("parse top-level ignores only");
        assert_eq!(top_ignores_only.ignores, vec!["out/**".to_owned()]);

        let lint_only = nox_fmt::parse_nox_toml(
            "[lint]\nenable = true\n[[lint.overrides]]\nfiles = [\n  \"a/**\",\n]\nrules = { unused = \"off\" }\n",
        )
        .expect("parse lint-only nox.toml");
        assert_eq!(lint_only, nox_fmt::create_default_config());

        let err_top =
            nox_fmt::parse_nox_toml("printWidth = 80\n").expect_err("reject flat key in nox.toml");
        assert!(err_top.contains("nox.toml:1:"), "{err_top}");

        let err_sec = nox_fmt::parse_nox_toml("[bogus]\nprintWidth = 80\n")
            .expect_err("reject unknown section");
        assert!(err_sec.contains("nox.toml:1:"), "{err_sec}");
    }

    #[test]
    fn discovery_precedence_prefers_nox_over_legacy_and_explicit_c_accepts_both_formats() {
        let scratch = TempDir::new("wave2-precedence");
        let root = fs::canonicalize(&scratch.path).expect("canonical");

        let d1 = root.join("tier1_nox_first");
        let d2 = root.join("tier2_dot_nox");
        let d3 = root.join("tier3_narra_fmt");
        let d4 = root.join("tier4_dot_narra_fmt");
        let d5 = root.join("tier5_narra_toml");
        let d6 = root.join("tier6_lint_only_nox");
        let ws = root.join("ws");
        let sub = ws.join("sub");
        for dir in [&d1, &d2, &d3, &d4, &d5, &d6, &sub] {
            fs::create_dir_all(dir).expect("mkdir");
        }

        fs::write(d1.join("nox.toml"), "[fmt]\nprintWidth = 60\n").expect("write nox.toml");
        fs::write(d1.join(".nox.toml"), "[fmt]\nprintWidth = 62\n").expect("write .nox.toml");
        fs::write(d1.join("narra-fmt.toml"), "printWidth = 64\n").expect("write narra-fmt.toml");
        fs::write(
            d1.join("narra.toml"),
            "[package]\nname = \"tier1\"\n[fmt]\nprintWidth = 68\n",
        )
        .expect("write narra.toml");

        fs::write(d2.join(".nox.toml"), "[fmt]\nprintWidth = 62\n").expect("write .nox.toml");
        fs::write(d2.join("narra-fmt.toml"), "printWidth = 64\n").expect("write narra-fmt.toml");

        fs::write(d3.join("narra-fmt.toml"), "printWidth = 64\n").expect("write narra-fmt.toml");
        fs::write(d3.join(".narra-fmt.toml"), "printWidth = 66\n").expect("write .narra-fmt.toml");

        fs::write(d4.join(".narra-fmt.toml"), "printWidth = 66\n").expect("write .narra-fmt.toml");
        fs::write(d4.join("narra.toml"), "[fmt]\nprintWidth = 68\n").expect("write narra.toml");

        fs::write(d5.join("narra.toml"), "[fmt]\nprintWidth = 68\n").expect("write narra.toml");

        // Lint-only nox.toml in the same dir falls through to legacy narra-fmt.toml
        fs::write(d6.join("nox.toml"), "[lint]\nenable = true\n")
            .expect("write lint-only nox.toml");
        fs::write(d6.join("narra-fmt.toml"), "printWidth = 74\n").expect("write d6 narra-fmt.toml");

        // Lint-only sub/nox.toml falls through to ws/nox.toml `[fmt]` via workspace fallback
        fs::write(ws.join("nox.toml"), "[fmt]\nprintWidth = 88\n").expect("write ws nox.toml");
        fs::write(sub.join("nox.toml"), "[lint]\nenable = true\n").expect("write sub nox.toml");
        fs::write(sub.join("narra.toml"), "[package]\nname = \"subpkg\"\n")
            .expect("write sub narra.toml");

        let resolve_in = |dir: &std::path::Path| {
            nox_fmt::find_config_with_dir(dir.to_str().expect("utf8"), |_| None).expect("discover")
        };
        let (c1, _) = resolve_in(&d1);
        assert_eq!(c1.print_width, 60);
        assert_eq!(c1.package_name.as_deref(), Some("tier1"));
        assert_eq!(resolve_in(&d2).0.print_width, 62);
        assert_eq!(resolve_in(&d3).0.print_width, 64);
        assert_eq!(resolve_in(&d4).0.print_width, 66);
        assert_eq!(resolve_in(&d5).0.print_width, 68);
        assert_eq!(resolve_in(&d6).0.print_width, 74);

        let ws_str = nox_fmt::get_directory(ws.to_str().expect("utf8"), true);
        let (c_sub, c_sub_dir) =
            nox_fmt::find_config_with_dir(sub.to_str().expect("utf8"), |_| Some(ws_str.clone()))
                .expect("sub");
        assert_eq!(c_sub.print_width, 88);
        assert_eq!(c_sub.package_name.as_deref(), Some("subpkg"));
        assert_eq!(c_sub_dir.as_deref(), Some(ws_str.as_str()));

        let custom_sectioned = root.join("custom-unified.toml");
        fs::write(
            &custom_sectioned,
            "ignores = [\"out/**\"]\n[lint]\nenable = true\n[fmt]\ntabWidth = 4\n[fmt.sortImports]\nenable = true\norder = \"desc\"\n",
        )
        .expect("write custom unified");
        let loaded_sectioned =
            nox_fmt::load_fmt_config_file(&custom_sectioned).expect("load sectioned");
        assert_eq!(loaded_sectioned.tab_width, 4);
        assert!(loaded_sectioned.sort_imports.enable);
        assert_eq!(loaded_sectioned.sort_imports.order, SortOrder::Desc);
        assert_eq!(loaded_sectioned.ignores, vec!["out/**".to_owned()]);

        let custom_flat = root.join("custom-flat.toml");
        fs::write(
            &custom_flat,
            "tabWidth = 6\n[sortImports]\nenable = true\nnewlinesBetween = true\n",
        )
        .expect("write custom flat");
        let loaded_flat = nox_fmt::load_fmt_config_file(&custom_flat).expect("load flat");
        assert_eq!(loaded_flat.tab_width, 6);
        assert!(loaded_flat.sort_imports.enable);
        assert!(loaded_flat.sort_imports.newlines_between);

        let auto_dot_nox = nox_fmt::parse_fmt_config_auto(
            "[lint]\nenable = false\n[fmt]\nprintWidth = 76\n",
            ".nox.toml",
        )
        .expect("auto .nox.toml");
        assert_eq!(auto_dot_nox.print_width, 76);

        let auto_manifest = nox_fmt::parse_fmt_config_auto(
            "[package]\nname = \"app\"\n[fmt]\nprintWidth = 90\n",
            "narra.toml",
        )
        .expect("auto narra.toml");
        assert_eq!(auto_manifest.print_width, 90);
        assert_eq!(auto_manifest.package_name.as_deref(), Some("app"));

        let err_missing = nox_fmt::load_fmt_config_file(&root.join("missing.toml"))
            .expect_err("missing config file");
        assert!(err_missing.contains("failed to read"), "{err_missing}");
    }

    #[test]
    fn nox_fmt_ignore_directives_work_in_line_and_block_comments() {
        let input = "\
// nox-fmt-ignore
const   A   =   [  1,   2  ]

// nox-fmt-ignore-next-line
function   keep_next(  a: i32  ) {  return   a+1  }

/* nox-fmt-ignore */
const   B   =   [  3,   4  ]

/* nox-fmt-ignore-next-line */
const   C   =   1+2
const   D   =   1+2
";
        let formatted = nox_fmt::format_source(input, nox_fmt::create_default_config())
            .expect("format nox ignores");
        let want = "\
// nox-fmt-ignore
const   A   =   [  1,   2  ]

// nox-fmt-ignore-next-line
function   keep_next(  a: i32  ) {  return   a+1  }

/* nox-fmt-ignore */
const   B   =   [  3,   4  ]

/* nox-fmt-ignore-next-line */
const   C   =   1+2
const D = 1 + 2
";
        assert_eq!(formatted, want);
        assert_eq!(
            nox_fmt::format_source(&formatted, nox_fmt::create_default_config())
                .expect("idempotent"),
            want
        );
    }
}
