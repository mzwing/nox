//! Integration tests for the `nox` CLI subcommands

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{SystemTime, UNIX_EPOCH};

struct TempDir(PathBuf);

impl Drop for TempDir {
    fn drop(&mut self) {
        drop(fs::remove_dir_all(&self.0));
    }
}

fn temp_dir(name: &str) -> TempDir {
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_or(0, |d| d.as_nanos());
    let dir = std::env::temp_dir().join(format!("nox_cli_{name}_{}_{nanos}", std::process::id()));
    fs::create_dir_all(&dir).expect("create temp dir");
    TempDir(dir)
}

fn nox_cmd(cache_dir: &Path) -> Command {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_nox"));
    cmd.env("XDG_CACHE_HOME", cache_dir)
        .env("LOCALAPPDATA", cache_dir);
    cmd
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn fmt_subcommand_check_write_stdin_and_config() {
        use std::io::Write;

        let tmp = temp_dir("fmt_cli");
        let dir = &tmp.0;
        fs::write(dir.join("narra.toml"), "[package]\nname = \"app\"\n").expect("manifest");
        fs::write(dir.join("narra-fmt.toml"), "ignores = [\"ignored.nra\"]\n").expect("fmt config");
        let custom_cfg = dir.join("custom.toml");
        fs::write(&custom_cfg, "preset = \"mzwing\"\n").expect("custom config");

        let src = dir.join("src");
        fs::create_dir_all(&src).expect("create src");
        let file = src.join("main.nra");
        let unformatted = "import { z, a } from \"app/b\"\nimport { s } from \"std/string\"\nexport function run():int{return 0}\n";
        fs::write(&file, unformatted).expect("write unformatted");
        let ignored = dir.join("ignored.nra");
        fs::write(&ignored, "export function keep():int{return 1}\n").expect("write ignored");

        let bin = env!("CARGO_BIN_EXE_nox");

        // `--check` exits 1 when files need formatting
        let check_fail = Command::new(bin)
            .args(["fmt", "--check"])
            .arg(dir)
            .output()
            .expect("run fmt --check");
        assert_eq!(check_fail.status.code(), Some(1));
        let stdout = String::from_utf8_lossy(&check_fail.stdout);
        assert!(stdout.contains("main.nra"), "stdout: {stdout}");

        // `--write` formats in place and skips ignored files
        let write_ok = Command::new(bin)
            .args(["fmt", "--write", "-c"])
            .arg(&custom_cfg)
            .arg(&file)
            .output()
            .expect("run fmt --write");
        assert_eq!(write_ok.status.code(), Some(0));
        let updated = fs::read_to_string(&file).expect("read formatted");
        assert!(updated.contains("import { a, z } from \"app/b\""));
        assert!(
            updated.find("\"std/string\"").expect("std") < updated.find("\"app/b\"").expect("app")
        );
        assert_eq!(
            fs::read_to_string(&ignored).expect("read ignored"),
            "export function keep():int{return 1}\n"
        );

        // Re-running `--check` now exits 0
        let check_ok = Command::new(bin)
            .args(["fmt", "--check"])
            .arg(dir)
            .output()
            .expect("re-run fmt --check");
        assert_eq!(check_ok.status.code(), Some(0));

        // `--stdin` formats stdin to stdout
        let mut child = Command::new(bin)
            .args(["fmt", "--stdin"])
            .current_dir(dir)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .expect("spawn fmt --stdin");
        child
            .stdin
            .take()
            .expect("stdin")
            .write_all(b"export function f():int{return 1}\n")
            .expect("write stdin");
        let stdin_out = child.wait_with_output().expect("wait fmt --stdin");
        assert_eq!(stdin_out.status.code(), Some(0));
        assert_eq!(
            String::from_utf8_lossy(&stdin_out.stdout),
            "export function f(): int {\n  return 1\n}\n"
        );

        // Missing file exits 2
        let missing = Command::new(bin)
            .args(["fmt", "--check"])
            .arg(dir.join("missing.nra"))
            .output()
            .expect("run missing");
        assert_eq!(missing.status.code(), Some(2));
    }

    #[test]
    fn lint_subcommand_checks_fixes_json_config_and_exit_codes() {
        let tmp = temp_dir("lint_cli");
        let cache = temp_dir("lint_cache");
        let dir = &tmp.0;
        fs::write(dir.join("narra.toml"), "[package]\nname = \"app\"\n").expect("manifest");
        let src = dir.join("src");
        fs::create_dir_all(&src).expect("create src");

        let file = src.join("bad.nra");
        // Triggers `yoda` (error, SafeFix), `no-template-curly-in-string` (error, Suggestion), and `no-empty` (warn)
        let code = "export function check(x: int): int {\n  if (true) {}\n  const msg = \"hi ${x}\"\n  if (1 == x) {\n    return 1\n  }\n  return 0\n}\n";
        fs::write(&file, code).expect("write bad.nra");

        // Errors present -> exits 1; `--json` outputs machine-readable diagnostics + summary
        let json_out = nox_cmd(&cache.0)
            .args(["lint", "--json"])
            .arg(&file)
            .output()
            .expect("run lint --json");
        assert_eq!(json_out.status.code(), Some(1));
        let parsed: serde_json::Value =
            serde_json::from_slice(&json_out.stdout).expect("valid lint json");
        let diags = parsed["diagnostics"].as_array().expect("diagnostics array");
        assert!(diags.iter().any(|d| d["rule"] == "yoda"));
        assert!(
            diags
                .iter()
                .any(|d| d["rule"] == "no-template-curly-in-string")
        );
        assert!(diags.iter().any(|d| d["rule"] == "no-empty"));

        // `--quiet` hides warnings from diagnostics array while keeping errors
        let quiet_out = nox_cmd(&cache.0)
            .args(["lint", "--json", "--quiet"])
            .arg(&file)
            .output()
            .expect("run lint --quiet");
        assert_eq!(quiet_out.status.code(), Some(1));
        let quiet_parsed: serde_json::Value =
            serde_json::from_slice(&quiet_out.stdout).expect("valid quiet json");
        assert!(
            !quiet_parsed["diagnostics"]
                .as_array()
                .expect("diags")
                .iter()
                .any(|d| d["rule"] == "no-empty")
        );

        // `--fix` fixes `yoda` (SafeFix) cleanly, leaving `no-template-curly-in-string` (Suggestion)
        let fix_out = nox_cmd(&cache.0)
            .args(["lint", "--fix", &file.to_string_lossy()])
            .output()
            .expect("run lint --fix");
        assert_eq!(fix_out.status.code(), Some(1));
        let after_safe = fs::read_to_string(&file).expect("read after --fix");
        assert!(after_safe.contains("x == 1"), "yoda fixed: {after_safe}");
        assert!(
            after_safe.contains("\"hi ${x}\""),
            "suggestion skipped without --fix-suggestions: {after_safe}"
        );

        // `--fix-suggestions` fixes `no-template-curly-in-string`, leaving only warning `no-empty`
        let sug_out = nox_cmd(&cache.0)
            .args(["lint", "--fix-suggestions", &file.to_string_lossy()])
            .output()
            .expect("run lint --fix-suggestions");
        assert_eq!(sug_out.status.code(), Some(0));
        let after_sug = fs::read_to_string(&file).expect("read after --fix-suggestions");
        assert!(
            after_sug.contains("`hi ${x}`"),
            "template curly fixed: {after_sug}"
        );

        // `--max-warnings 0` turns remaining `no-empty` warning into exit code 1
        let max_warn = nox_cmd(&cache.0)
            .args(["lint", "--max-warnings", "0", &file.to_string_lossy()])
            .output()
            .expect("run lint --max-warnings 0");
        assert_eq!(max_warn.status.code(), Some(1));

        // `-c` with `preset = "none"` and `--no-type-aware` exits 0 even with `--max-warnings 0`
        let none_cfg = dir.join("none.toml");
        fs::write(&none_cfg, "preset = \"none\"\n").expect("write none.toml");
        let clean_out = nox_cmd(&cache.0)
            .args(["lint", "--no-type-aware", "--max-warnings", "0", "-c"])
            .arg(&none_cfg)
            .arg(&file)
            .output()
            .expect("run lint -c none.toml");
        assert_eq!(clean_out.status.code(), Some(0));

        // Missing file exits 2
        let missing = nox_cmd(&cache.0)
            .args(["lint"])
            .arg(dir.join("missing.nra"))
            .output()
            .expect("run lint missing");
        assert_eq!(missing.status.code(), Some(2));
    }

    #[test]
    fn nox_toml_directives_and_lsp_subcommand() {
        use std::io::{Read, Write};

        let cache = temp_dir("nox_toml_cache");
        let tmp = temp_dir("nox_toml");
        let root = &tmp.0;

        // `nox.toml` takes precedence over `narra-fmt.toml` and `narra-lint.toml` and lets `[fmt]`/`[lint]` ignore each other
        let sub_a = root.join("precedence");
        let src_a = sub_a.join("src");
        fs::create_dir_all(&src_a).expect("create precedence src dir");
        fs::write(sub_a.join("narra.toml"), "[package]\nname = \"app\"\n").expect("manifest");
        let nox_toml = sub_a.join("nox.toml");
        fs::write(
            &nox_toml,
            concat!(
                "ignores = [\"src/both_ignored.nra\"]\n",
                "[fmt]\n",
                "preset = \"mzwing\"\n",
                "ignores = [\"src/fmt_only_ignored.nra\"]\n",
                "[fmt.sortImports]\n",
                "enable = true\n",
                "[lint]\n",
                "ignores = [\"src/lint_only_ignored.nra\"]\n",
                "[lint.rules]\n",
                "yoda = \"error\"\n",
            ),
        )
        .expect("write nox.toml");
        fs::write(sub_a.join("narra-fmt.toml"), "preset = \"default\"\n")
            .expect("write fallback fmt");
        fs::write(sub_a.join("narra-lint.toml"), "[rules]\nyoda = \"off\"\n")
            .expect("write fallback lint");

        let main_a = src_a.join("main.nra");
        fs::write(
            &main_a,
            concat!(
                "import { z, a } from \"app/b\"\n",
                "import { s } from \"std/string\"\n",
                "// nox-fmt-ignore-next-line\n",
                "export function kept(a:int):int{return a+1}\n",
                "export function check(x: int): int {\n",
                "    // nox-ignore-next-line yoda\n",
                "    if (1 == x) { return 1 }\n",
                "    if (2 == x) { return 2 }\n",
                "    return kept(x)\n",
                "}\n",
            ),
        )
        .expect("write main.nra");
        fs::write(
            src_a.join("both_ignored.nra"),
            "export function bad(x:int):int{if(1==x){return 1}return 0}\n",
        )
        .expect("write both_ignored.nra");
        fs::write(
            src_a.join("fmt_only_ignored.nra"),
            "export function keep_fmt(x:int):int{if(1==x){return 1}return 0}\n",
        )
        .expect("write fmt_only_ignored.nra");
        let lint_only_a = src_a.join("lint_only_ignored.nra");
        fs::write(
            &lint_only_a,
            "export function skip_lint(x: int): int {\n  if (3 == x) {\n    return 1\n  }\n  return 0\n}\n",
        )
        .expect("write lint_only_ignored.nra");
        assert_eq!(
            nox_cmd(&cache.0)
                .args(["fmt", "--write", "-c"])
                .arg(&nox_toml)
                .arg(&lint_only_a)
                .output()
                .expect("fmt lint_only_ignored.nra")
                .status
                .code(),
            Some(0)
        );

        // `nox fmt --write -c nox.toml` ignores `[lint]` sections and respects `// nox-fmt-ignore-next-line`
        let fmt_write = nox_cmd(&cache.0)
            .args(["fmt", "--write", "-c"])
            .arg(&nox_toml)
            .arg(&main_a)
            .output()
            .expect("fmt -c nox.toml");
        assert_eq!(fmt_write.status.code(), Some(0));
        let formatted = fs::read_to_string(&main_a).expect("read formatted");
        assert!(
            formatted.contains("export function kept(a:int):int{return a+1}"),
            "got:\n{formatted}"
        );
        assert!(
            formatted.contains("import { a, z } from \"app/b\""),
            "got:\n{formatted}"
        );
        assert!(
            formatted.find("\"std/string\"").expect("std")
                < formatted.find("\"app/b\"").expect("app"),
            "got:\n{formatted}"
        );

        // Discovery honors `nox.toml` ignores without passing `-c`
        let fmt_check = nox_cmd(&cache.0)
            .args(["fmt", "--check"])
            .arg(&sub_a)
            .output()
            .expect("fmt --check dir");
        assert_eq!(
            fmt_check.status.code(),
            Some(0),
            "stdout: {}, stderr: {}",
            String::from_utf8_lossy(&fmt_check.stdout),
            String::from_utf8_lossy(&fmt_check.stderr)
        );

        // Directory lint honors `nox.toml` scoping: top-level and `[lint]` ignores skip files while `[fmt]`-only ignores remain linted
        let lint_dir = nox_cmd(&cache.0)
            .args(["lint", "--json"])
            .arg(&sub_a)
            .output()
            .expect("lint dir nox.toml");
        assert_eq!(
            lint_dir.status.code(),
            Some(1),
            "stdout: {}, stderr: {}",
            String::from_utf8_lossy(&lint_dir.stdout),
            String::from_utf8_lossy(&lint_dir.stderr)
        );
        let lint_dir_stdout = String::from_utf8_lossy(&lint_dir.stdout);
        assert!(
            lint_dir_stdout.contains("main.nra"),
            "stdout: {lint_dir_stdout}"
        );
        assert!(
            lint_dir_stdout.contains("fmt_only_ignored.nra"),
            "expected [fmt] ignores not to suppress lint: {lint_dir_stdout}"
        );
        assert!(
            !lint_dir_stdout.contains("both_ignored.nra")
                && !lint_dir_stdout.contains("lint_only_ignored.nra"),
            "expected top-level and [lint] ignores to skip files: {lint_dir_stdout}"
        );

        // `nox lint --json -c nox.toml` ignores `[fmt]` sections and honors `// nox-ignore-next-line`
        let lint_explicit = nox_cmd(&cache.0)
            .args(["lint", "--json", "-c"])
            .arg(&nox_toml)
            .arg(&main_a)
            .output()
            .expect("lint -c nox.toml");
        assert_eq!(
            lint_explicit.status.code(),
            Some(1),
            "stdout: {}, stderr: {}",
            String::from_utf8_lossy(&lint_explicit.stdout),
            String::from_utf8_lossy(&lint_explicit.stderr)
        );
        let lint_stdout = String::from_utf8_lossy(&lint_explicit.stdout);
        assert_eq!(
            lint_stdout.matches("\"rule\":\"yoda\"").count(),
            1,
            "expected exactly 1 yoda lint (1 suppressed by nox-ignore-next-line): {lint_stdout}"
        );

        // `.nox.toml` precedes legacy `narra-lint.toml` and `narra-fmt.toml`
        let sub_b = root.join("dot_nox");
        let src_b = sub_b.join("src");
        fs::create_dir_all(&src_b).expect("create dot_nox src dir");
        fs::write(sub_b.join("narra.toml"), "[package]\nname = \"dot_app\"\n").expect("manifest");
        fs::write(
            sub_b.join(".nox.toml"),
            "[fmt]\nignores = [\"skip.nra\"]\n[lint.rules]\nyoda = \"error\"\n",
        )
        .expect("write .nox.toml");
        fs::write(sub_b.join("narra-fmt.toml"), "ignores = [\"check.nra\"]\n")
            .expect("write fallback fmt");
        fs::write(sub_b.join("narra-lint.toml"), "[rules]\nyoda = \"off\"\n")
            .expect("write fallback lint");
        fs::write(
            src_b.join("skip.nra"),
            "export function s():int{return 0}\n",
        )
        .expect("write skip.nra");
        let dot_main = src_b.join("check.nra");
        fs::write(
            &dot_main,
            "export function f(x: int): int { if (1 == x) { return 1 }\nreturn 0 }\n",
        )
        .expect("write check.nra");
        let dot_fmt = nox_cmd(&cache.0)
            .args(["fmt", "--check"])
            .arg(&sub_b)
            .output()
            .expect("fmt .nox.toml");
        assert_eq!(dot_fmt.status.code(), Some(1));
        let dot_fmt_stdout = String::from_utf8_lossy(&dot_fmt.stdout);
        assert!(
            dot_fmt_stdout.contains("check.nra"),
            "stdout: {dot_fmt_stdout}"
        );
        assert!(
            !dot_fmt_stdout.contains("skip.nra"),
            "stdout: {dot_fmt_stdout}"
        );
        let dot_lint = nox_cmd(&cache.0)
            .args(["lint", "--json"])
            .arg(&dot_main)
            .output()
            .expect("lint .nox.toml");
        assert_eq!(
            dot_lint.status.code(),
            Some(1),
            "stdout: {}, stderr: {}",
            String::from_utf8_lossy(&dot_lint.stdout),
            String::from_utf8_lossy(&dot_lint.stderr)
        );
        assert!(String::from_utf8_lossy(&dot_lint.stdout).contains("\"rule\":\"yoda\""));

        // Usage string lists `nox lsp [--serial] [--full] [--trace]`
        let usage = nox_cmd(&cache.0)
            .arg("--bogus")
            .output()
            .expect("usage check");
        assert_eq!(usage.status.code(), Some(2));
        let usage_err = String::from_utf8_lossy(&usage.stderr);
        assert!(
            usage_err.contains("nox lsp [--serial] [--full] [--trace]"),
            "stderr: {usage_err}"
        );

        // `nox lsp --serial` initializes over stdio and shuts down cleanly
        let mut lsp = nox_cmd(&cache.0)
            .args(["lsp", "--serial"])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .expect("spawn nox lsp --serial");
        let init_msg = "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{\"capabilities\":{}}}";
        let initialized_msg = "{\"jsonrpc\":\"2.0\",\"method\":\"initialized\",\"params\":{}}";
        let shutdown_msg = "{\"jsonrpc\":\"2.0\",\"id\":2,\"method\":\"shutdown\",\"params\":null}";
        let exit_msg = "{\"jsonrpc\":\"2.0\",\"method\":\"exit\",\"params\":null}";
        let mut stdin = lsp.stdin.take().expect("stdin");
        for msg in [init_msg, initialized_msg, shutdown_msg, exit_msg] {
            write!(stdin, "Content-Length: {}\r\n\r\n{}", msg.len(), msg).expect("write rpc");
        }
        drop(stdin);
        let mut stdout = lsp.stdout.take().expect("stdout");
        let mut raw = String::new();
        stdout.read_to_string(&mut raw).expect("read rpc");
        let status = lsp.wait().expect("wait nox lsp");
        assert_eq!(status.code(), Some(0));
        assert!(raw.contains("\"name\":\"nox\""), "stdout: {raw}");
    }

    #[cfg(unix)]
    #[test]
    fn walks_symlink_cycles_and_writes_atomically() {
        use std::os::unix::fs::{PermissionsExt, symlink};

        let cache = temp_dir("symlink_atomic_cache");
        let tmp = temp_dir("symlink_atomic");
        let root = &tmp.0;
        let pkg = root.join("pkg");
        let src = pkg.join("src");
        fs::create_dir_all(&src).expect("create src");
        fs::write(pkg.join("narra.toml"), "[package]\nname = \"app\"\n").expect("manifest");

        // Regular file keeps custom permissions across atomic write
        let main = src.join("main.nra");
        fs::write(&main, "export function main():int{return 0}\n").expect("write main");
        fs::set_permissions(&main, fs::Permissions::from_mode(0o750)).expect("chmod 0750");

        // Directory symlink cycle back to parent must terminate cleanly in both fmt and lint
        symlink("..", src.join("loop")).expect("symlink cycle");

        let fmt_write = nox_cmd(&cache.0)
            .args(["fmt", "--write"])
            .arg(&pkg)
            .output()
            .expect("fmt --write with symlink cycle");
        assert_eq!(
            fmt_write.status.code(),
            Some(0),
            "stderr: {}",
            String::from_utf8_lossy(&fmt_write.stderr)
        );
        let main_perms = fs::metadata(&main).expect("main meta").permissions().mode() & 0o777;
        assert_eq!(main_perms, 0o750);

        // Symlink file writes through to its target without replacing the symlink
        let link_dir = root.join("links");
        fs::create_dir_all(&link_dir).expect("create links dir");
        let target = link_dir.join("target_file.nra");
        fs::write(&target, "export function t():int{return 1}\n").expect("write target");
        let linked_file = link_dir.join("linked.nra");
        symlink(&target, &linked_file).expect("symlink file");
        let fmt_link = nox_cmd(&cache.0)
            .args(["fmt", "--write"])
            .arg(&linked_file)
            .output()
            .expect("fmt --write symlink");
        assert_eq!(fmt_link.status.code(), Some(0));
        assert!(
            fs::symlink_metadata(&linked_file)
                .expect("symlink meta")
                .file_type()
                .is_symlink()
        );
        assert!(
            fs::read_to_string(&target)
                .expect("read target")
                .contains("export function t(): int")
        );

        let fmt_check = nox_cmd(&cache.0)
            .args(["fmt", "--check"])
            .arg(&pkg)
            .output()
            .expect("fmt --check with symlink cycle");
        assert_eq!(fmt_check.status.code(), Some(0));

        let lint_out = nox_cmd(&cache.0)
            .args(["lint", "--json"])
            .arg(&pkg)
            .output()
            .expect("lint with symlink cycle");
        assert_eq!(
            lint_out.status.code(),
            Some(0),
            "stdout: {}, stderr: {}",
            String::from_utf8_lossy(&lint_out.stdout),
            String::from_utf8_lossy(&lint_out.stderr)
        );
    }
}
