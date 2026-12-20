use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::sync::Arc;
use std::{fs, io};

use nox_db::project::{self, LoadError};
use nox_db::{AnalysisHost, DbConfig, LintConfigOverride, uri};
use nox_fmt::FmtConfig;
use nox_lint::{FixFilter, LintConfig, LintDiagnostic, Severity};
use rustc_hash::FxHashMap;
use serde_json::{Value, json};

use crate::formatting;
use crate::server::{self, RunOptions};

const MAX_FMT_STDIN_BYTES: usize = 64 * 1024 * 1024;

const LSP_USAGE: &str = "usage: nox [--lsp] [--serial] [--full] [--trace]\n       nox lsp [--serial] [--full] [--trace]\n       nox lint [options] [paths...]\n       nox fmt [options] [paths...]";
const LINT_USAGE: &str = "usage: nox lint [--fix] [--fix-suggestions] [--fix-dangerously] [--json] [-c <config>] [--quiet] [--max-warnings <N>] [--no-type-aware] [paths...]";
const FMT_USAGE: &str = "usage: nox fmt [--check] [--write] [--stdin] [-c <config>] [paths...]";

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct LintCliOptions {
    pub(crate) fix_filter: FixFilter,
    pub(crate) json: bool,
    pub(crate) config_path: Option<PathBuf>,
    pub(crate) quiet: bool,
    pub(crate) max_warnings: Option<usize>,
    pub(crate) no_type_aware: bool,
    pub(crate) paths: Vec<PathBuf>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum FmtAction {
    Write,
    Check,
    Stdin,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct FmtCliOptions {
    pub(crate) action: FmtAction,
    pub(crate) config_path: Option<PathBuf>,
    pub(crate) paths: Vec<PathBuf>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum CommandMode {
    Lsp(RunOptions),
    Lint(LintCliOptions),
    Fmt(FmtCliOptions),
    Help(&'static str),
    UsageError(String),
}

pub(crate) fn run_from_env() -> ExitCode {
    match parse_args(std::env::args().skip(1)) {
        CommandMode::Lsp(options) => {
            let code = server::run(options);
            ExitCode::from(u8::try_from(code).unwrap_or(1))
        }
        CommandMode::Help(text) => {
            println!("{text}");
            ExitCode::SUCCESS
        }
        CommandMode::UsageError(msg) => {
            eprintln!("{msg}");
            ExitCode::from(2)
        }
        CommandMode::Fmt(opts) => run_fmt(opts),
        CommandMode::Lint(ref opts) => run_lint(opts),
    }
}

struct LintCliItem {
    display_path: String,
    diag: LintDiagnostic,
}

fn run_lint(opts: &LintCliOptions) -> ExitCode {
    let explicit_config = match opts.config_path.as_deref() {
        Some(path) => match load_cli_lint_config(path, opts) {
            Ok(loaded) => Some(loaded),
            Err(err) => {
                eprintln!("{err}");
                return ExitCode::from(2);
            }
        },
        None => None,
    };

    let roots = if opts.paths.is_empty() {
        vec![PathBuf::from(".")]
    } else {
        opts.paths.clone()
    };
    let files = match nox_config::fs::walk_nra_files(&roots) {
        Ok(files) => files,
        Err(err) => {
            eprintln!("{err}");
            return ExitCode::from(2);
        }
    };

    let mut host = AnalysisHost::with_config(DbConfig::default());
    if opts.no_type_aware {
        host.set_lint_override(LintConfigOverride {
            type_aware: Some(false),
            ..LintConfigOverride::default()
        });
    }
    let mut all_items: Vec<LintCliItem> = Vec::new();
    let mut total_errors = 0_usize;
    let mut total_warnings = 0_usize;
    let mut total_fixed = 0_usize;
    let file_count = files.len();

    let lint_res = if explicit_config.is_none() && matches!(opts.fix_filter, FixFilter::None) {
        run_lint_batched(
            &mut host,
            &files,
            opts,
            &mut all_items,
            &mut total_errors,
            &mut total_warnings,
        )
    } else {
        run_lint_per_file(
            &mut host,
            &files,
            explicit_config.as_ref(),
            opts,
            &mut all_items,
            &mut total_errors,
            &mut total_warnings,
            &mut total_fixed,
        )
    };
    if let Err(err) = lint_res {
        eprintln!("{err}");
        return ExitCode::from(2);
    }

    if opts.json {
        print_lint_json(
            &all_items,
            file_count,
            total_errors,
            total_warnings,
            total_fixed,
            opts.quiet,
        );
    } else {
        print_lint_human(
            &all_items,
            total_errors,
            total_warnings,
            total_fixed,
            opts.quiet,
        );
    }

    let exceeded_warnings = opts
        .max_warnings
        .is_some_and(|limit| total_warnings > limit);
    if total_errors > 0 || exceeded_warnings {
        ExitCode::from(1)
    } else {
        ExitCode::SUCCESS
    }
}

fn record_lint_diags(
    path: &Path,
    diags: &[LintDiagnostic],
    all_items: &mut Vec<LintCliItem>,
    total_errors: &mut usize,
    total_warnings: &mut usize,
) {
    let display_path = path.display().to_string();
    for diag in diags {
        match diag.severity {
            Severity::Error => *total_errors += 1,
            Severity::Warn => *total_warnings += 1,
            Severity::Off => continue,
        }
        all_items.push(LintCliItem {
            display_path: display_path.clone(),
            diag: diag.clone(),
        });
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "runs lint and optional autofixes over one resolved target file"
)]
fn lint_single_file(
    host: &mut AnalysisHost,
    path: &Path,
    abs: &Path,
    abs_str: &str,
    pkg_dir: Option<&str>,
    explicit_config: Option<&(LintConfig, Option<PathBuf>)>,
    opts: &LintCliOptions,
    all_items: &mut Vec<LintCliItem>,
    total_errors: &mut usize,
    total_warnings: &mut usize,
    total_fixed: &mut usize,
) -> Result<(), String> {
    let (config, config_dir) = if let Some((cfg, dir)) = explicit_config {
        (cfg.clone(), dir.clone())
    } else {
        let mut loaded = nox_lint::discover_lint_config(abs)?;
        apply_cli_lint_overrides(&mut loaded.config, opts);
        (loaded.config, loaded.config_dir)
    };

    let rel_path = relative_lint_path(abs, config_dir.as_deref(), pkg_dir.map(Path::new), path);
    if !config.enable || config.is_ignored(&rel_path) {
        return Ok(());
    }

    let diags = lint_and_maybe_fix_file(
        host,
        path,
        abs_str,
        &rel_path,
        pkg_dir,
        &config,
        opts.fix_filter,
        total_fixed,
    )?;
    record_lint_diags(path, &diags, all_items, total_errors, total_warnings);
    Ok(())
}

fn canonical_target_path(path: &Path) -> (PathBuf, String) {
    let resolved = fs::canonicalize(path).unwrap_or_else(|_| path.to_path_buf());
    let abs_str = uri::clean_windows_path(&resolved.to_string_lossy());
    let abs = if cfg!(windows) {
        PathBuf::from(&abs_str)
    } else {
        resolved
    };
    (abs, abs_str)
}

#[expect(
    clippy::too_many_arguments,
    reason = "runs per-file lint and optional autofix passes preserving CLI tallies"
)]
fn run_lint_per_file(
    host: &mut AnalysisHost,
    files: &[PathBuf],
    explicit_config: Option<&(LintConfig, Option<PathBuf>)>,
    opts: &LintCliOptions,
    all_items: &mut Vec<LintCliItem>,
    total_errors: &mut usize,
    total_warnings: &mut usize,
    total_fixed: &mut usize,
) -> Result<(), String> {
    for path in files {
        let (abs, abs_str) = canonical_target_path(path);
        let pkg_dir = project::find_package_directory(&abs_str);
        lint_single_file(
            host,
            path,
            &abs,
            &abs_str,
            pkg_dir.as_deref(),
            explicit_config,
            opts,
            all_items,
            total_errors,
            total_warnings,
            total_fixed,
        )?;
    }
    Ok(())
}

struct BatchedTarget<'a> {
    path: &'a Path,
    abs: PathBuf,
    abs_str: String,
    pkg_dir: Option<String>,
}

fn run_lint_batched(
    host: &mut AnalysisHost,
    files: &[PathBuf],
    opts: &LintCliOptions,
    all_items: &mut Vec<LintCliItem>,
    total_errors: &mut usize,
    total_warnings: &mut usize,
) -> Result<(), String> {
    let mut pkg_configs: FxHashMap<String, (LintConfig, Option<PathBuf>)> = FxHashMap::default();
    let mut active_pkgs = BTreeSet::new();
    let mut targets = Vec::with_capacity(files.len());

    for path in files {
        let (abs, abs_str) = canonical_target_path(path);
        let pkg_dir = project::find_package_directory(&abs_str);
        if let Some(dir) = &pkg_dir {
            if !pkg_configs.contains_key(dir) {
                let mut loaded = nox_lint::discover_lint_config(Path::new(dir))?;
                apply_cli_lint_overrides(&mut loaded.config, opts);
                pkg_configs.insert(dir.clone(), (loaded.config, loaded.config_dir));
            }
            let (config, config_dir) = &pkg_configs[dir];
            let rel_path =
                relative_lint_path(&abs, config_dir.as_deref(), Some(Path::new(dir)), path);
            if !config.enable || config.is_ignored(&rel_path) {
                continue;
            }
            active_pkgs.insert(dir.clone());
        }
        targets.push(BatchedTarget {
            path,
            abs,
            abs_str,
            pkg_dir,
        });
    }

    let mut pkg_modules: FxHashMap<String, FxHashMap<String, Arc<[LintDiagnostic]>>> =
        FxHashMap::default();
    {
        let snap = host.snapshot();
        for pkg_dir in active_pkgs {
            let pkg_lints = snap
                .lint_package(&pkg_dir)
                .map_err(|_| "analysis cancelled".to_owned())?
                .map_err(|errors| format_load_errors(&errors))?;
            let mut by_source = FxHashMap::default();
            if pkg_lints.config.enable {
                for module in &pkg_lints.modules {
                    by_source.insert(module.source.clone(), Arc::clone(&module.diagnostics));
                }
            }
            pkg_modules.insert(pkg_dir, by_source);
        }
    }

    let mut standalone_fixed = 0_usize;
    for target in targets {
        if let Some(pkg_dir) = target.pkg_dir {
            let Some(diags) = pkg_modules
                .get(&pkg_dir)
                .and_then(|by_source| by_source.get(&target.abs_str))
            else {
                return Err(format!("{}: module not found in package", target.abs_str));
            };
            record_lint_diags(target.path, diags, all_items, total_errors, total_warnings);
        } else {
            lint_single_file(
                host,
                target.path,
                &target.abs,
                &target.abs_str,
                None,
                None,
                opts,
                all_items,
                total_errors,
                total_warnings,
                &mut standalone_fixed,
            )?;
        }
    }

    Ok(())
}

fn load_cli_lint_config(
    path: &Path,
    opts: &LintCliOptions,
) -> Result<(LintConfig, Option<PathBuf>), String> {
    let mut config = nox_lint::load_lint_config_file(path)?;
    apply_cli_lint_overrides(&mut config, opts);
    Ok((config, formatting::canonical_parent(path)))
}

const fn apply_cli_lint_overrides(config: &mut LintConfig, opts: &LintCliOptions) {
    if opts.no_type_aware {
        config.type_aware = false;
    }
    if !matches!(opts.fix_filter, FixFilter::None) {
        config.fix_kind = opts.fix_filter;
    }
}

fn relative_lint_path(
    abs_path: &Path,
    config_dir: Option<&Path>,
    pkg_dir: Option<&Path>,
    fallback: &Path,
) -> String {
    let stripped = config_dir
        .and_then(|dir| abs_path.strip_prefix(dir).ok())
        .or_else(|| pkg_dir.and_then(|dir| abs_path.strip_prefix(dir).ok()))
        .unwrap_or(fallback);
    stripped.to_string_lossy().replace('\\', "/")
}

#[expect(
    clippy::too_many_arguments,
    reason = "runs lint and optional in-place autofix passes over one resolved target"
)]
fn lint_and_maybe_fix_file(
    host: &mut AnalysisHost,
    disk_path: &Path,
    abs_str: &str,
    rel_path: &str,
    pkg_dir: Option<&str>,
    config: &LintConfig,
    fix_filter: FixFilter,
    total_fixed: &mut usize,
) -> Result<Vec<LintDiagnostic>, String> {
    if matches!(fix_filter, FixFilter::None) {
        return lint_single_snapshot(host, abs_str, rel_path, pkg_dir, config);
    }

    let original =
        fs::read_to_string(disk_path).map_err(|err| format!("{}: {err}", disk_path.display()))?;
    let uri = uri::path_to_uri(abs_str);
    let mut next_version = 1_i32;
    let mut last_error: Option<String> = None;

    let (updated, applied) =
        nox_lint::apply_convergent_fixes(&original, fix_filter, 10, |candidate| {
            if last_error.is_some() {
                return Vec::new();
            }
            host.open_document(uri.clone(), next_version, candidate.to_owned());
            next_version += 1;
            match lint_single_snapshot(host, abs_str, rel_path, pkg_dir, config) {
                Ok(diags) => diags,
                Err(err) => {
                    last_error = Some(err);
                    Vec::new()
                }
            }
        });
    if let Some(err) = last_error {
        host.close_document(&uri);
        return Err(err);
    }
    if applied > 0 && updated != original {
        *total_fixed += applied;
        nox_config::fs::atomic_write_file(disk_path, updated.as_bytes())
            .map_err(|err| format!("{}: {err}", disk_path.display()))?;
        host.open_document(uri.clone(), next_version, updated);
        let final_diags = lint_single_snapshot(host, abs_str, rel_path, pkg_dir, config);
        host.close_document(&uri);
        return final_diags;
    }
    host.close_document(&uri);
    lint_single_snapshot(host, abs_str, rel_path, pkg_dir, config)
}

fn lint_single_snapshot(
    host: &mut AnalysisHost,
    abs_str: &str,
    rel_path: &str,
    pkg_dir: Option<&str>,
    config: &LintConfig,
) -> Result<Vec<LintDiagnostic>, String> {
    let snap = host.snapshot();
    let load_target = pkg_dir.unwrap_or(abs_str);
    let (package, program) = if config.type_aware {
        let program = snap
            .program_for_package(load_target)
            .map_err(|_| "analysis cancelled".to_owned())?
            .map_err(|errors| format_load_errors(&errors))?;
        (Arc::clone(&program.package), Some(program))
    } else {
        let package = snap
            .load_package(load_target)
            .map_err(|_| "analysis cancelled".to_owned())?
            .map_err(|errors| format_load_errors(&errors))?;
        (package, None)
    };
    let Some(module) = package
        .modules
        .iter()
        .find(|m| !m.path.starts_with("std/") && m.source == abs_str)
    else {
        return Err(format!("{abs_str}: module not found in package"));
    };
    Ok(program.map_or_else(
        || nox_lint::lint_file(&module.parsed, rel_path, config),
        |program| nox_lint::lint_module(&program.checker, &program.effects, module, config),
    ))
}

fn format_load_errors(errors: &[LoadError]) -> String {
    errors
        .iter()
        .map(|err| {
            format!(
                "{}:{}:{}: {}: {}",
                err.file, err.line, err.column, err.code, err.message
            )
        })
        .collect::<Vec<_>>()
        .join("\n")
}

fn print_lint_json(
    items: &[LintCliItem],
    files: usize,
    errors: usize,
    warnings: usize,
    fixed: usize,
    quiet: bool,
) {
    let diagnostics: Vec<Value> = items
        .iter()
        .filter(|item| !quiet || item.diag.severity == Severity::Error)
        .map(|item| {
            json!({
                "file": item.display_path,
                "rule": item.diag.rule.as_str(),
                "category": item.diag.category.as_str(),
                "severity": item.diag.severity.as_str(),
                "range": {
                    "start": [item.diag.pos.line, item.diag.pos.column],
                    "end": [item.diag.end.line, item.diag.end.column],
                },
                "message": item.diag.message,
                "hint": item.diag.hint,
                "unnecessary": item.diag.unnecessary,
                "fixable": item.diag.fix.is_some(),
            })
        })
        .collect();
    let payload = json!({
        "diagnostics": diagnostics,
        "summary": {
            "files": files,
            "errors": errors,
            "warnings": warnings,
            "fixed": fixed,
        },
    });
    println!("{payload}");
}

fn print_lint_human(
    items: &[LintCliItem],
    errors: usize,
    warnings: usize,
    fixed: usize,
    quiet: bool,
) {
    for item in items {
        if quiet && item.diag.severity != Severity::Error {
            continue;
        }
        let sev = match item.diag.severity {
            Severity::Error => "error",
            Severity::Warn => "warning",
            Severity::Off => continue,
        };
        println!(
            "{}:{}:{}: {sev}[{}]: {}",
            item.display_path,
            item.diag.pos.line,
            item.diag.pos.column,
            item.diag.rule,
            item.diag.message
        );
        if let Some(hint) = &item.diag.hint {
            println!("  help: {hint}");
        }
    }
    let printed_warnings = if quiet { 0 } else { warnings };
    if errors > 0 || printed_warnings > 0 || fixed > 0 {
        if fixed > 0 {
            println!("{errors} error(s), {warnings} warning(s), {fixed} fixed");
        } else {
            println!("{errors} error(s), {warnings} warning(s)");
        }
    }
}

fn read_capped(reader: impl io::Read, max_bytes: usize, label: &str) -> Result<String, String> {
    use std::io::Read;

    let mut buf = Vec::new();
    reader
        .take(max_bytes as u64 + 1)
        .read_to_end(&mut buf)
        .map_err(|err| format!("{label}: {err}"))?;
    if buf.len() > max_bytes {
        return Err(format!(
            "{label}: input exceeds maximum size of {max_bytes} bytes"
        ));
    }
    String::from_utf8(buf).map_err(|err| format!("{label}: {err}"))
}

fn run_fmt(opts: FmtCliOptions) -> ExitCode {
    let explicit_config = match opts.config_path.as_deref() {
        Some(path) => match formatting::load_fmt_config_file(path) {
            Ok(loaded) => Some(loaded),
            Err(err) => {
                eprintln!("{err}");
                return ExitCode::from(2);
            }
        },
        None => None,
    };

    if opts.action == FmtAction::Stdin {
        let input = match read_capped(io::stdin(), MAX_FMT_STDIN_BYTES, "stdin") {
            Ok(input) => input,
            Err(err) => {
                eprintln!("{err}");
                return ExitCode::from(2);
            }
        };
        let config: FmtConfig = match explicit_config {
            Some((cfg, _)) => cfg,
            None => match formatting::discover_fmt_config(".") {
                Ok((cfg, _)) => cfg,
                Err(err) => {
                    eprintln!("{err}");
                    return ExitCode::from(2);
                }
            },
        };
        return match nox_fmt::format_source(&input, config) {
            Ok(formatted) => {
                use std::io::Write;

                if let Err(err) = io::stdout().write_all(formatted.as_bytes()) {
                    eprintln!("stdout: {err}");
                    return ExitCode::from(2);
                }
                ExitCode::SUCCESS
            }
            Err(err) => {
                eprintln!("{err}");
                ExitCode::from(2)
            }
        };
    }

    let roots = if opts.paths.is_empty() {
        vec![PathBuf::from(".")]
    } else {
        opts.paths
    };
    let files = match nox_config::fs::walk_nra_files(&roots) {
        Ok(files) => files,
        Err(err) => {
            eprintln!("{err}");
            return ExitCode::from(2);
        }
    };

    let mut needs_format = false;
    for path in files {
        let (_, abs_str) = canonical_target_path(&path);
        let (config, config_dir) = match &explicit_config {
            Some((cfg, dir)) => (cfg.clone(), dir.clone()),
            None => match formatting::discover_fmt_config(&abs_str) {
                Ok(loaded) => loaded,
                Err(err) => {
                    eprintln!("{err}");
                    return ExitCode::from(2);
                }
            },
        };
        if config.is_ignored_in(&abs_str, config_dir.as_deref()) {
            continue;
        }
        let text = match fs::read_to_string(&path) {
            Ok(text) => text,
            Err(err) => {
                eprintln!("{}: {err}", path.display());
                return ExitCode::from(2);
            }
        };
        let formatted = match nox_fmt::format_source(&text, config) {
            Ok(formatted) => formatted,
            Err(err) => {
                eprintln!("{}:{err}", path.display());
                return ExitCode::from(2);
            }
        };
        if formatted != text {
            if opts.action == FmtAction::Check {
                println!("{}", path.display());
                needs_format = true;
            } else if let Err(err) = nox_config::fs::atomic_write_file(&path, formatted.as_bytes())
            {
                eprintln!("{}: {err}", path.display());
                return ExitCode::from(2);
            }
        }
    }

    if opts.action == FmtAction::Check && needs_format {
        ExitCode::from(1)
    } else {
        ExitCode::SUCCESS
    }
}

pub(crate) fn parse_args<I: IntoIterator<Item = String>>(args: I) -> CommandMode {
    let mut iter = args.into_iter().peekable();
    match iter.peek().map(String::as_str) {
        Some("lsp") => {
            iter.next();
            parse_lsp_args(iter)
        }
        Some("lint") => {
            iter.next();
            parse_lint_args(iter)
        }
        Some("fmt") => {
            iter.next();
            parse_fmt_args(iter)
        }
        Some("--help" | "-h") => CommandMode::Help(LSP_USAGE),
        _ => parse_lsp_args(iter),
    }
}

fn parse_lsp_args<I: Iterator<Item = String>>(args: I) -> CommandMode {
    let mut options = RunOptions {
        serial: false,
        full_check: false,
        trace: false,
    };
    for arg in args {
        match arg.as_str() {
            "--lsp" => {}
            "--serial" => options.serial = true,
            "--full" => options.full_check = true,
            "--trace" => options.trace = true,
            "--help" | "-h" => return CommandMode::Help(LSP_USAGE),
            _ => return CommandMode::UsageError(LSP_USAGE.to_owned()),
        }
    }
    CommandMode::Lsp(options)
}

fn parse_lint_args<I: Iterator<Item = String>>(mut args: I) -> CommandMode {
    let mut fix = false;
    let mut fix_suggestions = false;
    let mut fix_dangerously = false;
    let mut json = false;
    let mut config_path = None;
    let mut quiet = false;
    let mut max_warnings = None;
    let mut no_type_aware = false;
    let mut paths = Vec::new();
    let mut positional_only = false;

    while let Some(arg) = args.next() {
        if positional_only {
            paths.push(PathBuf::from(arg));
            continue;
        }
        if arg == "--" {
            positional_only = true;
            continue;
        }
        if let Some(val) = arg.strip_prefix("--config=") {
            config_path = Some(PathBuf::from(val));
            continue;
        }
        if let Some(val) = arg.strip_prefix("--max-warnings=") {
            match val.parse::<usize>() {
                Ok(limit) => max_warnings = Some(limit),
                Err(_) => return CommandMode::UsageError(format!("invalid --max-warnings: {val}")),
            }
            continue;
        }
        match arg.as_str() {
            "--help" | "-h" => return CommandMode::Help(LINT_USAGE),
            "--fix" => fix = true,
            "--fix-suggestions" => fix_suggestions = true,
            "--fix-dangerously" => fix_dangerously = true,
            "--json" => json = true,
            "--quiet" => quiet = true,
            "--no-type-aware" => no_type_aware = true,
            "-c" | "--config" => {
                let Some(path) = args.next() else {
                    return CommandMode::UsageError(format!(
                        "missing path after {arg}\n{LINT_USAGE}"
                    ));
                };
                config_path = Some(PathBuf::from(path));
            }
            "--max-warnings" => {
                let Some(val) = args.next() else {
                    return CommandMode::UsageError(format!(
                        "missing count after --max-warnings\n{LINT_USAGE}"
                    ));
                };
                match val.parse::<usize>() {
                    Ok(limit) => max_warnings = Some(limit),
                    Err(_) => {
                        return CommandMode::UsageError(format!("invalid --max-warnings: {val}"));
                    }
                }
            }
            _ if arg.starts_with('-') => {
                return CommandMode::UsageError(format!(
                    "unknown lint option: {arg}\n{LINT_USAGE}"
                ));
            }
            _ => paths.push(PathBuf::from(arg)),
        }
    }
    CommandMode::Lint(LintCliOptions {
        fix_filter: FixFilter::from_cli_flags(fix, fix_suggestions, fix_dangerously),
        json,
        config_path,
        quiet,
        max_warnings,
        no_type_aware,
        paths,
    })
}

fn parse_fmt_args<I: Iterator<Item = String>>(mut args: I) -> CommandMode {
    let mut check = false;
    let mut write = false;
    let mut stdin = false;
    let mut config_path = None;
    let mut paths = Vec::new();
    let mut positional_only = false;

    while let Some(arg) = args.next() {
        if positional_only {
            paths.push(PathBuf::from(arg));
            continue;
        }
        if arg == "--" {
            positional_only = true;
            continue;
        }
        if let Some(val) = arg.strip_prefix("--config=") {
            config_path = Some(PathBuf::from(val));
            continue;
        }
        match arg.as_str() {
            "--help" | "-h" => return CommandMode::Help(FMT_USAGE),
            "--check" => check = true,
            "--write" => write = true,
            "--stdin" => stdin = true,
            "-c" | "--config" => {
                let Some(path) = args.next() else {
                    return CommandMode::UsageError(format!(
                        "missing path after {arg}\n{FMT_USAGE}"
                    ));
                };
                config_path = Some(PathBuf::from(path));
            }
            _ if arg.starts_with('-') => {
                return CommandMode::UsageError(format!("unknown fmt option: {arg}\n{FMT_USAGE}"));
            }
            _ => paths.push(PathBuf::from(arg)),
        }
    }

    if stdin && (check || write || !paths.is_empty()) {
        return CommandMode::UsageError(format!(
            "--stdin cannot be combined with --check, --write, or file paths\n{FMT_USAGE}"
        ));
    }
    if check && write {
        return CommandMode::UsageError(format!(
            "--check and --write cannot be combined\n{FMT_USAGE}"
        ));
    }
    let action = if stdin {
        FmtAction::Stdin
    } else if check {
        FmtAction::Check
    } else {
        FmtAction::Write
    };
    CommandMode::Fmt(FmtCliOptions {
        action,
        config_path,
        paths,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn parse(items: &[&str]) -> CommandMode {
        parse_args(items.iter().map(|s| (*s).to_owned()))
    }

    #[test]
    fn parses_lsp_flags_with_or_without_subcommand_flag() {
        assert_eq!(
            parse(&[]),
            CommandMode::Lsp(RunOptions {
                serial: false,
                full_check: false,
                trace: false,
            })
        );
        assert_eq!(
            parse(&["--lsp", "--serial", "--full", "--trace"]),
            CommandMode::Lsp(RunOptions {
                serial: true,
                full_check: true,
                trace: true,
            })
        );
        assert_eq!(
            parse(&["lsp", "--serial"]),
            CommandMode::Lsp(RunOptions {
                serial: true,
                full_check: false,
                trace: false,
            })
        );
        assert!(matches!(
            parse(&["lsp", "--bogus"]),
            CommandMode::UsageError(_)
        ));
        assert!(matches!(parse(&["--bogus"]), CommandMode::UsageError(_)));
    }

    #[test]
    fn parses_lint_options_and_rejects_bad_flags() {
        assert_eq!(
            parse(&[
                "lint",
                "--fix",
                "--fix-suggestions",
                "--fix-dangerously",
                "--json",
                "-c",
                "custom.toml",
                "--quiet",
                "--max-warnings",
                "3",
                "--no-type-aware",
                "src/main.nra",
            ]),
            CommandMode::Lint(LintCliOptions {
                fix_filter: FixFilter::All,
                json: true,
                config_path: Some(PathBuf::from("custom.toml")),
                quiet: true,
                max_warnings: Some(3),
                no_type_aware: true,
                paths: vec![PathBuf::from("src/main.nra")],
            })
        );
        assert!(matches!(
            parse(&["lint", "--max-warnings=nope"]),
            CommandMode::UsageError(_)
        ));
        assert!(matches!(parse(&["lint", "-c"]), CommandMode::UsageError(_)));
    }

    #[test]
    fn parses_fmt_options_and_validates_conflicts() {
        assert_eq!(
            parse(&["fmt", "--check", "--config=nox.toml", "src"]),
            CommandMode::Fmt(FmtCliOptions {
                action: FmtAction::Check,
                config_path: Some(PathBuf::from("nox.toml")),
                paths: vec![PathBuf::from("src")],
            })
        );
        assert_eq!(
            parse(&["fmt", "--stdin"]),
            CommandMode::Fmt(FmtCliOptions {
                action: FmtAction::Stdin,
                config_path: None,
                paths: Vec::new(),
            })
        );
        assert!(matches!(
            parse(&["fmt", "--check", "--write"]),
            CommandMode::UsageError(_)
        ));
        assert!(matches!(
            parse(&["fmt", "--stdin", "src/main.nra"]),
            CommandMode::UsageError(_)
        ));
    }

    #[test]
    fn read_capped_accepts_up_to_limit_and_rejects_oversized_input() {
        assert_eq!(
            read_capped(&b"hello"[..], 5, "stdin"),
            Ok("hello".to_owned())
        );
        let err = read_capped(&b"hello!"[..], 5, "stdin").expect_err("reject oversized stdin");
        assert!(err.contains("exceeds maximum size"), "err: {err}");
    }
}
