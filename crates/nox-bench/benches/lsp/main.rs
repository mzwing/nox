//! LSP latency driver: replays `sessions/*.txt` against each server and compares p50/p95 latency
//! and peak RSS. Usage: `cargo bench -p nox-bench -- [--server CMD ...] [--session NAME ...]
//! [--timeout SECONDS]`. Without `--server` it compares `narrac lsp` with the nox binary
//! of the same profile, built by `cargo build --release -p nox --locked`

mod runner;
mod script;
mod server;

use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode, Stdio};
use std::time::{Duration, Instant};
use std::{env, fs};

use crate::runner::{SessionResult, StepResult};
use crate::script::Script;

struct Options {
    servers: Vec<Vec<String>>,
    sessions: Vec<String>,
    timeout: Duration,
}

fn main() -> ExitCode {
    let options = match parse_options() {
        Ok(options) => options,
        Err(message) => {
            eprintln!("nox-bench: {message}");
            return ExitCode::FAILURE;
        }
    };
    let directory = Path::new(env!("CARGO_MANIFEST_DIR")).join("sessions");
    let mut paths: Vec<PathBuf> = match fs::read_dir(&directory) {
        Ok(entries) => entries
            .filter_map(|entry| Some(entry.ok()?.path()))
            .filter(|path| path.extension().and_then(|ext| ext.to_str()) == Some("txt"))
            .collect(),
        Err(error) => {
            eprintln!("nox-bench: cannot read {}: {error}", directory.display());
            return ExitCode::FAILURE;
        }
    };
    paths.sort();
    let mut failed = false;
    for path in paths {
        let name = path
            .file_stem()
            .map_or_else(String::new, |stem| stem.to_string_lossy().into_owned());
        if options.sessions.is_empty() || options.sessions.contains(&name) {
            failed |= !bench_session(&name, &path, &options);
        }
    }
    if failed {
        ExitCode::FAILURE
    } else {
        ExitCode::SUCCESS
    }
}

fn parse_options() -> Result<Options, String> {
    let mut options = Options {
        servers: Vec::new(),
        sessions: Vec::new(),
        timeout: Duration::from_secs(300),
    };
    let mut arguments = env::args().skip(1);
    while let Some(argument) = arguments.next() {
        match argument.as_str() {
            // cargo bench passes --bench to harness = false targets
            "--bench" => {}
            "--server" => {
                let command = arguments.next().ok_or("--server needs a command")?;
                options
                    .servers
                    .push(command.split_whitespace().map(str::to_owned).collect());
            }
            "--session" => options
                .sessions
                .push(arguments.next().ok_or("--session needs a name")?),
            "--timeout" => {
                let seconds = arguments.next().ok_or("--timeout needs seconds")?;
                options.timeout = Duration::from_secs(
                    seconds
                        .parse()
                        .map_err(|_| format!("bad --timeout `{seconds}`"))?,
                );
            }
            _ => return Err(format!("unknown argument `{argument}`")),
        }
    }
    if options.servers.is_empty() {
        options
            .servers
            .push(vec!["narrac".to_owned(), "lsp".to_owned()]);
        match sibling_nox() {
            Some(path) if path.exists() => options.servers.push(vec![path.display().to_string()]),
            path => println!(
                "nox not found at {}; build it with `cargo build --release -p nox --locked`",
                path.map_or_else(|| "?".to_owned(), |path| path.display().to_string()),
            ),
        }
    }
    Ok(options)
}

/// Finds the sibling `nox` binary for the current bench profile (classic or Cargo `build-dir` layout)
fn sibling_nox() -> Option<PathBuf> {
    let exe = env::current_exe().ok()?;
    let bin = format!("nox{}", env::consts::EXE_SUFFIX);
    if let Some(found) = exe
        .ancestors()
        .skip(1)
        .take(6)
        .map(|dir| dir.join(&bin))
        .find(|path| path.is_file())
    {
        return Some(found);
    }
    exe.ancestors()
        .skip(1)
        .find(|dir| {
            dir.file_name()
                .is_some_and(|n| n == "release" || n == "debug")
        })
        .or_else(|| exe.parent()?.parent())
        .map(|dir| dir.join(bin))
}

fn bench_session(name: &str, path: &Path, options: &Options) -> bool {
    let script = match fs::read_to_string(path)
        .map_err(|error| error.to_string())
        .and_then(|text| Script::parse(&text))
    {
        Ok(script) => script,
        Err(message) => {
            println!("{name}: {}: {message}", path.display());
            return false;
        }
    };
    let Some(root) = env::var_os(&script.root_variable).map(PathBuf::from) else {
        println!("{name}: skipped, set {} to its root", script.root_variable);
        return true;
    };
    println!("== {name} ({})", root.display());
    for directory in &script.checks {
        match time_check(&root.join(directory)) {
            Ok(samples) => println!("narrac check in {directory}: {}", describe(&samples)),
            Err(message) => println!("narrac check in {directory}: {message}"),
        }
    }
    let mut columns = Vec::with_capacity(options.servers.len());
    let mut succeeded = true;
    for command in &options.servers {
        let header = command.join(" ");
        match runner::run(&script, command, &root, options.timeout) {
            Ok(result) => columns.push((header, Some(result))),
            Err(error) => {
                println!("{header}: {error}");
                succeeded = false;
                columns.push((header, None));
            }
        }
    }
    print_table(&script, &columns);
    succeeded
}

fn time_check(directory: &Path) -> Result<Vec<Duration>, String> {
    (0..3)
        .map(|_| {
            let start = Instant::now();
            let status = Command::new("narrac")
                .args(["check", "."])
                .current_dir(directory)
                .stdout(Stdio::null())
                .stderr(Stdio::null())
                .status()
                .map_err(|error| error.to_string())?;
            let elapsed = start.elapsed();
            if status.success() {
                Ok(elapsed)
            } else {
                Err(format!("narrac check exited with {status}"))
            }
        })
        .collect()
}

fn print_table(script: &Script, columns: &[(String, Option<SessionResult>)]) {
    let mut rows = vec![
        std::iter::once("step".to_owned())
            .chain(columns.iter().map(|(header, _)| header.clone()))
            .collect::<Vec<_>>(),
    ];
    for (index, step) in script.steps.iter().enumerate() {
        let label = if step.repeat > 1 {
            format!("{} (x{})", step.label, step.repeat)
        } else {
            step.label.clone()
        };
        let cells = columns.iter().map(|(_, result)| {
            result.as_ref().map_or_else(
                || "failed".to_owned(),
                |result| describe_step(&result.steps[index]),
            )
        });
        rows.push(std::iter::once(label).chain(cells).collect());
    }
    let rss = columns.iter().map(|(_, result)| {
        result.as_ref().map_or_else(
            || "failed".to_owned(),
            |result| format!("{:.1} MiB", mebibytes(result.peak_rss)),
        )
    });
    rows.push(std::iter::once("peak RSS".to_owned()).chain(rss).collect());
    let widths: Vec<usize> = (0..rows[0].len())
        .map(|column| {
            rows.iter()
                .map(|row| row[column].chars().count())
                .max()
                .unwrap_or(0)
        })
        .collect();
    for row in rows {
        let line: Vec<String> = row
            .iter()
            .zip(&widths)
            .map(|(cell, width)| format!("{cell:<width$}"))
            .collect();
        println!("{}", line.join("  ").trim_end());
    }
    println!();
}

fn describe_step(step: &StepResult) -> String {
    use std::fmt::Write;

    let mut text = describe(&step.samples);
    if step.dropped > 0 {
        let _ = write!(text, " · dropped {}/{}", step.dropped, step.requests);
    }
    text
}

fn describe(samples: &[Duration]) -> String {
    let mut sorted = samples.to_vec();
    sorted.sort_unstable();
    if sorted.len() == 1 {
        return format_duration(sorted[0]);
    }
    format!(
        "p50 {} · p95 {}",
        format_duration(percentile(&sorted, 50)),
        format_duration(percentile(&sorted, 95))
    )
}

/// Nearest-rank percentile of sorted samples
fn percentile(sorted: &[Duration], percent: usize) -> Duration {
    sorted[(sorted.len() * percent).div_ceil(100).max(1) - 1]
}

fn format_duration(duration: Duration) -> String {
    let milliseconds = duration.as_secs_f64() * 1000.0;
    if milliseconds >= 1000.0 {
        format!("{:.2} s", milliseconds / 1000.0)
    } else if milliseconds >= 10.0 {
        format!("{milliseconds:.0} ms")
    } else {
        format!("{milliseconds:.2} ms")
    }
}

#[expect(
    clippy::cast_precision_loss,
    reason = "RSS in MiB is shown with one decimal"
)]
fn mebibytes(bytes: u64) -> f64 {
    bytes as f64 / (1024.0 * 1024.0)
}
