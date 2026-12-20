//! Throughput benchmark for `nox-syntax` lexer, parser, trivia parser and line index

use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};
use std::{fs, hint};

use nox_syntax::line_index::LineIndex;
use nox_syntax::{lexer, parser};

const UNIMUSIC_DIR: &str = "/Users/mzwing/repos/LiteUni/UniMusic";
const WARMUP_ITERS: usize = 3;
const MEASURE_ITERS: usize = 20;

fn collect_nra_recursive(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    let mut paths: Vec<PathBuf> = entries.filter_map(|e| Some(e.ok()?.path())).collect();
    paths.sort();
    for path in paths {
        if path.is_dir() {
            collect_nra_recursive(&path, out);
        } else if path.extension().and_then(|e| e.to_str()) == Some("nra") {
            out.push(path);
        }
    }
}

fn load_corpus() -> Vec<String> {
    let mut paths = Vec::new();
    if let Ok(narra_src) = std::env::var("NARRA_SRC") {
        let root = PathBuf::from(narra_src);
        collect_nra_recursive(&root.join("selfhost"), &mut paths);
        collect_nra_recursive(&root.join("std/src"), &mut paths);
    }
    let unimusic = Path::new(UNIMUSIC_DIR);
    if unimusic.is_dir() {
        collect_nra_recursive(unimusic, &mut paths);
    }
    paths
        .into_iter()
        .filter_map(|path| fs::read_to_string(path).ok())
        .collect()
}

fn bench_stage<F>(name: &str, corpus: &[String], total_bytes: usize, total_lines: usize, mut run: F)
where
    F: FnMut(&str),
{
    for _ in 0..WARMUP_ITERS {
        for source in corpus {
            run(source);
        }
    }
    let start = Instant::now();
    for _ in 0..MEASURE_ITERS {
        for source in corpus {
            run(source);
        }
    }
    let elapsed = start.elapsed();
    report(name, elapsed, total_bytes, total_lines);
}

#[expect(
    clippy::cast_precision_loss,
    reason = "throughput reporting converts integer counts to f64"
)]
fn report(name: &str, elapsed: Duration, total_bytes: usize, total_lines: usize) {
    let iters = MEASURE_ITERS as f64;
    let secs_per_iter = elapsed.as_secs_f64() / iters;
    let mib_per_sec = (total_bytes as f64 / (1024.0 * 1024.0)) / secs_per_iter;
    let lines_per_sec = (total_lines as f64) / secs_per_iter;
    println!(
        "{name:<18} {:>7.2} ms/iter  {:>7.1} MiB/s  {:>10.0} lines/s",
        secs_per_iter * 1000.0,
        mib_per_sec,
        lines_per_sec,
    );
}

#[expect(
    clippy::cast_precision_loss,
    reason = "corpus size reporting converts byte count to MiB"
)]
fn main() {
    let corpus = load_corpus();
    assert!(
        !corpus.is_empty(),
        "NARRA_SRC must be set or corpus non-empty"
    );
    let total_bytes: usize = corpus.iter().map(String::len).sum();
    let total_lines: usize = corpus.iter().map(|s| s.lines().count()).sum();
    println!(
        "corpus: {} files, {} lines, {:.2} MiB ({MEASURE_ITERS} iters after {WARMUP_ITERS} warmup)",
        corpus.len(),
        total_lines,
        total_bytes as f64 / (1024.0 * 1024.0),
    );
    bench_stage("lex", &corpus, total_bytes, total_lines, |source| {
        drop(hint::black_box(lexer::lex(source)));
    });
    bench_stage("parse", &corpus, total_bytes, total_lines, |source| {
        drop(hint::black_box(parser::parse(source, 0)));
    });
    bench_stage(
        "parse_with_trivia",
        &corpus,
        total_bytes,
        total_lines,
        |source| {
            drop(hint::black_box(parser::parse_with_trivia(source, 0)));
        },
    );
    bench_stage("line_index", &corpus, total_bytes, total_lines, |source| {
        drop(hint::black_box(LineIndex::new(source)));
    });
}
