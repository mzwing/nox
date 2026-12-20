//! Fast language server for Narra

#![feature(nonpoison_condvar, nonpoison_mutex, sync_nonpoison)]
#![forbid(unsafe_code)]

mod cli;
mod config;
mod diagnostics;
mod flycheck_bridge;
mod formatting;
mod json_error;
mod protocol;
mod scheduler;
mod server;

use std::process::ExitCode;

fn main() -> ExitCode {
    cli::run_from_env()
}
