//! Incremental analysis host and snapshots for Narra

#![feature(likely_unlikely, nonpoison_mutex, nonpoison_rwlock, sync_nonpoison)]
#![forbid(unsafe_code)]

mod cancel;
mod check_cache;
mod disk_cache;
mod host;
mod lint_cache;
pub mod project;
pub mod uri;

pub use nox_check::check::check::DeclaredPackage;

pub use self::cancel::{Cancellable, Cancelled};
pub use self::check_cache::{CheckedProgram, PackageCheck};
pub use self::disk_cache::DiskCache;
pub use self::host::{
    Analysis, AnalysisHost, DbConfig, DocumentSnapshot, SyntaxParse, content_hash,
};
pub use self::lint_cache::{DocumentLints, LintConfigOverride, ModuleLint, PackageLints};
