//! Narra manifests, workspaces, dependencies, module discovery and embedded std

#![feature(nonpoison_mutex, sync_nonpoison)]
#![forbid(unsafe_code)]

mod csources;
pub mod depcache;
pub mod depload;
mod depresolve;
pub mod deriveshape;
pub mod exports;
pub mod hash;
pub mod lockfile;
pub mod lspserver;
pub mod manifest;
pub mod modules;
pub mod stdtext;
pub mod textops;
pub mod workspace;
mod workspaceselect;

pub use self::csources::PackageC;
