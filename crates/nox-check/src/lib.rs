#![feature(likely_unlikely)]
#![forbid(unsafe_code)]
//! Narra type checker and diagnostics

pub mod check;
pub mod collections;
pub mod driver;
pub mod std;
pub mod types;
