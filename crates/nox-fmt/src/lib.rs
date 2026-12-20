//! Narra formatter, ported from `tools/fmt*` with M7 presets, import sorting, ignore directives, and line diffs

#![feature(likely_unlikely)]
#![forbid(unsafe_code)]

pub mod config;
mod diff;
pub mod doc;
mod exprs;
mod fmt;
mod imports;
mod printer;

pub use self::config::{
    FmtConfig, FmtPreset, SortImportsConfig, SortOrder, create_default_config,
    create_preset_config, find_config, find_config_with, find_config_with_dir, get_directory,
    load_fmt_config_file, parse_fmt_config, parse_fmt_config_auto, parse_narra_fmt_toml,
    parse_nox_toml,
};
pub use self::diff::{LineEdit, apply_line_edits, diff_line_edits, format_range};
pub use self::fmt::format_source;
pub use self::imports::organize_imports;
