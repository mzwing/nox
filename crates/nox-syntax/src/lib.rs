//! Narra lexer, parser, AST, trivia, fixes, dumps and line index

#![feature(fn_align, likely_unlikely, portable_simd)]
#![forbid(unsafe_code)]

pub mod arena;
pub mod ast;
pub mod astdump;
pub mod fixes;
pub mod id_shift;
pub mod idcheck;
pub mod lexer;
pub mod line_index;
pub mod parser;
mod simd_scan;
pub mod trivia;
pub mod triviadump;
