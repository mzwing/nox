//! Portable SIMD byte-scanning primitives shared by the lexer and line index

use std::simd::cmp::{SimdPartialEq, SimdPartialOrd};
use std::simd::{Mask, u8x16, u8x32};

const IDENT_CONT: [bool; 256] = build_ident_cont();

const fn build_ident_cont() -> [bool; 256] {
    let mut table = [false; 256];
    let mut byte = 0_u8;
    loop {
        table[byte as usize] = byte == b'_' || byte.is_ascii_alphanumeric();
        if byte == u8::MAX {
            break;
        }
        byte += 1;
    }
    table
}

#[inline]
pub(crate) const fn is_ident_cont_byte(byte: u8) -> bool {
    IDENT_CONT[byte as usize]
}

/// Returns a lane mask matching ASCII identifier continuation bytes (`[A-Za-z0-9_]`)
#[inline]
pub(crate) fn ident_cont_mask(chunk: u8x16) -> Mask<i8, 16> {
    let lower = chunk | u8x16::splat(0x20);
    let is_alpha = lower.simd_ge(u8x16::splat(b'a')) & lower.simd_le(u8x16::splat(b'z'));
    let is_digit = chunk.simd_ge(u8x16::splat(b'0')) & chunk.simd_le(u8x16::splat(b'9'));
    let is_underscore = chunk.simd_eq(u8x16::splat(b'_'));
    is_alpha | is_digit | is_underscore
}

/// Returns the byte offset of the first `needle` at or after `start`
#[inline]
pub(crate) fn find_next_byte(bytes: &[u8], start: usize, needle: u8) -> Option<usize> {
    let target = u8x32::splat(needle);
    let mut pos = start;
    while pos + 32 <= bytes.len() {
        let chunk = u8x32::from_slice(&bytes[pos..pos + 32]);
        let hits = chunk.simd_eq(target).to_bitmask();
        if hits != 0 {
            return Some(pos + hits.trailing_zeros() as usize);
        }
        pos += 32;
    }
    while pos < bytes.len() {
        if bytes[pos] == needle {
            return Some(pos);
        }
        pos += 1;
    }
    None
}

/// Scans to the next `\n` (or EOF) and counts UTF-8 scalar values in the skipped slice in one pass
#[inline]
pub(crate) fn scan_to_newline_counting_chars(bytes: &[u8], start: usize) -> (usize, usize) {
    let newline = u8x32::splat(b'\n');
    let non_ascii = u8x32::splat(0x80);
    let mask_top = u8x32::splat(0xc0);
    let mut pos = start;
    let mut chars = 0_usize;
    while pos + 32 <= bytes.len() {
        let chunk = u8x32::from_slice(&bytes[pos..pos + 32]);
        let newline_mask = chunk.simd_eq(newline).to_bitmask();
        let non_ascii_mask = chunk.simd_ge(non_ascii).to_bitmask();
        if newline_mask != 0 {
            let offset = newline_mask.trailing_zeros() as usize;
            let end = pos + offset;
            let seg = if non_ascii_mask == 0 {
                offset
            } else {
                count_utf8_chars_scalar(&bytes[pos..end])
            };
            return (end, chars + seg);
        }
        chars += if non_ascii_mask == 0 {
            32
        } else {
            (chunk & mask_top)
                .simd_ne(non_ascii)
                .to_bitmask()
                .count_ones() as usize
        };
        pos += 32;
    }
    while pos < bytes.len() {
        let byte = bytes[pos];
        if byte == b'\n' {
            return (pos, chars);
        }
        if (byte & 0xc0) != 0x80 {
            chars += 1;
        }
        pos += 1;
    }
    (pos, chars)
}

#[inline]
fn count_utf8_chars_scalar(bytes: &[u8]) -> usize {
    bytes.iter().filter(|&&b| (b & 0xc0) != 0x80).count()
}

/// Counts UTF-8 scalar values by counting bytes that are not continuation bytes (`0x80..=0xbf`)
#[inline]
pub(crate) fn count_utf8_chars(bytes: &[u8]) -> usize {
    let mask_top = u8x32::splat(0xc0);
    let cont_tag = u8x32::splat(0x80);
    let mut count = 0_usize;
    let mut pos = 0_usize;
    while pos + 32 <= bytes.len() {
        let chunk = u8x32::from_slice(&bytes[pos..pos + 32]);
        let leads = (chunk & mask_top).simd_ne(cont_tag).to_bitmask();
        count += leads.count_ones() as usize;
        pos += 32;
    }
    count + count_utf8_chars_scalar(&bytes[pos..])
}

/// Returns the length of the ASCII identifier continuation run starting at `start`
#[inline]
pub(crate) fn ident_cont_run(bytes: &[u8], start: usize) -> usize {
    let mut pos = start;
    while pos + 16 <= bytes.len() {
        let chunk = u8x16::from_slice(&bytes[pos..pos + 16]);
        let invalid = (!ident_cont_mask(chunk)).to_bitmask();
        if invalid != 0 {
            return (pos - start) + invalid.trailing_zeros() as usize;
        }
        pos += 16;
    }
    while pos < bytes.len() && is_ident_cont_byte(bytes[pos]) {
        pos += 1;
    }
    pos - start
}

/// Returns the length of the horizontal blank run (`' '`, `'\t'`, `'\r'`) starting at `start`
#[inline]
pub(crate) fn blank_run(bytes: &[u8], start: usize) -> usize {
    let space = u8x16::splat(b' ');
    let tab = u8x16::splat(b'\t');
    let cr = u8x16::splat(b'\r');
    let mut pos = start;
    while pos + 16 <= bytes.len() {
        let chunk = u8x16::from_slice(&bytes[pos..pos + 16]);
        let is_blank = chunk.simd_eq(space) | chunk.simd_eq(tab) | chunk.simd_eq(cr);
        let non_blank = (!is_blank).to_bitmask();
        if non_blank != 0 {
            return (pos - start) + non_blank.trailing_zeros() as usize;
        }
        pos += 16;
    }
    while pos < bytes.len() && matches!(bytes[pos], b' ' | b'\t' | b'\r') {
        pos += 1;
    }
    pos - start
}

/// Returns the length of the ASCII run before `quote`, backslash, newline, or non-ASCII bytes
#[inline]
pub(crate) fn quoted_ascii_run(bytes: &[u8], start: usize, quote: u8) -> usize {
    let quote_vec = u8x16::splat(quote);
    let backslash = u8x16::splat(b'\\');
    let newline = u8x16::splat(b'\n');
    let non_ascii = u8x16::splat(0x80);
    let mut pos = start;
    while pos + 16 <= bytes.len() {
        let chunk = u8x16::from_slice(&bytes[pos..pos + 16]);
        let stop = chunk.simd_ge(non_ascii)
            | chunk.simd_eq(quote_vec)
            | chunk.simd_eq(backslash)
            | chunk.simd_eq(newline);
        let mask = stop.to_bitmask();
        if mask != 0 {
            return (pos - start) + mask.trailing_zeros() as usize;
        }
        pos += 16;
    }
    while pos < bytes.len() {
        let byte = bytes[pos];
        if byte >= 0x80 || byte == quote || byte == b'\\' || byte == b'\n' {
            break;
        }
        pos += 1;
    }
    pos - start
}

/// Returns the length of the ASCII run in a block comment before `*`, newline, or non-ASCII bytes
#[inline]
pub(crate) fn block_comment_ascii_run(bytes: &[u8], start: usize) -> usize {
    let star = u8x32::splat(b'*');
    let newline = u8x32::splat(b'\n');
    let non_ascii = u8x32::splat(0x80);
    let mut pos = start;
    while pos + 32 <= bytes.len() {
        let chunk = u8x32::from_slice(&bytes[pos..pos + 32]);
        let stop = chunk.simd_ge(non_ascii) | chunk.simd_eq(star) | chunk.simd_eq(newline);
        let mask = stop.to_bitmask();
        if mask != 0 {
            return (pos - start) + mask.trailing_zeros() as usize;
        }
        pos += 32;
    }
    pos - start
}
