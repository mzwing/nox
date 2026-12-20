//! Line index and UTF-8 / UTF-16 LSP position conversion

use std::hint;
use std::ops::Range;
use std::simd::cmp::{SimdPartialEq, SimdPartialOrd};
use std::simd::u8x32;

use crate::ast::Pos;
use crate::simd_scan;

/// Column unit negotiated with the LSP client
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum PositionEncoding {
    /// Byte-based UTF-8 columns
    Utf8,
    /// Code-unit-based UTF-16 columns
    #[default]
    Utf16,
}

/// Byte offsets of `\n`-delimited lines for converting between `Pos`, byte offsets and LSP positions
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LineIndex {
    line_starts: Vec<usize>,
    non_ascii_lines: Vec<u64>,
    text_len: usize,
}

impl LineIndex {
    /// Indexes `\n` line boundaries and tracks non-ASCII lines in a single SIMD pass
    #[must_use]
    #[rustc_align(64)]
    pub fn new(text: &str) -> Self {
        let mut line_starts = Vec::with_capacity(text.len() / 32 + 2);
        line_starts.push(0);
        let mut non_ascii_lines: Vec<u64> = Vec::new();
        let bytes = text.as_bytes();
        let newline = u8x32::splat(b'\n');
        let non_ascii = u8x32::splat(0x80);
        let mut line_has_non_ascii = false;
        let mut offset = 0_usize;
        while offset + 32 <= bytes.len() {
            let chunk = u8x32::from_slice(&bytes[offset..offset + 32]);
            let mut newline_mask = chunk.simd_eq(newline).to_bitmask();
            let non_ascii_mask = chunk.simd_ge(non_ascii).to_bitmask();
            if newline_mask == 0 {
                line_has_non_ascii |= non_ascii_mask != 0;
            } else {
                let mut prev_bit = 0_u32;
                while newline_mask != 0 {
                    let nl_bit = newline_mask.trailing_zeros();
                    let seg_mask = ((1_u64 << nl_bit) - 1) & !((1_u64 << prev_bit) - 1);
                    if line_has_non_ascii || (non_ascii_mask & seg_mask) != 0 {
                        mark_non_ascii_line(&mut non_ascii_lines, line_starts.len() - 1);
                    }
                    line_starts.push(offset + nl_bit as usize + 1);
                    line_has_non_ascii = false;
                    prev_bit = nl_bit + 1;
                    newline_mask &= newline_mask - 1;
                }
                if prev_bit < 32 {
                    let tail_mask = !((1_u64 << prev_bit) - 1);
                    line_has_non_ascii = (non_ascii_mask & tail_mask) != 0;
                }
            }
            offset += 32;
        }
        while offset < bytes.len() {
            let byte = bytes[offset];
            if byte == b'\n' {
                if line_has_non_ascii {
                    mark_non_ascii_line(&mut non_ascii_lines, line_starts.len() - 1);
                }
                line_starts.push(offset + 1);
                line_has_non_ascii = false;
            } else if byte >= 0x80 {
                line_has_non_ascii = true;
            }
            offset += 1;
        }
        if line_has_non_ascii {
            mark_non_ascii_line(&mut non_ascii_lines, line_starts.len() - 1);
        }
        Self {
            line_starts,
            non_ascii_lines,
            text_len: text.len(),
        }
    }

    /// Returns the number of `\n`-delimited lines in the indexed text
    #[must_use]
    pub const fn line_count(&self) -> usize {
        self.line_starts.len()
    }

    /// Returns whether the indexed line contains only ASCII bytes
    #[inline]
    #[must_use]
    pub fn is_line_ascii(&self, line_zero_based: usize) -> bool {
        if hint::likely(self.non_ascii_lines.is_empty()) {
            return true;
        }
        self.non_ascii_lines
            .get(line_zero_based / 64)
            .is_none_or(|&word| (word & (1_u64 << (line_zero_based % 64))) == 0)
    }

    /// Returns the byte range of `line_zero_based`, excluding the trailing `\n`
    #[must_use]
    pub fn line_range(&self, line_zero_based: usize) -> Range<usize> {
        if line_zero_based >= self.line_starts.len() {
            return self.text_len..self.text_len;
        }
        let start = self.line_starts[line_zero_based];
        let end = if line_zero_based + 1 < self.line_starts.len() {
            self.line_starts[line_zero_based + 1] - 1
        } else {
            self.text_len
        };
        start..end
    }

    /// Slices `text` to the content of `line_zero_based` without its trailing `\n`
    #[must_use]
    pub fn line_text<'a>(&self, text: &'a str, line_zero_based: usize) -> &'a str {
        &text[self.line_range(line_zero_based)]
    }

    /// Converts a 1-based scalar `Pos` into a clamped byte offset
    #[must_use]
    pub fn pos_to_offset(&self, text: &str, pos: Pos) -> usize {
        if pos.line < 1 {
            return 0;
        }
        let Ok(line_index) = usize::try_from(pos.line - 1) else {
            return 0;
        };
        if line_index >= self.line_starts.len() {
            return self.text_len;
        }
        let range = self.line_range(line_index);
        let line_start = range.start;
        let line_end = range.end;
        let Ok(column) = usize::try_from(pos.column - 1) else {
            return line_start;
        };
        if hint::likely(self.is_line_ascii(line_index)) {
            return line_start.saturating_add(column).min(line_end);
        }
        text[range]
            .char_indices()
            .nth(column)
            .map_or(line_end, |(index, _)| line_start + index)
    }

    /// Converts a byte offset into a 1-based scalar `Pos`
    #[must_use]
    pub fn offset_to_pos(&self, text: &str, offset: usize) -> Pos {
        let clamped = text.floor_char_boundary(offset.min(self.text_len));
        let line_index = self
            .line_starts
            .partition_point(|&start| start <= clamped)
            .saturating_sub(1);
        let line_start = self.line_starts[line_index];
        let column = if hint::likely(self.is_line_ascii(line_index)) {
            clamped - line_start
        } else {
            simd_scan::count_utf8_chars(&text.as_bytes()[line_start..clamped])
        };
        Pos {
            line: i32::try_from(line_index + 1).unwrap_or(i32::MAX),
            column: i32::try_from(column + 1).unwrap_or(i32::MAX),
        }
    }

    /// Converts a 1-based scalar `Pos` into a 0-based LSP `(line, character)` pair
    #[must_use]
    pub fn pos_to_lsp(&self, text: &str, pos: Pos, encoding: PositionEncoding) -> (u32, u32) {
        if pos.line < 1 {
            return (0, 0);
        }
        let line_index = usize::try_from(pos.line - 1).unwrap_or(0);
        let character = if pos.column > 1 {
            let col = usize::try_from(pos.column - 1).unwrap_or(0);
            if hint::likely(self.is_line_ascii(line_index)) {
                u32::try_from(col).unwrap_or(u32::MAX)
            } else {
                count_units(self.line_text(text, line_index), col, encoding)
            }
        } else {
            0
        };
        (u32::try_from(line_index).unwrap_or(u32::MAX), character)
    }

    /// Converts a 0-based LSP `(line, character)` position into a 1-based scalar `Pos`
    #[must_use]
    pub fn lsp_to_pos(
        &self,
        text: &str,
        line: u32,
        character: u32,
        encoding: PositionEncoding,
    ) -> Pos {
        let line_index = line as usize;
        let column = if hint::likely(self.is_line_ascii(line_index)) {
            character as usize
        } else {
            count_characters(self.line_text(text, line_index), character, encoding)
        };
        Pos {
            line: i32::try_from(line_index + 1).unwrap_or(i32::MAX),
            column: i32::try_from(column + 1).unwrap_or(i32::MAX),
        }
    }

    /// Converts a 0-based LSP `(line, character)` position into a clamped byte offset
    #[must_use]
    pub fn lsp_to_offset(
        &self,
        text: &str,
        line: u32,
        character: u32,
        encoding: PositionEncoding,
    ) -> usize {
        let line_index = line as usize;
        if line_index >= self.line_starts.len() {
            return self.text_len;
        }
        let range = self.line_range(line_index);
        let line_start = range.start;
        let raw_line = &text[range];
        let line_content = raw_line.strip_suffix('\r').unwrap_or(raw_line);
        if hint::likely(self.is_line_ascii(line_index)) {
            return line_start + (character as usize).min(line_content.len());
        }
        line_start + line_offset_at(line_content, character, encoding)
    }

    /// Converts a byte offset into a 0-based LSP `(line, character)` pair
    #[must_use]
    pub fn offset_to_lsp(
        &self,
        text: &str,
        offset: usize,
        encoding: PositionEncoding,
    ) -> (u32, u32) {
        let clamped = text.floor_char_boundary(offset.min(self.text_len));
        let line_index = self
            .line_starts
            .partition_point(|&start| start <= clamped)
            .saturating_sub(1);
        let line_start = self.line_starts[line_index];
        let units = if hint::likely(self.is_line_ascii(line_index)) {
            clamped - line_start
        } else {
            match encoding {
                PositionEncoding::Utf8 => clamped - line_start,
                PositionEncoding::Utf16 => {
                    text[line_start..clamped].chars().map(char::len_utf16).sum()
                }
            }
        };
        (
            u32::try_from(line_index).unwrap_or(u32::MAX),
            u32::try_from(units).unwrap_or(u32::MAX),
        )
    }
}

#[cold]
fn mark_non_ascii_line(bits: &mut Vec<u64>, line: usize) {
    let word = line / 64;
    if bits.len() <= word {
        bits.resize(word + 1, 0);
    }
    bits[word] |= 1_u64 << (line % 64);
}

/// Byte offset within `line_content` for a 0-based code-unit column
#[must_use]
fn line_offset_at(line_content: &str, character: u32, encoding: PositionEncoding) -> usize {
    let target = character as usize;
    if hint::likely(line_content.is_ascii()) {
        return target.min(line_content.len());
    }
    match encoding {
        PositionEncoding::Utf8 => line_content.floor_char_boundary(target.min(line_content.len())),
        PositionEncoding::Utf16 => {
            let mut units = 0_usize;
            for (byte_offset, ch) in line_content.char_indices() {
                if units >= target {
                    return byte_offset;
                }
                let next_units = units + ch.len_utf16();
                if next_units > target {
                    return byte_offset;
                }
                units = next_units;
            }
            line_content.len()
        }
    }
}

/// Byte offset in `text` for a 0-based LSP `(line, character)` position, clamped to line and file bounds
#[must_use]
pub fn offset_at(text: &str, line: u32, character: u32, encoding: PositionEncoding) -> usize {
    let bytes = text.as_bytes();
    let mut line_start = 0_usize;
    let mut current_line = 0_u32;
    while current_line < line {
        let Some(nl_pos) = simd_scan::find_next_byte(bytes, line_start, b'\n') else {
            return text.len();
        };
        line_start = nl_pos + 1;
        current_line += 1;
    }
    let line_end = simd_scan::find_next_byte(bytes, line_start, b'\n').unwrap_or(text.len());
    let raw_line = &text[line_start..line_end];
    let line_content = raw_line.strip_suffix('\r').unwrap_or(raw_line);
    line_start + line_offset_at(line_content, character, encoding)
}

/// Code units for `characters` scalar values on `line_text`; missing characters past EOL count 1 each
#[must_use]
pub fn count_units(line_text: &str, characters: usize, encoding: PositionEncoding) -> u32 {
    if hint::likely(line_text.is_ascii()) {
        return u32::try_from(characters).unwrap_or(u32::MAX);
    }
    let mut units = 0_usize;
    let mut seen = 0_usize;
    for ch in line_text.chars() {
        if seen >= characters {
            break;
        }
        units += match encoding {
            PositionEncoding::Utf8 => ch.len_utf8(),
            PositionEncoding::Utf16 => ch.len_utf16(),
        };
        seen += 1;
    }
    u32::try_from(units + (characters - seen)).unwrap_or(u32::MAX)
}

/// Scalar character offset matching `units` on `line_text`; units past EOL count 1 char each
#[must_use]
pub fn count_characters(line_text: &str, units: u32, encoding: PositionEncoding) -> usize {
    let target = units as usize;
    if hint::likely(line_text.is_ascii()) {
        return target;
    }
    let mut seen = 0_usize;
    let mut characters = 0_usize;
    let mut exhausted = true;
    for ch in line_text.chars() {
        let width = match encoding {
            PositionEncoding::Utf8 => ch.len_utf8(),
            PositionEncoding::Utf16 => ch.len_utf16(),
        };
        if seen + width > target {
            exhausted = false;
            break;
        }
        seen += width;
        characters += 1;
    }
    if exhausted && target > seen {
        characters + (target - seen)
    } else {
        characters
    }
}

#[cfg(test)]
mod tests {
    use std::iter;

    use super::{LineIndex, PositionEncoding, count_characters, count_units, offset_at};
    use crate::ast::Pos;

    #[test]
    fn ascii_and_multibyte_conversions() {
        let text = "a😀b\ncd\r\n";
        let index = LineIndex::new(text);
        assert_eq!(index.line_count(), 3);
        assert!(!index.is_line_ascii(0));
        assert!(index.is_line_ascii(1));
        assert!(index.is_line_ascii(2));
        assert_eq!(index.line_text(text, 0), "a😀b");
        assert_eq!(index.line_text(text, 1), "cd\r");
        assert_eq!(index.line_text(text, 2), "");

        assert_eq!(count_units("a😀b", 2, PositionEncoding::Utf16), 3);
        assert_eq!(count_units("a😀b", 2, PositionEncoding::Utf8), 5);
        assert_eq!(count_units("a😀b", 5, PositionEncoding::Utf16), 6);

        assert_eq!(count_characters("abc😀", 4, PositionEncoding::Utf8), 3);
        assert_eq!(count_characters("abc😀", 7, PositionEncoding::Utf8), 4);
        assert_eq!(count_characters("abc😀", 9, PositionEncoding::Utf8), 6);
        assert_eq!(count_characters("a😀", 2, PositionEncoding::Utf16), 1);
        assert_eq!(count_characters("a😀", 3, PositionEncoding::Utf16), 2);
        assert_eq!(count_characters("a😀", 5, PositionEncoding::Utf16), 4);

        let pos = Pos { line: 1, column: 3 };
        let offset = index.pos_to_offset(text, pos);
        assert_eq!(offset, 5);
        assert_eq!(index.offset_to_pos(text, offset), pos);
        assert_eq!(index.pos_to_lsp(text, pos, PositionEncoding::Utf16), (0, 3));
        assert_eq!(index.pos_to_lsp(text, pos, PositionEncoding::Utf8), (0, 5));
        assert_eq!(index.lsp_to_pos(text, 0, 3, PositionEncoding::Utf16), pos);
        assert_eq!(index.lsp_to_pos(text, 0, 5, PositionEncoding::Utf8), pos);
        assert_eq!(index.lsp_to_offset(text, 0, 2, PositionEncoding::Utf16), 1);
        assert_eq!(index.lsp_to_offset(text, 0, 3, PositionEncoding::Utf16), 5);
        assert_eq!(
            index.offset_to_lsp(text, 5, PositionEncoding::Utf16),
            (0, 3)
        );
        assert_eq!(index.offset_to_lsp(text, 5, PositionEncoding::Utf8), (0, 5));
    }

    #[test]
    fn offset_at_handles_crlf_multibyte_and_bounds() {
        let text = "a😀b\r\ncd\r\n";
        let index = LineIndex::new(text);

        for line in 0..=4 {
            for col in 0..=8 {
                for enc in [PositionEncoding::Utf8, PositionEncoding::Utf16] {
                    assert_eq!(
                        offset_at(text, line, col, enc),
                        index.lsp_to_offset(text, line, col, enc)
                    );
                }
            }
        }

        // UTF-8 byte 3 lands inside 😀 (bytes 1..5), clamping back to byte 1
        assert_eq!(offset_at(text, 0, 3, PositionEncoding::Utf8), 1);
        assert_eq!(offset_at(text, 0, 5, PositionEncoding::Utf8), 5);
        // UTF-16 unit 2 lands on 😀's low surrogate, clamping back to byte 1
        assert_eq!(offset_at(text, 0, 2, PositionEncoding::Utf16), 1);
        assert_eq!(offset_at(text, 0, 3, PositionEncoding::Utf16), 5);
        // CRLF excludes trailing \r; column past EOL clamps before \r\n
        assert_eq!(offset_at(text, 0, 99, PositionEncoding::Utf16), 6);
        assert_eq!(offset_at(text, 1, 0, PositionEncoding::Utf16), 8);
        assert_eq!(offset_at(text, 1, 99, PositionEncoding::Utf16), 10);
        // Past last line clamps to text.len()
        assert_eq!(offset_at(text, 2, 0, PositionEncoding::Utf16), text.len());
        assert_eq!(offset_at(text, 9, 0, PositionEncoding::Utf16), text.len());
    }

    #[test]
    fn simd_line_index_matches_naive_scan_across_chunk_boundaries() {
        let sample = "0123456789abcdef0123456789abcdef\n\n\x0b\n\n\x0b\x0b\n01234567890123456789012345678901\nabc文字\n01234567890123456789012345678901文字\n\x0b\n\n\r\n";
        for start in 0..=sample.len() {
            if !sample.is_char_boundary(start) {
                continue;
            }
            let slice = &sample[start..];
            let expected_starts: Vec<usize> = iter::once(0)
                .chain(
                    slice
                        .bytes()
                        .enumerate()
                        .filter_map(|(i, b)| (b == b'\n').then_some(i + 1)),
                )
                .collect();
            let got = LineIndex::new(slice);
            assert_eq!(got.line_count(), expected_starts.len());
            for (line, &start_pos) in expected_starts.iter().enumerate() {
                assert_eq!(got.line_range(line).start, start_pos);
                let line_str = got.line_text(slice, line);
                assert_eq!(got.is_line_ascii(line), line_str.is_ascii());
                let mid = line_str.len() / 2;
                let offset = start_pos + line_str.floor_char_boundary(mid);
                let expected_col = slice[start_pos..offset].chars().count();
                assert_eq!(
                    got.offset_to_pos(slice, offset),
                    Pos {
                        line: i32::try_from(line + 1).expect("line fits i32"),
                        column: i32::try_from(expected_col + 1).expect("col fits i32"),
                    }
                );
            }
        }
    }
}
