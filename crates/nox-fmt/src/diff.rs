//! Minimal line-level diff edits and range formatting for `nox-fmt`

use std::hash::{Hash, Hasher};

use rustc_hash::FxHasher;

use crate::config::FmtConfig;
use crate::fmt;

/// Single line-indexed replacement edit produced by diffing or range formatting
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LineEdit {
    /// 0-based inclusive start line
    pub start_line: u32,
    /// 0-based exclusive end line (or equal to `start_line` for pure insertions and EOF lines without `\n`)
    pub end_line: u32,
    /// Byte column within `start_line`
    pub start_col: usize,
    /// Byte column within `end_line`
    pub end_col: usize,
    /// Replacement text
    pub new_text: String,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum DiffOp {
    Equal,
    Delete(usize),
    Insert(usize),
}

fn hash_line(line: &str) -> u64 {
    let mut hasher = FxHasher::default();
    line.hash(&mut hasher);
    hasher.finish()
}

fn split_lines_inclusive(text: &str) -> Vec<&str> {
    if text.is_empty() {
        Vec::new()
    } else {
        text.split_inclusive('\n').collect()
    }
}

fn lines_equal(old_line: &str, old_hash: u64, new_line: &str, new_hash: u64) -> bool {
    old_hash == new_hash && old_line == new_line
}

fn myers_diff_ops(
    old_lines: &[&str],
    old_hashes: &[u64],
    new_lines: &[&str],
    new_hashes: &[u64],
) -> Option<Vec<DiffOp>> {
    const MAX_EDITS: usize = 2000;
    let old_len = old_lines.len();
    let new_len = new_lines.len();
    let max_d = (old_len + new_len).min(MAX_EDITS);
    let offset = isize::try_from(max_d).unwrap_or(isize::MAX);
    let mut frontier = vec![0_usize; 2 * max_d + 1];
    let mut trace: Vec<Vec<usize>> = Vec::new();
    let mut found_d = None;

    for edit_count in 0..=max_d {
        trace.push(frontier.clone());
        let bound = isize::try_from(edit_count).unwrap_or(isize::MAX);
        let mut diag = -bound;
        while diag <= bound {
            let diag_idx = usize::try_from(diag + offset).unwrap_or(0);
            let down = diag == -bound
                || (diag != bound && frontier[diag_idx - 1] < frontier[diag_idx + 1]);
            let prev_diag = if down { diag + 1 } else { diag - 1 };
            let prev_idx = usize::try_from(prev_diag + offset).unwrap_or(0);
            let mut old_idx = if down {
                frontier[prev_idx]
            } else {
                frontier[prev_idx] + 1
            };
            let mut new_idx =
                usize::try_from(isize::try_from(old_idx).unwrap_or(isize::MAX) - diag)
                    .unwrap_or(usize::MAX);
            while old_idx < old_len
                && new_idx < new_len
                && lines_equal(
                    old_lines[old_idx],
                    old_hashes[old_idx],
                    new_lines[new_idx],
                    new_hashes[new_idx],
                )
            {
                old_idx += 1;
                new_idx += 1;
            }
            frontier[diag_idx] = old_idx;
            if old_idx >= old_len && new_idx >= new_len {
                found_d = Some(edit_count);
                break;
            }
            diag += 2;
        }
        if found_d.is_some() {
            break;
        }
    }

    let final_d = found_d?;
    let mut ops = Vec::with_capacity(old_len.max(new_len) + final_d);
    let mut old_idx = old_len;
    let mut new_idx = new_len;

    for edit_count in (0..=final_d).rev() {
        let prev_frontier = &trace[edit_count];
        let diag = isize::try_from(old_idx).unwrap_or(isize::MAX)
            - isize::try_from(new_idx).unwrap_or(isize::MAX);
        if edit_count == 0 {
            while old_idx > 0 && new_idx > 0 {
                old_idx -= 1;
                new_idx -= 1;
                ops.push(DiffOp::Equal);
            }
            break;
        }
        let bound = isize::try_from(edit_count).unwrap_or(isize::MAX);
        let diag_idx = usize::try_from(diag + offset).unwrap_or(0);
        let down = diag == -bound
            || (diag != bound && prev_frontier[diag_idx - 1] < prev_frontier[diag_idx + 1]);
        let prev_diag = if down { diag + 1 } else { diag - 1 };
        let prev_old = prev_frontier[usize::try_from(prev_diag + offset).unwrap_or(0)];
        let prev_new = usize::try_from(isize::try_from(prev_old).unwrap_or(isize::MAX) - prev_diag)
            .unwrap_or(0);
        let mid_old = if down { prev_old } else { prev_old + 1 };
        let mid_new =
            usize::try_from(isize::try_from(mid_old).unwrap_or(isize::MAX) - diag).unwrap_or(0);

        while old_idx > mid_old && new_idx > mid_new {
            old_idx -= 1;
            new_idx -= 1;
            ops.push(DiffOp::Equal);
        }
        if down {
            ops.push(DiffOp::Insert(prev_new));
        } else {
            ops.push(DiffOp::Delete(prev_old));
        }
        old_idx = prev_old;
        new_idx = prev_new;
    }

    ops.reverse();
    Some(ops)
}

fn build_hunk_edit(
    old_lines: &[&str],
    old_ends_with_nl: bool,
    new_lines: &[&str],
    start_old: usize,
    end_old: usize,
    start_new: usize,
    end_new: usize,
) -> LineEdit {
    let start_line = u32::try_from(start_old).unwrap_or(u32::MAX);
    let new_text = new_lines[start_new..end_new].concat();
    if start_old == end_old {
        return LineEdit {
            start_line,
            end_line: start_line,
            start_col: 0,
            end_col: 0,
            new_text,
        };
    }
    if end_old < old_lines.len() || old_ends_with_nl {
        return LineEdit {
            start_line,
            end_line: u32::try_from(end_old).unwrap_or(u32::MAX),
            start_col: 0,
            end_col: 0,
            new_text,
        };
    }
    let last_idx = end_old - 1;
    LineEdit {
        start_line,
        end_line: u32::try_from(last_idx).unwrap_or(u32::MAX),
        start_col: 0,
        end_col: old_lines[last_idx].len(),
        new_text,
    }
}

/// Computes minimal contiguous line-level edits transforming `old` into `new`
#[must_use]
pub fn diff_line_edits(old: &str, new: &str) -> Vec<LineEdit> {
    if old == new {
        return Vec::new();
    }
    let old_lines = split_lines_inclusive(old);
    let new_lines = split_lines_inclusive(new);
    let old_ends_with_nl = old.ends_with('\n');

    let mut pref = 0_usize;
    while pref < old_lines.len() && pref < new_lines.len() && old_lines[pref] == new_lines[pref] {
        pref += 1;
    }

    let mut suff = 0_usize;
    while pref + suff < old_lines.len()
        && pref + suff < new_lines.len()
        && old_lines[old_lines.len() - 1 - suff] == new_lines[new_lines.len() - 1 - suff]
    {
        suff += 1;
    }

    let old_mid_end = old_lines.len() - suff;
    let new_mid_end = new_lines.len() - suff;
    if pref == old_mid_end && pref == new_mid_end {
        return Vec::new();
    }
    if pref == old_mid_end || pref == new_mid_end {
        return vec![build_hunk_edit(
            &old_lines,
            old_ends_with_nl,
            &new_lines,
            pref,
            old_mid_end,
            pref,
            new_mid_end,
        )];
    }

    let old_mid = &old_lines[pref..old_mid_end];
    let new_mid = &new_lines[pref..new_mid_end];
    let old_hashes: Vec<u64> = old_mid.iter().map(|l| hash_line(l)).collect();
    let new_hashes: Vec<u64> = new_mid.iter().map(|l| hash_line(l)).collect();

    let Some(ops) = myers_diff_ops(old_mid, &old_hashes, new_mid, &new_hashes) else {
        return vec![build_hunk_edit(
            &old_lines,
            old_ends_with_nl,
            &new_lines,
            pref,
            old_mid_end,
            pref,
            new_mid_end,
        )];
    };

    let mut edits = Vec::new();
    let mut old_cursor = pref;
    let mut new_cursor = pref;
    let mut hunk_old_start = None;
    let mut hunk_new_start = None;

    for op in ops {
        match op {
            DiffOp::Equal => {
                if let (Some(so), Some(sn)) = (hunk_old_start.take(), hunk_new_start.take()) {
                    edits.push(build_hunk_edit(
                        &old_lines,
                        old_ends_with_nl,
                        &new_lines,
                        so,
                        old_cursor,
                        sn,
                        new_cursor,
                    ));
                }
                old_cursor += 1;
                new_cursor += 1;
            }
            DiffOp::Delete(_) => {
                hunk_old_start.get_or_insert(old_cursor);
                hunk_new_start.get_or_insert(new_cursor);
                old_cursor += 1;
            }
            DiffOp::Insert(_) => {
                hunk_old_start.get_or_insert(old_cursor);
                hunk_new_start.get_or_insert(new_cursor);
                new_cursor += 1;
            }
        }
    }
    if let (Some(so), Some(sn)) = (hunk_old_start, hunk_new_start) {
        edits.push(build_hunk_edit(
            &old_lines,
            old_ends_with_nl,
            &new_lines,
            so,
            old_cursor,
            sn,
            new_cursor,
        ));
    }

    edits
}

/// Applies non-overlapping [`LineEdit`] values produced by [`diff_line_edits`] or [`format_range`]
#[must_use]
pub fn apply_line_edits(text: &str, edits: &[LineEdit]) -> String {
    if edits.is_empty() {
        return text.to_owned();
    }
    let mut line_starts = vec![0_usize];
    for (idx, byte) in text.bytes().enumerate() {
        if byte == b'\n' {
            line_starts.push(idx + 1);
        }
    }
    let pos_to_byte = |line: u32, col: usize| -> usize {
        let idx = line as usize;
        let base = line_starts.get(idx).copied().unwrap_or(text.len());
        (base + col).min(text.len())
    };
    let mut out = String::with_capacity(text.len());
    let mut copied = 0_usize;
    for edit in edits {
        let start = pos_to_byte(edit.start_line, edit.start_col);
        let end = pos_to_byte(edit.end_line, edit.end_col);
        if start >= copied && start <= end {
            out.push_str(&text[copied..start]);
            out.push_str(&edit.new_text);
            copied = end;
        }
    }
    out.push_str(&text[copied..]);
    out
}

/// Formats declarations/statements overlapping 0-based `[start_line, end_line)` and returns minimal line edits
///
/// # Errors
/// Returns `line:column: message` on syntax errors, lost comments, or non-convergence
#[expect(
    clippy::needless_pass_by_value,
    reason = "matches existing by-value FmtConfig API"
)]
pub fn format_range(
    text: &str,
    config: FmtConfig,
    start_line: u32,
    end_line: u32,
) -> Result<Vec<LineEdit>, String> {
    if start_line >= end_line {
        return Ok(Vec::new());
    }
    let source = fmt::normalize_line_ends(text);
    let partial = fmt::format_with_range(&source, &config, Some((start_line, end_line)))?;
    let edits = diff_line_edits(&source, &partial);
    Ok(edits
        .into_iter()
        .filter(|edit| {
            if edit.start_line == edit.end_line {
                edit.start_line >= start_line && edit.start_line < end_line
            } else {
                edit.end_line > start_line && edit.start_line < end_line
            }
        })
        .collect())
}
