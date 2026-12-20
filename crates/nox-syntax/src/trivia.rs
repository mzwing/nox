//! Comments, blank lines, parentheses and node ends kept for formatting, ported from
//! `syntax/trivia.nra`

use std::{fmt, hint};

use rustc_hash::{FxBuildHasher, FxHashMap, FxHashSet};

use crate::ast::{NodeId, Pos};
use crate::line_index::LineIndex;

/// Anchor tag byte for parentheses around a `for await` iterable expression
pub const FOR_AWAIT_PAREN_TAG: u8 = b'p';

/// Packed 64-bit anchor key identifying an AST node, source slot, or file scope
///
/// Layout: top byte is the tag (`F`, `e`, `q`, `n`, `c`, `U`, or an ASCII pos tag); for `U` (`uses`
/// element), payload is 20-bit line + 20-bit column + 16-bit element index; for pos tags, 28-bit
/// line + 28-bit column; for id/comment tags, the raw integer id or comment index
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(transparent)]
pub struct TriviaKey(u64);

impl TriviaKey {
    /// Sentinel key representing the file root scope
    pub const FILE: Self = Self((b'F' as u64) << 56);

    /// Packs a single-byte source-slot `tag` and 1-based `pos` into a 64-bit key
    #[must_use]
    pub const fn pos(tag: u8, pos: Pos) -> Self {
        let line = (pos.line.cast_unsigned() as u64) & 0x0fff_ffff;
        let column = (pos.column.cast_unsigned() as u64) & 0x0fff_ffff;
        Self(((tag as u64) << 56) | (line << 28) | column)
    }

    /// Packs a `uses` clause owner position and 0-based effect index into a `U`-tagged key
    #[must_use]
    pub const fn uses_effect(owner: Pos, position: usize) -> Self {
        let line = (owner.line.cast_unsigned() as u64) & 0xf_ffff;
        let column = (owner.column.cast_unsigned() as u64) & 0xf_ffff;
        let index = (position as u64) & 0xffff;
        Self(((b'U' as u64) << 56) | (line << 36) | (column << 16) | index)
    }

    /// Builds an `e`-tagged key for an AST `NodeId`
    #[must_use]
    pub const fn id(id: NodeId) -> Self {
        Self::with_node_id(b'e', id)
    }

    /// Builds a `q`-tagged key for a `requires` contract clause keyed by its expression id
    #[must_use]
    pub const fn requires(id: NodeId) -> Self {
        Self::with_node_id(b'q', id)
    }

    /// Builds an `n`-tagged key for an `ensures` contract clause keyed by its pattern id
    #[must_use]
    pub const fn ensures(id: NodeId) -> Self {
        Self::with_node_id(b'n', id)
    }

    /// Builds a `c`-tagged key identifying a comment by its index in `Trivia::comments`
    #[must_use]
    pub const fn comment(index: usize) -> Self {
        Self(((b'c' as u64) << 56) | ((index as u64) & 0x00ff_ffff_ffff_ffff))
    }

    /// Returns the top-byte discriminant identifying this key's anchor kind
    #[must_use]
    pub const fn tag(self) -> u8 {
        (self.0 >> 56) as u8
    }

    const fn with_node_id(tag: u8, id: NodeId) -> Self {
        Self(((tag as u64) << 56) | (id.cast_unsigned() as u64))
    }

    const fn node_id(self) -> NodeId {
        let low = (self.0 & 0xffff_ffff) as u32;
        low.cast_signed()
    }
}

impl fmt::Display for TriviaKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.tag() {
            b'F' => f.write_str("file"),
            tag @ (b'e' | b'q' | b'n') => write!(f, "{}{}", tag as char, self.node_id()),
            b'c' => write!(f, "c{}", self.0 & 0x00ff_ffff_ffff_ffff),
            b'U' => {
                let line = ((self.0 >> 36) & 0xf_ffff) as i32;
                let column = ((self.0 >> 16) & 0xf_ffff) as i32;
                let position = (self.0 & 0xffff) as usize;
                write!(f, "u{line}:{column}.{position}")
            }
            tag => {
                let line = ((self.0 >> 28) & 0x0fff_ffff) as i32;
                let column = (self.0 & 0x0fff_ffff) as i32;
                write!(f, "{}{line}:{column}", tag as char)
            }
        }
    }
}

/// Syntactic form of a lexed comment
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CommentKind {
    /// Single-line `//` comment
    Line,
    /// Delimited `/* ... */` block comment
    Block,
    /// Documentation `///` comment
    Doc,
}

/// Position of an attached comment relative to its anchor node
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Placement {
    /// Placed immediately before the anchor node
    Leading,
    /// Placed on the same line after the anchor node
    Trailing,
    /// Placed inside an anchor container with no child node to attach to
    Dangling,
}

/// Single comment extracted by the lexer with its source span
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Comment {
    /// Whether this comment is a line, block, or doc comment
    pub kind: CommentKind,
    /// Raw comment text including its delimiters
    pub text: String,
    /// Inclusive 1-based start position of the comment
    pub pos: Pos,
    /// Exclusive 1-based end position of the comment
    pub end: Pos,
    /// True when only whitespace precedes the comment on its starting line
    pub own_line: bool,
}

/// Link binding a comment index to an anchor with a placement role
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Attached {
    /// Index into `Trivia::comments`
    pub comment: usize,
    /// Whether the comment leads, trails, or dangles inside the anchor
    pub placement: Placement,
}

/// Formatting trivia attached to a parsed file
#[derive(Clone, Debug)]
pub struct Trivia {
    /// All comments found in source order
    pub comments: Vec<Comment>,
    /// Comments attached to each anchor key
    pub attached: FxHashMap<TriviaKey, Vec<Attached>>,
    /// Anchor keys preceded by at least one blank line
    pub blank_before: FxHashSet<TriviaKey>,
    /// Expression node ids wrapped in explicit source parentheses
    pub parenthesized: FxHashSet<NodeId>,
    /// Recorded exclusive end position for each anchor key
    pub ends: FxHashMap<TriviaKey, Pos>,
}

/// Span record emitted by the parser for a single trivia anchor
#[derive(Clone, Copy, Debug)]
pub struct NodeRecord {
    /// Anchor key identifying the node or syntax slot
    pub key: TriviaKey,
    /// Inclusive 1-based start position (including outer parentheses once grown)
    pub start: Pos,
    /// Exclusive 1-based end position (including outer parentheses once grown)
    pub end: Pos,
}

/// Mutable state populated by the parser while recording spans and parenthesization
#[derive(Clone, Debug)]
pub struct Collector {
    /// Whether trivia recording is active for this parse
    pub enabled: bool,
    /// Node spans recorded in parser post-order
    pub records: Vec<NodeRecord>,
    /// Maps each recorded anchor key to its index in `records`
    pub record_index: FxHashMap<TriviaKey, usize>,
    /// Expression node ids wrapped in explicit source parentheses
    pub parenthesized: FxHashSet<NodeId>,
    /// Inner unparenthesized span saved the first time a record grows for enclosing parens
    pub inside_parens: FxHashMap<TriviaKey, NodeRecord>,
    /// Keys of ternary expressions rewritten into `if` value blocks
    pub converted_keys: FxHashSet<TriviaKey>,
    /// Maps each rewritten ternary key to its replacement `w`-tagged `if` anchor
    pub converted_anchors: FxHashMap<TriviaKey, TriviaKey>,
    /// Identifier keys discarded when promoted into struct or map literals
    pub dropped_keys: FxHashSet<TriviaKey>,
    /// Exclusive end positions of binary operator tokens
    pub operator_ends: FxHashSet<Pos>,
    /// Inclusive start positions of binary operator tokens
    pub operator_starts: FxHashSet<Pos>,
}

/// Creates a trivia collector, inactive when `enabled` is false
#[must_use]
pub fn create_collector(enabled: bool) -> Collector {
    Collector {
        enabled,
        records: Vec::new(),
        record_index: FxHashMap::default(),
        parenthesized: FxHashSet::default(),
        inside_parens: FxHashMap::default(),
        converted_keys: FxHashSet::default(),
        converted_anchors: FxHashMap::default(),
        dropped_keys: FxHashSet::default(),
        operator_ends: FxHashSet::default(),
        operator_starts: FxHashSet::default(),
    }
}

impl Collector {
    pub(crate) fn reserve_for_source(&mut self, source_len: usize) {
        let estimated_nodes = source_len / 12 + 4;
        self.records.reserve(estimated_nodes);
        self.record_index.reserve(estimated_nodes);
    }
}

const fn is_before(left: Pos, right: Pos) -> bool {
    left.line < right.line || (left.line == right.line && left.column < right.column)
}

const fn is_same_pos(left: Pos, right: Pos) -> bool {
    left.line == right.line && left.column == right.column
}

/// Records `[start, end)` for `key`, expanding an existing entry and saving its inner span when wrapped in parentheses
pub fn note_node(collector: &mut Collector, key: TriviaKey, start: Pos, end: Pos) {
    if let Some(&index) = collector.record_index.get(&key) {
        let old = collector.records[index];
        let grows = !is_before(old.start, start) && !is_before(end, old.end);
        let changes = !is_same_pos(old.start, start) || !is_same_pos(old.end, end);
        if grows && changes {
            collector.inside_parens.entry(key).or_insert(old);
            collector.records[index] = NodeRecord { key, start, end };
        }
        return;
    }
    let index = collector.records.len();
    collector.record_index.insert(key, index);
    collector.records.push(NodeRecord { key, start, end });
}

struct RecordTree {
    child_lists: Vec<Vec<usize>>,
    root_children: Vec<usize>,
}

fn build_tree(records: &[NodeRecord]) -> RecordTree {
    let mut child_lists = Vec::with_capacity(records.len());
    let mut stack: Vec<usize> = Vec::new();
    for (index, record) in records.iter().enumerate() {
        // Records arrive in post order, so pending entries at or after record.start belong inside it
        let mut split = stack.len();
        while split > 0 && !is_before(records[stack[split - 1]].start, record.start) {
            split -= 1;
        }
        let children = stack.split_off(split);
        child_lists.push(children);
        stack.push(index);
    }
    RecordTree {
        child_lists,
        root_children: stack,
    }
}

const fn is_space(character: char) -> bool {
    matches!(character, ' ' | '\t' | '\r')
}

const fn is_space_byte(byte: u8) -> bool {
    matches!(byte, b' ' | b'\t' | b'\r')
}

#[inline]
fn line_at<'a>(source: &'a str, line_index: &LineIndex, line: i32) -> Option<(usize, &'a str)> {
    let index = usize::try_from(line - 1).ok()?;
    if index >= line_index.line_count() {
        return None;
    }
    Some((index, line_index.line_text(source, index)))
}

fn build_blank_line_bits(source: &str, line_index: &LineIndex) -> Vec<u64> {
    let count = line_index.line_count();
    let mut bits = vec![0_u64; count.div_ceil(64)];
    for line in 0..count {
        if line_index
            .line_text(source, line)
            .bytes()
            .all(is_space_byte)
        {
            bits[line / 64] |= 1_u64 << (line % 64);
        }
    }
    bits
}

#[inline]
fn has_blank_line_between(blank_bits: &[u64], from_line: i32, to_line: i32) -> bool {
    if from_line + 1 >= to_line {
        return false;
    }
    let start = usize::try_from(from_line).unwrap_or(0);
    let end = usize::try_from(to_line - 1).unwrap_or(0);
    let mut line = start;
    while line < end {
        let word_idx = line / 64;
        let Some(&word) = blank_bits.get(word_idx) else {
            break;
        };
        let bit_start = line % 64;
        let word_end = ((word_idx + 1) * 64).min(end);
        let len = word_end - line;
        let mask = if len >= 64 {
            u64::MAX
        } else {
            ((1_u64 << len) - 1) << bit_start
        };
        if (word & mask) != 0 {
            return true;
        }
        line = word_end;
    }
    false
}

fn ends_line(source: &str, line_index: &LineIndex, comment: &Comment) -> bool {
    if matches!(comment.kind, CommentKind::Line | CommentKind::Doc) {
        return true;
    }
    let Some((idx, text)) = line_at(source, line_index, comment.end.line) else {
        return true;
    };
    let skip = usize::try_from(comment.end.column - 1).unwrap_or(0);
    if hint::likely(line_index.is_line_ascii(idx)) {
        return text
            .as_bytes()
            .get(skip..)
            .is_none_or(|rest| rest.iter().copied().all(is_space_byte));
    }
    text.chars().skip(skip).all(is_space)
}

fn follows_open_bracket(source: &str, line_index: &LineIndex, comment: &Comment) -> bool {
    let Some((idx, text)) = line_at(source, line_index, comment.pos.line) else {
        return false;
    };
    let count = usize::try_from(comment.pos.column - 1).unwrap_or(0);
    if hint::likely(line_index.is_line_ascii(idx)) {
        let bytes = text.as_bytes();
        let end = count.min(bytes.len());
        return bytes[..end]
            .iter()
            .rev()
            .copied()
            .find(|&b| !is_space_byte(b))
            .is_some_and(|b| b == b'[' || b == b'(');
    }
    text.chars()
        .take(count)
        .filter(|&ch| !is_space(ch))
        .last()
        .is_some_and(|ch| ch == '[' || ch == '(')
}

fn is_followed_by_closer(source: &str, line_index: &LineIndex, comment: &Comment) -> bool {
    let Some((idx, text)) = line_at(source, line_index, comment.end.line) else {
        return false;
    };
    let skip = usize::try_from(comment.end.column - 1).unwrap_or(0);
    if hint::likely(line_index.is_line_ascii(idx)) {
        return text
            .as_bytes()
            .get(skip..)
            .and_then(|rest| rest.iter().copied().find(|&b| !is_space_byte(b)))
            .is_some_and(|b| matches!(b, b',' | b')' | b']' | b'}' | b';'));
    }
    text.chars()
        .skip(skip)
        .find(|&ch| !is_space(ch))
        .is_some_and(|ch| matches!(ch, ',' | ')' | ']' | '}' | ';'))
}

fn is_followed_by_operator(
    source: &str,
    line_index: &LineIndex,
    comment: &Comment,
    following: Pos,
) -> bool {
    let Some((idx, text)) = line_at(source, line_index, comment.end.line) else {
        return false;
    };
    if hint::likely(line_index.is_line_ascii(idx)) {
        let bytes = text.as_bytes();
        let mut index = usize::try_from(comment.end.column - 1).unwrap_or(0);
        while index < bytes.len() {
            let byte = bytes[index];
            if is_space_byte(byte) {
                index += 1;
                continue;
            }
            if byte == b'/' && index + 1 < bytes.len() && bytes[index + 1] == b'*' {
                index += 2;
                while index < bytes.len() && !(bytes[index - 1] == b'*' && bytes[index] == b'/') {
                    index += 1;
                }
                index += 1;
                continue;
            }
            if byte == b'/' && index + 1 < bytes.len() && bytes[index + 1] == b'/' {
                return false;
            }
            let mut is_operator = matches!(
                byte,
                b'+' | b'-' | b'*' | b'/' | b'%' | b'&' | b'|' | b'^' | b'<' | b'>'
            );
            if !is_operator && (byte == b'=' || byte == b'!') {
                is_operator = index + 1 < bytes.len() && bytes[index + 1] == b'=';
            }
            let col = i32::try_from(index + 1).unwrap_or(i32::MAX);
            return is_operator
                && is_before(
                    Pos {
                        line: comment.end.line,
                        column: col,
                    },
                    following,
                );
        }
        return false;
    }
    let characters: Vec<char> = text.chars().collect();
    let mut index = usize::try_from(comment.end.column - 1).unwrap_or(0);
    while index < characters.len() {
        let character = characters[index];
        if is_space(character) {
            index += 1;
            continue;
        }
        if character == '/' && index + 1 < characters.len() && characters[index + 1] == '*' {
            index += 2;
            while index < characters.len()
                && !(characters[index - 1] == '*' && characters[index] == '/')
            {
                index += 1;
            }
            index += 1;
            continue;
        }
        if character == '/' && index + 1 < characters.len() && characters[index + 1] == '/' {
            return false;
        }
        let mut is_operator = "+-*/%&|^<>".contains(character);
        if !is_operator && (character == '=' || character == '!') {
            is_operator = index + 1 < characters.len() && characters[index + 1] == '=';
        }
        let col = i32::try_from(index + 1).unwrap_or(i32::MAX);
        return is_operator
            && is_before(
                Pos {
                    line: comment.end.line,
                    column: col,
                },
                following,
            );
    }
    false
}

fn follows_binary_operator(
    source: &str,
    line_index: &LineIndex,
    comment: &Comment,
    operator_ends: &FxHashSet<Pos>,
) -> bool {
    let Some((idx, text)) = line_at(source, line_index, comment.pos.line) else {
        return false;
    };
    let count = usize::try_from(comment.pos.column - 1).unwrap_or(0);
    let last_non_space = if hint::likely(line_index.is_line_ascii(idx)) {
        let bytes = text.as_bytes();
        let end = count.min(bytes.len());
        bytes[..end].iter().rposition(|&b| !is_space_byte(b))
    } else {
        let mut found = None;
        for (char_idx, ch) in text.chars().take(count).enumerate() {
            if !is_space(ch) {
                found = Some(char_idx);
            }
        }
        found
    };
    let Some(index) = last_non_space else {
        return false;
    };
    let col = i32::try_from(index + 2).unwrap_or(i32::MAX);
    operator_ends.contains(&Pos {
        line: comment.pos.line,
        column: col,
    })
}

fn is_before_binary_operator(
    source: &str,
    line_index: &LineIndex,
    position: Pos,
    operator_starts: &FxHashSet<Pos>,
) -> bool {
    let Some((idx, text)) = line_at(source, line_index, position.line) else {
        return false;
    };
    let skip = usize::try_from(position.column - 1).unwrap_or(0);
    if hint::likely(line_index.is_line_ascii(idx)) {
        let bytes = text.as_bytes();
        if let Some(rest) = bytes.get(skip..) {
            for (offset, &byte) in rest.iter().enumerate() {
                if !is_space_byte(byte) {
                    let col = i32::try_from(skip + offset + 1).unwrap_or(i32::MAX);
                    return operator_starts.contains(&Pos {
                        line: position.line,
                        column: col,
                    });
                }
            }
        }
        let col = i32::try_from(bytes.len() + 1).unwrap_or(i32::MAX);
        return operator_starts.contains(&Pos {
            line: position.line,
            column: col,
        });
    }
    for (offset, ch) in text.chars().skip(skip).enumerate() {
        if !is_space(ch) {
            let col = i32::try_from(skip + offset + 1).unwrap_or(i32::MAX);
            return operator_starts.contains(&Pos {
                line: position.line,
                column: col,
            });
        }
    }
    let col = i32::try_from(text.chars().count() + 1).unwrap_or(i32::MAX);
    operator_starts.contains(&Pos {
        line: position.line,
        column: col,
    })
}

fn is_only_space_between(
    source: &str,
    line_index: &LineIndex,
    comment: &Comment,
    next: &Comment,
) -> bool {
    let Some((idx, text)) = line_at(source, line_index, comment.end.line) else {
        return true;
    };
    let start = usize::try_from(comment.end.column - 1).unwrap_or(0);
    let end = usize::try_from(next.pos.column - 1).unwrap_or(0);
    if hint::likely(line_index.is_line_ascii(idx)) {
        let bytes = text.as_bytes();
        let lo = start.min(bytes.len());
        let hi = end.min(bytes.len()).max(lo);
        return bytes[lo..hi].iter().copied().all(is_space_byte);
    }
    text.chars()
        .skip(start)
        .take(end.saturating_sub(start))
        .all(is_space)
}

fn ends_line_after_comments(
    source: &str,
    line_index: &LineIndex,
    comments: &[Comment],
    mut index: usize,
) -> bool {
    loop {
        let comment = &comments[index];
        if ends_line(source, line_index, comment)
            || is_followed_by_closer(source, line_index, comment)
        {
            return true;
        }
        if index + 1 < comments.len() {
            let next = &comments[index + 1];
            if next.pos.line == comment.end.line
                && !is_before(next.pos, comment.end)
                && is_only_space_between(source, line_index, comment, next)
            {
                index += 1;
                continue;
            }
        }
        return false;
    }
}

fn is_before_closer(
    source: &str,
    line_index: &LineIndex,
    comments: &[Comment],
    index: usize,
) -> bool {
    let mut line = comments[index].end.line;
    let mut column = comments[index].end.column;
    let mut next = index + 1;
    let mut cached_line = -1;
    let mut cached_ascii = true;
    let mut characters: Vec<char> = Vec::new();
    while let Some((idx, text)) = line_at(source, line_index, line) {
        if line != cached_line {
            cached_ascii = line_index.is_line_ascii(idx);
            if !cached_ascii {
                characters = text.chars().collect();
            }
            cached_line = line;
        }
        let col_idx = usize::try_from(column - 1).unwrap_or(0);
        let line_len = if hint::likely(cached_ascii) {
            text.len()
        } else {
            characters.len()
        };
        if col_idx >= line_len {
            line += 1;
            column = 1;
            continue;
        }
        if next < comments.len()
            && comments[next].pos.line == line
            && comments[next].pos.column == column
        {
            line = comments[next].end.line;
            column = comments[next].end.column;
            next += 1;
            continue;
        }
        if hint::likely(cached_ascii) {
            let byte = text.as_bytes()[col_idx];
            if is_space_byte(byte) || byte == b',' {
                column += 1;
                continue;
            }
            return matches!(byte, b')' | b']' | b'}');
        }
        let character = characters[col_idx];
        if is_space(character) || character == ',' {
            column += 1;
            continue;
        }
        return matches!(character, ')' | ']' | '}');
    }
    false
}

fn get_inner_ranges(
    records: &[NodeRecord],
    tree: &RecordTree,
    inside_parens: &FxHashMap<TriviaKey, NodeRecord>,
    converted_keys: &FxHashSet<TriviaKey>,
) -> Vec<NodeRecord> {
    let mut inner: Vec<NodeRecord> = Vec::with_capacity(records.len());
    for (index, &record) in records.iter().enumerate() {
        if converted_keys.contains(&record.key) || record.key.tag() != b'e' {
            inner.push(record);
            continue;
        }
        let (mut start, mut end) = inside_parens
            .get(&record.key)
            .map_or((record.start, record.end), |old| (old.start, old.end));
        let children = &tree.child_lists[index];
        if let Some(&first) = children.first()
            && is_same_pos(records[first].start, start)
        {
            start = inner[first].start;
        }
        if let Some(&last) = children.last()
            && is_same_pos(records[last].end, end)
        {
            end = inner[last].end;
        }
        inner.push(NodeRecord {
            key: record.key,
            start,
            end,
        });
    }
    inner
}

fn add_attached(
    attached: &mut FxHashMap<TriviaKey, Vec<Attached>>,
    key: TriviaKey,
    comment: usize,
    placement: Placement,
) {
    attached
        .entry(key)
        .or_default()
        .push(Attached { comment, placement });
}

struct AttachContext<'a> {
    records: &'a [NodeRecord],
    tree: &'a RecordTree,
    comments: &'a [Comment],
    source: &'a str,
    line_index: &'a LineIndex,
    inner: &'a [NodeRecord],
    operator_ends: &'a FxHashSet<Pos>,
    operator_starts: &'a FxHashSet<Pos>,
}

fn attach_comments(ctx: &AttachContext<'_>) -> FxHashMap<TriviaKey, Vec<Attached>> {
    let AttachContext {
        records,
        tree,
        comments,
        source,
        line_index,
        inner,
        operator_ends,
        operator_starts,
    } = *ctx;
    let mut attached: FxHashMap<TriviaKey, Vec<Attached>> = FxHashMap::default();
    let mut previous_leading: Option<TriviaKey> = None;
    let mut previous_trailing: Option<TriviaKey> = None;
    for (comment_index, comment) in comments.iter().enumerate() {
        let mut scope_key = TriviaKey::FILE;
        let mut children = tree.root_children.as_slice();
        loop {
            let mut next_children = None;
            for &child in children {
                let record = &inner[child];
                if !is_before(comment.pos, record.start) && !is_before(record.end, comment.end) {
                    scope_key = record.key;
                    next_children = Some(tree.child_lists[child].as_slice());
                    break;
                }
            }
            if let Some(sub) = next_children {
                children = sub;
            } else {
                break;
            }
        }
        let mut preceding: Option<TriviaKey> = None;
        let mut preceding_child = 0_usize;
        let mut following: Option<TriviaKey> = None;
        let mut following_start = Pos::default();
        let mut is_in_preceding_parens = false;
        let mut is_in_following_parens = false;
        for &child in children {
            let record = &inner[child];
            if !is_before(comment.pos, record.end) {
                if record.key.tag() == b'@' {
                    continue;
                }
                if record.key.tag() == FOR_AWAIT_PAREN_TAG {
                    preceding = None;
                    continue;
                }
                preceding = Some(record.key);
                preceding_child = child;
                is_in_preceding_parens = !is_before(records[child].end, comment.end)
                    && !is_same_pos(records[child].end, record.end);
            } else if following.is_none() && !is_before(record.start, comment.end) {
                following = Some(record.key);
                following_start = record.start;
                is_in_following_parens = is_before(records[child].start, comment.pos);
            }
        }
        if following.is_some()
            && !is_in_preceding_parens
            && is_before_closer(source, line_index, comments, comment_index)
        {
            following = None;
        }
        if let Some(follow_key) = following
            && (Some(follow_key) == previous_leading
                || is_in_following_parens
                || follows_open_bracket(source, line_index, comment))
        {
            add_attached(&mut attached, follow_key, comment_index, Placement::Leading);
        } else if comment.own_line {
            let stays_behind = is_in_preceding_parens
                && preceding.is_some()
                && preceding == previous_trailing
                && matches!(comment.kind, CommentKind::Block)
                && !is_before_binary_operator(
                    source,
                    line_index,
                    records[preceding_child].end,
                    operator_starts,
                );
            if let Some(follow_key) = following
                && !stays_behind
            {
                add_attached(&mut attached, follow_key, comment_index, Placement::Leading);
            } else if let Some(prec_key) = preceding {
                add_attached(&mut attached, prec_key, comment_index, Placement::Trailing);
            } else {
                add_attached(&mut attached, scope_key, comment_index, Placement::Dangling);
            }
        } else if ends_line_after_comments(source, line_index, comments, comment_index) {
            if let Some(follow_key) = following
                && (Some(follow_key) == previous_leading
                    || (preceding.is_some()
                        && !is_same_pos(records[preceding_child].end, inner[preceding_child].end)
                        && follows_binary_operator(source, line_index, comment, operator_ends)))
            {
                add_attached(&mut attached, follow_key, comment_index, Placement::Leading);
            } else if let Some(prec_key) = preceding {
                add_attached(&mut attached, prec_key, comment_index, Placement::Trailing);
            } else if let Some(follow_key) = following {
                add_attached(&mut attached, follow_key, comment_index, Placement::Leading);
            } else {
                add_attached(&mut attached, scope_key, comment_index, Placement::Dangling);
            }
        } else if let (Some(prec_key), Some(follow_key)) = (preceding, following)
            && is_followed_by_operator(source, line_index, comment, following_start)
        {
            if Some(prec_key) == previous_trailing
                && !is_same_pos(records[preceding_child].end, inner[preceding_child].end)
            {
                add_attached(&mut attached, follow_key, comment_index, Placement::Leading);
            } else {
                add_attached(&mut attached, prec_key, comment_index, Placement::Trailing);
            }
        } else if let Some(follow_key) = following {
            add_attached(&mut attached, follow_key, comment_index, Placement::Leading);
        } else if let Some(prec_key) = preceding {
            add_attached(&mut attached, prec_key, comment_index, Placement::Trailing);
        } else {
            add_attached(&mut attached, scope_key, comment_index, Placement::Dangling);
        }

        previous_trailing = None;
        if let Some(prec_key) = preceding
            && let Some(list) = attached.get(&prec_key)
            && let Some(last) = list.last()
            && last.comment == comment_index
            && matches!(last.placement, Placement::Trailing)
        {
            previous_trailing = Some(prec_key);
        }
        previous_leading = None;
        if let Some(follow_key) = following
            && let Some(list) = attached.get(&follow_key)
            && let Some(last) = list.last()
            && last.comment == comment_index
            && matches!(last.placement, Placement::Leading)
        {
            previous_leading = Some(follow_key);
        }
    }
    attached
}

const fn is_list_key(key: TriviaKey) -> bool {
    matches!(key.tag(), b's' | b'd' | b'x' | b'f' | b'v' | b'a' | b'i')
}

fn get_trailing_end_line(
    record: &NodeRecord,
    attached: &FxHashMap<TriviaKey, Vec<Attached>>,
    comments: &[Comment],
) -> i32 {
    let mut end_line = record.end.line;
    if let Some(list) = attached.get(&record.key) {
        for item in list {
            if matches!(item.placement, Placement::Trailing) {
                end_line = end_line.max(comments[item.comment].end.line);
            }
        }
    }
    end_line
}

fn find_blank_lines(
    records: &[NodeRecord],
    tree: &RecordTree,
    attached: &FxHashMap<TriviaKey, Vec<Attached>>,
    comments: &[Comment],
    blank_bits: &[u64],
) -> FxHashSet<TriviaKey> {
    let mut blank = FxHashSet::default();
    mark_blank_lines(
        &mut blank,
        records,
        &tree.root_children,
        attached,
        comments,
        blank_bits,
    );
    for children in &tree.child_lists {
        mark_blank_lines(
            &mut blank, records, children, attached, comments, blank_bits,
        );
    }
    blank
}

fn mark_blank_lines(
    blank: &mut FxHashSet<TriviaKey>,
    records: &[NodeRecord],
    siblings: &[usize],
    attached: &FxHashMap<TriviaKey, Vec<Attached>>,
    comments: &[Comment],
    blank_bits: &[u64],
) {
    let mut previous_line = 0;
    for &sibling in siblings {
        let record = &records[sibling];
        if let Some(list) = attached.get(&record.key) {
            for item in list {
                if matches!(item.placement, Placement::Leading) {
                    let comment = &comments[item.comment];
                    if previous_line > 0
                        && has_blank_line_between(blank_bits, previous_line, comment.pos.line)
                    {
                        blank.insert(TriviaKey::comment(item.comment));
                    }
                    previous_line = comment.end.line;
                }
            }
        }
        if previous_line > 0
            && is_list_key(record.key)
            && has_blank_line_between(blank_bits, previous_line, record.start.line)
        {
            blank.insert(record.key);
        }
        previous_line = get_trailing_end_line(record, attached, comments);
    }
}

#[must_use]
pub(crate) fn build_trivia_owned(
    mut collector: Collector,
    comments: Vec<Comment>,
    source: &str,
    line_index: &LineIndex,
) -> Trivia {
    if !collector.dropped_keys.is_empty() {
        collector
            .records
            .retain(|record| !collector.dropped_keys.contains(&record.key));
    }
    let tree = build_tree(&collector.records);
    let inner = get_inner_ranges(
        &collector.records,
        &tree,
        &collector.inside_parens,
        &collector.converted_keys,
    );
    let mut attached = attach_comments(&AttachContext {
        records: &collector.records,
        tree: &tree,
        comments: &comments,
        source,
        line_index,
        inner: &inner,
        operator_ends: &collector.operator_ends,
        operator_starts: &collector.operator_starts,
    });
    for (&key, &anchor) in &collector.converted_anchors {
        if let Some(moved) = attached.remove(&key) {
            attached.insert(anchor, moved);
            attached.insert(key, Vec::new());
        }
    }
    let blank_bits = build_blank_line_bits(source, line_index);
    let blank_before =
        find_blank_lines(&collector.records, &tree, &attached, &comments, &blank_bits);
    let mut ends = FxHashMap::with_capacity_and_hasher(collector.records.len(), FxBuildHasher);
    for record in &collector.records {
        ends.insert(record.key, record.end);
    }
    Trivia {
        comments,
        attached,
        blank_before,
        parenthesized: collector.parenthesized,
        ends,
    }
}

/// Resolves comment attachments, blank lines, and node ends from collected spans and lexed comments
#[must_use]
pub fn build_trivia(collector: &Collector, comments: Vec<Comment>, source: &str) -> Trivia {
    let line_index = LineIndex::new(source);
    build_trivia_owned(collector.clone(), comments, source, &line_index)
}

/// Checks that every comment in `trivia.comments` is attached exactly once, returning the first violation
#[must_use]
pub fn check_attached(trivia: &Trivia) -> Option<String> {
    let mut counts = vec![0_usize; trivia.comments.len()];
    for list in trivia.attached.values() {
        for item in list {
            counts[item.comment] += 1;
        }
    }
    for (index, &count) in counts.iter().enumerate() {
        if count != 1 {
            let comment = &trivia.comments[index];
            return Some(format!(
                "comment {index} at {}:{} is attached {count} times",
                comment.pos.line, comment.pos.column
            ));
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use rustc_hash::FxHashSet;

    use super::TriviaKey;
    use crate::ast::Pos;

    #[test]
    fn trivia_key_formats_and_distinguishes_all_anchor_kinds() {
        let pos = Pos {
            line: 12,
            column: 345,
        };
        let keys = [
            (TriviaKey::FILE, "file"),
            (TriviaKey::pos(b's', pos), "s12:345"),
            (TriviaKey::pos(b'u', pos), "u12:345"),
            (TriviaKey::uses_effect(pos, 0), "u12:345.0"),
            (TriviaKey::uses_effect(pos, 7), "u12:345.7"),
            (TriviaKey::id(-1), "e-1"),
            (TriviaKey::id(42), "e42"),
            (TriviaKey::requires(42), "q42"),
            (TriviaKey::ensures(42), "n42"),
            (TriviaKey::comment(9), "c9"),
        ];
        let mut unique = FxHashSet::default();
        for (key, expected) in keys {
            assert_eq!(key.to_string(), expected);
            assert!(unique.insert(key), "collision on {expected}");
        }
        assert_eq!(TriviaKey::pos(b'@', pos).tag(), b'@');
    }
}
