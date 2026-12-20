//! Comment/trivia helpers and printer context, ported from `tools/fmtprinter.nra`

use std::rc::Rc;

use nox_syntax::arena::{AstArena, ExprId};
use nox_syntax::ast::{Expr, NodeId, Pos, Stmt};
use nox_syntax::line_index::LineIndex;
use nox_syntax::trivia::{Attached, Comment, CommentKind, Placement, Trivia, TriviaKey};
use rustc_hash::{FxHashMap, FxHashSet};
use smol_str::SmolStr;

use crate::doc::{DocArena, DocId, Options};

#[derive(Clone, Copy, Debug)]
pub(crate) struct Settings {
    pub options: Options,
    pub trailing_comma: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum FmtIgnoreKind {
    Ignore,
    IgnoreNextLine,
}

#[must_use]
pub(crate) fn parse_fmt_ignore(text: &str) -> Option<FmtIgnoreKind> {
    let body = text
        .strip_prefix("//")
        .or_else(|| text.strip_prefix("/*").and_then(|s| s.strip_suffix("*/")))?
        .trim_start();
    for (prefix, kind) in [
        ("nox-fmt-ignore-next-line", FmtIgnoreKind::IgnoreNextLine),
        ("nox-fmt-ignore", FmtIgnoreKind::Ignore),
        ("narra-fmt-ignore-next-line", FmtIgnoreKind::IgnoreNextLine),
        ("narra-fmt-ignore", FmtIgnoreKind::Ignore),
    ] {
        if let Some(rest) = body.strip_prefix(prefix)
            && rest
                .bytes()
                .next()
                .is_none_or(|b| !b.is_ascii_alphanumeric() && b != b'-' && b != b'_')
        {
            return Some(kind);
        }
    }
    None
}

#[derive(Debug)]
pub(crate) struct PrintContext<'a> {
    pub source: &'a str,
    pub ast: &'a AstArena,
    pub trivia: &'a Trivia,
    pub settings: Settings,
    pub line_index: LineIndex,
    pub comment_starts: Vec<usize>,
    pub comment_ends: Vec<usize>,
    /// 0-based `[start, end)` line filter for range formatting
    pub range_lines: Option<(u32, u32)>,
}

impl<'a> PrintContext<'a> {
    #[must_use]
    pub(crate) fn new(
        source: &'a str,
        ast: &'a AstArena,
        trivia: &'a Trivia,
        settings: Settings,
    ) -> Self {
        let line_index = LineIndex::new(source);
        let mut comment_starts = Vec::with_capacity(trivia.comments.len());
        let mut comment_ends = Vec::with_capacity(trivia.comments.len());
        for comment in &trivia.comments {
            comment_starts.push(line_index.pos_to_offset(source, comment.pos));
            comment_ends.push(line_index.pos_to_offset(source, comment.end));
        }
        Self {
            source,
            ast,
            trivia,
            settings,
            line_index,
            comment_starts,
            comment_ends,
            range_lines: None,
        }
    }

    #[must_use]
    pub(crate) const fn with_range(mut self, start_line: u32, end_line: u32) -> Self {
        self.range_lines = Some((start_line, end_line));
        self
    }
}

#[derive(Clone, Debug)]
pub(crate) struct Printer<'a> {
    pub ctx: &'a PrintContext<'a>,
    overrides: Option<Rc<FxHashMap<TriviaKey, Vec<Attached>>>>,
}

impl<'a> Printer<'a> {
    #[must_use]
    pub(crate) const fn new(ctx: &'a PrintContext<'a>) -> Self {
        Self {
            ctx,
            overrides: None,
        }
    }

    #[must_use]
    pub(crate) fn offset(&self, pos: Pos) -> usize {
        self.ctx.line_index.pos_to_offset(self.ctx.source, pos)
    }

    #[must_use]
    pub(crate) fn comment_start_before(&self, end: usize) -> Option<usize> {
        let index = self.ctx.comment_ends.partition_point(|&e| e < end);
        if index < self.ctx.comment_ends.len() && self.ctx.comment_ends[index] == end {
            Some(self.ctx.comment_starts[index])
        } else {
            None
        }
    }

    #[must_use]
    pub(crate) fn comment_end_at(&self, start: usize) -> Option<usize> {
        let index = self.ctx.comment_starts.partition_point(|&s| s < start);
        if index < self.ctx.comment_starts.len() && self.ctx.comment_starts[index] == start {
            Some(self.ctx.comment_ends[index])
        } else {
            None
        }
    }

    #[must_use]
    pub(crate) fn skip_trivia_backward(&self, offset: usize) -> usize {
        let bytes = self.ctx.source.as_bytes();
        let mut index = offset.min(bytes.len());
        while index > 0 {
            if let Some(comment_start) = self.comment_start_before(index) {
                index = comment_start;
            } else if is_space_or_newline(bytes[index - 1]) {
                index -= 1;
            } else {
                break;
            }
        }
        index
    }

    #[must_use]
    pub(crate) fn end_offset(&self, key: TriviaKey) -> Option<usize> {
        self.ctx.trivia.ends.get(&key).map(|&pos| self.offset(pos))
    }

    #[must_use]
    pub(crate) fn start_offset(&self, expression: &Expr) -> usize {
        let mut spine = vec![expression];
        let mut current = expression;
        while let Some(child_id) = get_left_child_id(current) {
            let child = &self.ctx.ast[child_id];
            spine.push(child);
            current = child;
        }
        let mut offset = self.offset(current.pos());
        for node in spine.into_iter().rev() {
            let id = node.id();
            if self.ctx.trivia.parenthesized.contains(&id)
                && let Some(end) = self.end_offset(TriviaKey::id(id))
            {
                offset = include_parentheses(self, offset, end);
            }
        }
        offset
    }

    #[must_use]
    pub(crate) fn has_comment_in_parens(&self, expression: &Expr) -> bool {
        let id = expression.id();
        if self.ctx.comment_starts.is_empty() || !self.ctx.trivia.parenthesized.contains(&id) {
            return false;
        }
        let Some(end) = self.end_offset(TriviaKey::id(id)) else {
            return false;
        };
        let start = self.start_offset(expression);
        let index = self.ctx.comment_starts.partition_point(|&s| s < start);
        index < self.ctx.comment_starts.len() && self.ctx.comment_starts[index] < end
    }

    #[must_use]
    pub(crate) fn has_leading_line_comment(&self, expression: &Expr) -> bool {
        if self.ctx.comment_starts.is_empty() {
            return false;
        }
        let mut leaf = expression;
        while let Some(child_id) = get_left_child_id(leaf) {
            leaf = &self.ctx.ast[child_id];
        }
        let bytes = self.ctx.source.as_bytes();
        let mut index = self.offset(leaf.pos());
        while index > 0 {
            if let Some(comment_start) = self.comment_start_before(index) {
                if bytes.get(comment_start + 1) == Some(&b'/') {
                    return true;
                }
                index = comment_start;
                continue;
            }
            if !matches!(bytes[index - 1], b' ' | b'\t' | b'\n' | b'\r' | b'(') {
                break;
            }
            index -= 1;
        }
        false
    }

    #[must_use]
    pub(crate) fn get_attached(&self, anchor: TriviaKey) -> &[Attached] {
        if let Some(ref map) = self.overrides
            && let Some(items) = map.get(&anchor)
        {
            return items;
        }
        self.ctx
            .trivia
            .attached
            .get(&anchor)
            .map_or(&[], Vec::as_slice)
    }

    #[must_use]
    pub(crate) fn has_attached_entry(&self, anchor: TriviaKey) -> bool {
        if let Some(ref map) = self.overrides
            && map.contains_key(&anchor)
        {
            return true;
        }
        self.ctx.trivia.attached.contains_key(&anchor)
    }

    #[must_use]
    pub(crate) fn has_attached_comments(&self, anchor: TriviaKey) -> bool {
        !self.get_attached(anchor).is_empty()
    }

    #[must_use]
    pub(crate) fn has_blank(&self, key: TriviaKey) -> bool {
        self.ctx.trivia.blank_before.contains(&key)
    }

    #[must_use]
    pub(crate) fn has_blank_before(&self, anchor: TriviaKey) -> bool {
        if let Some(first_leading) = self
            .get_attached(anchor)
            .iter()
            .find(|a| a.placement == Placement::Leading)
        {
            return self.has_blank(TriviaKey::comment(first_leading.comment));
        }
        self.has_blank(anchor)
    }

    #[must_use]
    pub(crate) fn has_dangling(&self, anchor: TriviaKey) -> bool {
        self.get_attached(anchor)
            .iter()
            .any(|a| a.placement == Placement::Dangling)
    }

    #[must_use]
    pub(crate) fn has_trailing(&self, anchor: TriviaKey) -> bool {
        self.get_attached(anchor)
            .iter()
            .any(|a| a.placement == Placement::Trailing)
    }

    #[must_use]
    pub(crate) fn has_trailing_line_comment_before(&self, anchor: TriviaKey, limit: usize) -> bool {
        self.get_attached(anchor).iter().any(|attached| {
            let comment = &self.ctx.trivia.comments[attached.comment];
            attached.placement == Placement::Trailing
                && comment.kind != CommentKind::Block
                && self.offset(comment.pos) < limit
        })
    }

    #[must_use]
    pub(crate) fn has_leading(&self, anchor: TriviaKey) -> bool {
        self.get_attached(anchor)
            .iter()
            .any(|a| a.placement == Placement::Leading)
    }

    #[must_use]
    pub(crate) fn has_leading_line_anchor(&self, anchor: TriviaKey) -> bool {
        self.get_attached(anchor).iter().any(|a| {
            a.placement == Placement::Leading
                && self.ctx.trivia.comments[a.comment].kind != CommentKind::Block
        })
    }

    #[must_use]
    pub(crate) fn has_leading_ending_line(&self, anchor: TriviaKey) -> bool {
        self.get_attached(anchor).iter().any(|a| {
            if a.placement != Placement::Leading {
                return false;
            }
            let comment = &self.ctx.trivia.comments[a.comment];
            comment.kind != CommentKind::Block
                || is_newline_after(self.ctx.source, self.offset(comment.end))
        })
    }

    #[must_use]
    pub(crate) fn leading_before(&self, anchor: TriviaKey, offset: usize) -> Vec<usize> {
        self.get_attached(anchor)
            .iter()
            .filter(|a| a.placement == Placement::Leading)
            .filter(|a| self.offset(self.ctx.trivia.comments[a.comment].pos) < offset)
            .map(|a| a.comment)
            .collect()
    }

    fn with_override(&self, key: TriviaKey, items: Vec<Attached>) -> Self {
        self.with_overrides([(key, items)])
    }

    fn with_overrides(
        &self,
        updates: impl IntoIterator<Item = (TriviaKey, Vec<Attached>)>,
    ) -> Self {
        let mut map = self
            .overrides
            .as_ref()
            .map_or_else(FxHashMap::default, |rc| (**rc).clone());
        map.extend(updates);
        Self {
            ctx: self.ctx,
            overrides: Some(Rc::new(map)),
        }
    }

    #[must_use]
    pub(crate) fn take_leading_as_suffixes(
        &self,
        docs: &mut DocArena,
        anchor: TriviaKey,
    ) -> TakenComments<'a> {
        let leading = self.leading_before(anchor, usize::MAX);
        let has_line = leading
            .iter()
            .any(|&idx| self.ctx.trivia.comments[idx].kind != CommentKind::Block);
        if !has_line {
            return TakenComments {
                printer: self.clone(),
                document: DocId::EMPTY,
            };
        }
        let mut parts = Vec::with_capacity(leading.len() + 1);
        for &idx in &leading {
            let comment = &self.ctx.trivia.comments[idx];
            let spaced = space_comment(docs, comment);
            parts.push(docs.line_suffix(spaced));
        }
        parts.push(DocId::BREAK_PARENT);
        TakenComments {
            printer: self.remove_comments(anchor, &leading),
            document: docs.concat(parts),
        }
    }

    #[must_use]
    pub(crate) fn remove_comments(&self, anchor: TriviaKey, removed: &[usize]) -> Self {
        if removed.is_empty() || !self.has_attached_entry(anchor) {
            return self.clone();
        }
        let kept: Vec<Attached> = self
            .get_attached(anchor)
            .iter()
            .copied()
            .filter(|item| !removed.contains(&item.comment))
            .collect();
        self.with_override(anchor, kept)
    }

    #[must_use]
    pub(crate) fn move_line_comments_to_trailing(&self, anchor: TriviaKey) -> Self {
        if self.ctx.trivia.comments.is_empty() || !self.has_attached_entry(anchor) {
            return self.clone();
        }
        let items = self.get_attached(anchor);
        let mut moved = Vec::with_capacity(items.len());
        let mut has_moved = false;
        for &item in items {
            let comment = &self.ctx.trivia.comments[item.comment];
            let end_offset = self.offset(comment.end);
            let shares_line = comment.kind == CommentKind::Block
                && !is_newline_after(self.ctx.source, end_offset);
            if item.placement == Placement::Leading && (!shares_line || has_moved) {
                has_moved = true;
                moved.push(Attached {
                    comment: item.comment,
                    placement: Placement::Trailing,
                });
            } else {
                moved.push(item);
            }
        }
        self.with_override(anchor, moved)
    }

    #[must_use]
    pub(crate) fn remove_comments_everywhere(&self, removed: &[usize]) -> Self {
        if removed.is_empty() || self.ctx.trivia.comments.is_empty() {
            return self.clone();
        }
        let overrides = self.overrides.as_deref();
        let entries = self
            .ctx
            .trivia
            .attached
            .iter()
            .filter(|(key, _)| overrides.is_none_or(|map| !map.contains_key(*key)))
            .chain(overrides.into_iter().flatten());
        let mut updates = Vec::new();
        for (&key, items) in entries {
            if items.iter().any(|item| removed.contains(&item.comment)) {
                let kept = items
                    .iter()
                    .copied()
                    .filter(|item| !removed.contains(&item.comment))
                    .collect();
                updates.push((key, kept));
            }
        }
        if updates.is_empty() {
            self.clone()
        } else {
            self.with_overrides(updates)
        }
    }

    #[must_use]
    pub(crate) fn take_header_comments(
        &self,
        docs: &mut DocArena,
        pos: Pos,
        keywords: &[&str],
    ) -> HeaderComments<'a> {
        if self.ctx.comment_starts.is_empty() {
            return HeaderComments {
                printer: self.clone(),
                document: DocId::EMPTY,
                name_offset: None,
            };
        }
        let start = get_header_start(self, self.offset(pos));
        let end = get_header_end(self, start, keywords);
        let first = self.ctx.comment_starts.partition_point(|&s| s < start);
        let mut taken = Vec::new();
        let mut idx = first;
        while idx < self.ctx.comment_starts.len() && self.ctx.comment_starts[idx] < end {
            taken.push(idx);
            idx += 1;
        }
        if taken.is_empty() {
            return HeaderComments {
                printer: self.clone(),
                document: DocId::EMPTY,
                name_offset: Some(end),
            };
        }
        let mut parts = Vec::with_capacity(taken.len() * 2);
        for &comment_idx in &taken {
            parts.push(print_comment(docs, &self.ctx.trivia.comments[comment_idx]));
            parts.push(DocId::HARD_LINE);
        }
        HeaderComments {
            printer: self.remove_comments_everywhere(&taken),
            document: docs.concat(parts),
            name_offset: Some(end),
        }
    }

    #[must_use]
    pub(crate) fn move_empty_parentheses_comments(
        &self,
        name_offset: Option<usize>,
        anchor: TriviaKey,
    ) -> Self {
        let Some(start) = name_offset else {
            return self.clone();
        };
        if self.ctx.comment_starts.is_empty() {
            return self.clone();
        }
        let bytes = self.ctx.source.as_bytes();
        let mut index = start;
        while index < bytes.len() && is_name_byte(bytes[index]) {
            index += 1;
        }
        while index < bytes.len() {
            if let Some(comment_end) = self.comment_end_at(index) {
                index = comment_end;
            } else if bytes[index] == b'(' {
                break;
            } else {
                index += 1;
            }
        }
        let closer = skip_trivia_forward(self, index.saturating_add(1));
        if closer >= bytes.len() || bytes[closer] != b')' {
            return self.clone();
        }
        let mut first = self.ctx.comment_starts.partition_point(|&s| s < start);
        let mut taken = Vec::new();
        while first < self.ctx.comment_starts.len() && self.ctx.comment_starts[first] < closer {
            taken.push(first);
            first += 1;
        }
        if taken.is_empty() {
            return self.clone();
        }
        let cleared = self.remove_comments_everywhere(&taken);
        let mut dangling: Vec<Attached> = taken
            .into_iter()
            .map(|comment| Attached {
                comment,
                placement: Placement::Dangling,
            })
            .collect();
        dangling.extend_from_slice(cleared.get_attached(anchor));
        cleared.with_override(anchor, dangling)
    }

    fn leading_comment_ids(&self, anchor: TriviaKey) -> Vec<usize> {
        self.get_attached(anchor)
            .iter()
            .filter(|a| a.placement == Placement::Leading)
            .map(|a| a.comment)
            .collect()
    }

    #[must_use]
    pub(crate) fn print_leading_comments(&self, docs: &mut DocArena, anchor: TriviaKey) -> DocId {
        let leading = self.leading_comment_ids(anchor);
        let mut parts = Vec::with_capacity(leading.len() * 3);
        for (position, &comment_idx) in leading.iter().enumerate() {
            let comment = &self.ctx.trivia.comments[comment_idx];
            parts.push(print_comment(docs, comment));
            let next_key = if position + 1 < leading.len() {
                TriviaKey::comment(leading[position + 1])
            } else {
                anchor
            };
            let end_offset = self.offset(comment.end);
            if comment.kind == CommentKind::Block && !is_newline_after(self.ctx.source, end_offset)
            {
                parts.push(docs.static_text(" "));
            } else {
                parts.push(DocId::HARD_LINE);
                if self.has_blank(next_key) {
                    parts.push(DocId::HARD_LINE);
                }
            }
        }
        docs.concat(parts)
    }

    #[must_use]
    pub(crate) fn with_comments(
        &self,
        docs: &mut DocArena,
        anchor: TriviaKey,
        document: DocId,
    ) -> DocId {
        let attached_list = self.get_attached(anchor);
        if attached_list.is_empty() {
            return document;
        }
        let mut parts = Vec::new();
        parts.push(self.print_leading_comments(docs, anchor));
        parts.push(document);
        let mut after_line_comment = false;
        for attached in attached_list {
            if attached.placement != Placement::Trailing {
                continue;
            }
            let comment = &self.ctx.trivia.comments[attached.comment];
            let starts_line = comment.own_line || after_line_comment;
            if comment.kind != CommentKind::Block {
                after_line_comment = true;
            } else if starts_line {
                after_line_comment = false;
            }
            if starts_line {
                let mut lines = vec![DocId::HARD_LINE];
                if self.has_blank(TriviaKey::comment(attached.comment)) {
                    lines.push(DocId::HARD_LINE);
                }
                lines.push(print_comment(docs, comment));
                let concat_lines = docs.concat(lines);
                parts.push(docs.line_suffix(concat_lines));
                parts.push(DocId::BREAK_PARENT);
            } else if comment.kind == CommentKind::Block {
                let spaced = space_comment(docs, comment);
                if anchor.tag() == b's'
                    && is_newline_after(self.ctx.source, self.offset(comment.end))
                {
                    parts.push(docs.line_suffix(spaced));
                } else {
                    parts.push(spaced);
                }
            } else {
                let spaced = space_comment(docs, comment);
                parts.push(docs.line_suffix(spaced));
                parts.push(DocId::BREAK_PARENT);
            }
        }
        docs.concat(parts)
    }

    #[must_use]
    pub(crate) fn hoist_trailing_comments(
        &self,
        docs: &mut DocArena,
        anchor: TriviaKey,
    ) -> Hoisted<'a> {
        self.hoist_trailing_comments_between(docs, anchor, None, usize::MAX)
    }

    #[must_use]
    pub(crate) fn hoist_trailing_comments_before(
        &self,
        docs: &mut DocArena,
        anchor: TriviaKey,
        limit: usize,
    ) -> Hoisted<'a> {
        self.hoist_trailing_comments_between(docs, anchor, None, limit)
    }

    #[must_use]
    pub(crate) fn hoist_trailing_comments_between(
        &self,
        docs: &mut DocArena,
        anchor: TriviaKey,
        first: Option<usize>,
        limit: usize,
    ) -> Hoisted<'a> {
        let mut taken = Vec::new();
        let mut suffixes = Vec::new();
        let mut inlines = Vec::new();
        let mut has_line = false;
        let min_offset = first.unwrap_or(0);
        for attached in self.get_attached(anchor) {
            if attached.placement != Placement::Trailing {
                continue;
            }
            let comment = &self.ctx.trivia.comments[attached.comment];
            let comment_start = self.offset(comment.pos);
            if comment_start >= limit || comment_start < min_offset {
                continue;
            }
            taken.push(attached.comment);
            if comment.kind == CommentKind::Block && !has_line {
                inlines.push(space_comment(docs, comment));
                continue;
            }
            has_line = true;
            if comment.own_line || comment.kind == CommentKind::Block {
                let comment_doc = print_comment(docs, comment);
                let line = docs.concat([DocId::HARD_LINE, comment_doc]);
                suffixes.push(docs.line_suffix(line));
            } else {
                let spaced = space_comment(docs, comment);
                suffixes.push(docs.line_suffix(spaced));
            }
        }
        if taken.is_empty() {
            return Hoisted {
                printer: self.clone(),
                inline: DocId::EMPTY,
                suffix: DocId::EMPTY,
                count: 0,
                start: None,
                has_line: false,
            };
        }
        let first_start = self.offset(self.ctx.trivia.comments[taken[0]].pos);
        let count = taken.len();
        Hoisted {
            printer: self.remove_comments(anchor, &taken),
            inline: docs.concat(inlines),
            suffix: docs.concat(suffixes),
            count,
            start: Some(first_start),
            has_line,
        }
    }

    #[must_use]
    pub(crate) fn trailing_line_start(&self, anchor: TriviaKey, limit: usize) -> Option<usize> {
        for attached in self.get_attached(anchor) {
            if attached.placement != Placement::Trailing {
                continue;
            }
            let comment = &self.ctx.trivia.comments[attached.comment];
            let start = self.offset(comment.pos);
            if comment.kind != CommentKind::Block && start < limit {
                return Some(start);
            }
        }
        None
    }

    #[must_use]
    pub(crate) fn trailing_line_end(&self, anchor: TriviaKey) -> Option<usize> {
        for attached in self.get_attached(anchor) {
            if attached.placement != Placement::Trailing {
                continue;
            }
            let comment = &self.ctx.trivia.comments[attached.comment];
            if comment.kind != CommentKind::Block {
                return Some(self.offset(comment.end));
            }
        }
        None
    }

    #[must_use]
    pub(crate) fn adopt_trailing_comments(
        &self,
        from_anchor: TriviaKey,
        to_anchor: TriviaKey,
        offset: usize,
        placement: Placement,
    ) -> Self {
        if self.ctx.trivia.comments.is_empty() {
            return self.clone();
        }
        let mut kept = Vec::new();
        let mut adopted = Vec::new();
        for &item in self.get_attached(from_anchor) {
            let comment = &self.ctx.trivia.comments[item.comment];
            if item.placement == Placement::Trailing && self.offset(comment.pos) >= offset {
                adopted.push(Attached {
                    comment: item.comment,
                    placement,
                });
            } else {
                kept.push(item);
            }
        }
        if adopted.is_empty() {
            return self.clone();
        }
        let mut combined = self.get_attached(to_anchor).to_vec();
        combined.extend(adopted);
        combined.sort_by_key(|a| a.comment);
        self.with_overrides([(from_anchor, kept), (to_anchor, combined)])
    }

    #[must_use]
    pub(crate) fn adopt_all_comments(&self, from_anchor: TriviaKey, to_anchor: TriviaKey) -> Self {
        if self.ctx.trivia.comments.is_empty() || from_anchor == to_anchor {
            return self.clone();
        }
        let moved = self.get_attached(from_anchor);
        if moved.is_empty() {
            return self.clone();
        }
        let mut combined = self.get_attached(to_anchor).to_vec();
        combined.extend_from_slice(moved);
        combined.sort_by_key(|a| a.comment);
        self.with_overrides([(from_anchor, Vec::new()), (to_anchor, combined)])
    }

    #[must_use]
    pub(crate) fn has_fmt_ignore(&self, anchor: TriviaKey, node_start_line: i32) -> bool {
        self.get_attached(anchor).iter().any(|attached| {
            if attached.placement != Placement::Leading {
                return false;
            }
            let comment = &self.ctx.trivia.comments[attached.comment];
            match parse_fmt_ignore(&comment.text) {
                Some(FmtIgnoreKind::Ignore) => true,
                Some(FmtIgnoreKind::IgnoreNextLine) => comment.end.line + 1 == node_start_line,
                None => false,
            }
        })
    }

    #[must_use]
    pub(crate) fn in_format_range(&self, start_line_1based: i32, end_line_1based: i32) -> bool {
        let Some((range_start, range_end)) = self.ctx.range_lines else {
            return true;
        };
        let node_start = u32::try_from(start_line_1based - 1).unwrap_or(0);
        let node_end = u32::try_from(end_line_1based - 1).unwrap_or(node_start);
        node_end >= range_start && node_start < range_end
    }

    #[must_use]
    pub(crate) fn raw_doc_if_preserved(
        &self,
        docs: &mut DocArena,
        anchor: TriviaKey,
        start_offset: usize,
        start_line: i32,
        end_offset: usize,
        end_line: i32,
    ) -> Option<DocId> {
        if !self.has_fmt_ignore(anchor, start_line) && self.in_format_range(start_line, end_line) {
            return None;
        }
        if start_offset >= end_offset || end_offset > self.ctx.source.len() {
            return None;
        }
        let raw = docs.verbatim(&self.ctx.source[start_offset..end_offset]);
        Some(self.with_comments(docs, anchor, raw))
    }

    #[must_use]
    pub(crate) fn preserved_span_doc(
        &self,
        docs: &mut DocArena,
        anchor: TriviaKey,
        start_offset: usize,
        start_line: i32,
    ) -> Option<DocId> {
        let end_pos = self.ctx.trivia.ends.get(&anchor).copied()?;
        self.raw_doc_if_preserved(
            docs,
            anchor,
            start_offset,
            start_line,
            self.offset(end_pos),
            end_pos.line,
        )
    }

    #[must_use]
    pub(crate) fn split_file_header_comments(
        &self,
        docs: &mut DocArena,
        first_anchor: TriviaKey,
    ) -> (Self, Option<DocId>) {
        let leading = self.leading_comment_ids(first_anchor);
        if leading.is_empty() {
            return (self.clone(), None);
        }
        let mut split_at = None;
        for idx in 0..leading.len() {
            let next_key = if idx + 1 < leading.len() {
                TriviaKey::comment(leading[idx + 1])
            } else {
                first_anchor
            };
            if self.has_blank(next_key) {
                split_at = Some(idx);
            }
        }
        let Some(last_header) = split_at else {
            return (self.clone(), None);
        };
        let header_ids = &leading[..=last_header];
        let mut parts = Vec::with_capacity(header_ids.len() * 3);
        for (pos, &comment_idx) in header_ids.iter().enumerate() {
            let comment = &self.ctx.trivia.comments[comment_idx];
            parts.push(print_comment(docs, comment));
            parts.push(DocId::HARD_LINE);
            if pos + 1 < header_ids.len() && self.has_blank(TriviaKey::comment(header_ids[pos + 1]))
            {
                parts.push(DocId::HARD_LINE);
            }
        }
        parts.push(DocId::HARD_LINE);
        (
            self.remove_comments(first_anchor, header_ids),
            Some(docs.concat(parts)),
        )
    }

    #[must_use]
    pub(crate) fn print_dangling(&self, docs: &mut DocArena, anchor: TriviaKey) -> DocId {
        let mut parts = Vec::new();
        let mut first = true;
        for attached in self.get_attached(anchor) {
            if attached.placement != Placement::Dangling {
                continue;
            }
            if !first {
                parts.push(DocId::HARD_LINE);
                if self.has_blank(TriviaKey::comment(attached.comment)) {
                    parts.push(DocId::HARD_LINE);
                }
            }
            first = false;
            let comment = &self.ctx.trivia.comments[attached.comment];
            parts.push(print_comment(docs, comment));
            if comment.kind != CommentKind::Block {
                parts.push(DocId::BREAK_PARENT);
            }
        }
        docs.concat(parts)
    }

    #[must_use]
    pub(crate) fn move_dangling_to_edges(&self, anchor: TriviaKey) -> Self {
        if self.ctx.trivia.comments.is_empty() || !self.has_attached_entry(anchor) {
            return self.clone();
        }
        let items = self.get_attached(anchor);
        let mut moved = Vec::with_capacity(items.len());
        let mut after_line = false;
        for &item in items {
            if item.placement != Placement::Dangling {
                moved.push(item);
                continue;
            }
            let placement = if self.ctx.trivia.comments[item.comment].kind != CommentKind::Block {
                after_line = true;
                Placement::Trailing
            } else if after_line {
                Placement::Trailing
            } else {
                Placement::Leading
            };
            moved.push(Attached {
                comment: item.comment,
                placement,
            });
        }
        self.with_override(anchor, moved)
    }

    #[must_use]
    pub(crate) fn move_leading_to_trailing(
        &self,
        from_anchor: TriviaKey,
        to_anchor: TriviaKey,
    ) -> Self {
        self.move_leading(from_anchor, to_anchor, Placement::Trailing)
    }

    #[must_use]
    pub(crate) fn move_leading_to_dangling(
        &self,
        from_anchor: TriviaKey,
        to_anchor: TriviaKey,
    ) -> Self {
        self.move_leading(from_anchor, to_anchor, Placement::Dangling)
    }

    fn move_leading(
        &self,
        from_anchor: TriviaKey,
        to_anchor: TriviaKey,
        target: Placement,
    ) -> Self {
        if self.ctx.trivia.comments.is_empty() {
            return self.clone();
        }
        let items = self.get_attached(from_anchor);
        if !items.iter().any(|a| a.placement == Placement::Leading) {
            return self.clone();
        }
        let mut kept = Vec::new();
        let mut combined = self.get_attached(to_anchor).to_vec();
        for &item in items {
            if item.placement == Placement::Leading {
                combined.push(Attached {
                    comment: item.comment,
                    placement: target,
                });
            } else {
                kept.push(item);
            }
        }
        combined.sort_by_key(|a| a.comment);
        self.with_overrides([(from_anchor, kept), (to_anchor, combined)])
    }

    #[must_use]
    pub(crate) fn move_trailing_to_dangling(&self, anchor: TriviaKey) -> Self {
        if self.ctx.trivia.comments.is_empty() || !self.has_attached_entry(anchor) {
            return self.clone();
        }
        let items = self.get_attached(anchor);
        let moved = items
            .iter()
            .map(|&item| {
                if item.placement == Placement::Trailing {
                    Attached {
                        comment: item.comment,
                        placement: Placement::Dangling,
                    }
                } else {
                    item
                }
            })
            .collect();
        self.with_override(anchor, moved)
    }

    #[must_use]
    pub(crate) fn has_line_comment_before_last(&self, anchor: TriviaKey) -> bool {
        let mut seen_line = false;
        for attached in self.get_attached(anchor) {
            if attached.placement != Placement::Dangling {
                continue;
            }
            if seen_line {
                return true;
            }
            if self.ctx.trivia.comments[attached.comment].kind != CommentKind::Block {
                seen_line = true;
            }
        }
        false
    }

    #[must_use]
    pub(crate) fn has_dangling_line_comment(&self, anchor: TriviaKey) -> bool {
        self.get_attached(anchor).iter().any(|attached| {
            attached.placement == Placement::Dangling
                && self.ctx.trivia.comments[attached.comment].kind != CommentKind::Block
        })
    }

    #[must_use]
    pub(crate) fn print_dangling_beside(&self, docs: &mut DocArena, anchor: TriviaKey) -> DocId {
        let mut parts = Vec::new();
        for attached in self.get_attached(anchor) {
            if attached.placement != Placement::Dangling {
                continue;
            }
            let comment = &self.ctx.trivia.comments[attached.comment];
            let written = space_comment(docs, comment);
            if comment.kind == CommentKind::Block {
                parts.push(written);
            } else {
                parts.push(docs.line_suffix(written));
                parts.push(DocId::BREAK_PARENT);
            }
        }
        docs.concat(parts)
    }

    #[must_use]
    pub(crate) fn print_uses(
        &self,
        docs: &mut DocArena,
        owner: Pos,
        effects: &[SmolStr],
        is_bare: bool,
    ) -> DocId {
        let owner_key = TriviaKey::pos(b'u', owner);
        let mut names = Vec::with_capacity(effects.len());
        for (index, effect) in effects.iter().enumerate() {
            let key = TriviaKey::uses_effect(owner, index);
            let name_doc = docs.text(effect.as_str().to_owned());
            names.push(self.with_comments(docs, key, name_doc));
        }
        let comma_space = docs.static_text(", ");
        let mut list = docs.join(comma_space, names);
        if !is_bare && effects.len() != 1 {
            list = docs.wrap("(", list, ")");
        }
        let space1 = docs.static_text(" ");
        let uses_kw = docs.static_text("uses");
        let uses_doc = self.with_comments(docs, owner_key, uses_kw);
        let space2 = docs.static_text(" ");
        docs.concat([space1, uses_doc, space2, list])
    }

    #[must_use]
    pub(crate) fn trailing_comma(&self, docs: &mut DocArena) -> DocId {
        if self.ctx.settings.trailing_comma {
            let comma = docs.static_text(",");
            docs.if_break(comma, DocId::EMPTY, -1)
        } else {
            DocId::EMPTY
        }
    }

    #[must_use]
    pub(crate) fn is_parenthesized(&self, id: NodeId) -> bool {
        self.ctx.trivia.parenthesized.contains(&id)
    }

    #[must_use]
    pub(crate) const fn blank_before(&self) -> &FxHashSet<TriviaKey> {
        &self.ctx.trivia.blank_before
    }
}

#[derive(Debug)]
pub(crate) struct TakenComments<'a> {
    pub printer: Printer<'a>,
    pub document: DocId,
}

#[derive(Debug)]
pub(crate) struct HeaderComments<'a> {
    pub printer: Printer<'a>,
    pub document: DocId,
    pub name_offset: Option<usize>,
}

#[derive(Debug)]
pub(crate) struct Hoisted<'a> {
    pub printer: Printer<'a>,
    pub inline: DocId,
    pub suffix: DocId,
    pub count: usize,
    pub start: Option<usize>,
    pub has_line: bool,
}

#[must_use]
pub(crate) fn print_bracketed(
    docs: &mut DocArena,
    open: &'static str,
    document: DocId,
    close: &'static str,
) -> DocId {
    let open_id = docs.static_text(open);
    let inner = docs.concat([DocId::OPEN_SOFT_LINE, document]);
    let indented = docs.indent(inner);
    let close_id = docs.static_text(close);
    let all = docs.concat([open_id, indented, DocId::SOFT_LINE, close_id]);
    docs.group(all)
}

#[must_use]
pub(crate) fn is_newline_after(source: &str, offset: usize) -> bool {
    for &byte in &source.as_bytes()[offset.min(source.len())..] {
        if byte == b'\n' {
            return true;
        }
        if !matches!(byte, b' ' | b'\t' | b'\r') {
            return false;
        }
    }
    true
}

fn print_comment(docs: &mut DocArena, comment: &Comment) -> DocId {
    docs.text(
        comment
            .text
            .trim_end_matches([' ', '\t', '\r', '\n'])
            .to_owned(),
    )
}

fn space_comment(docs: &mut DocArena, comment: &Comment) -> DocId {
    let space = docs.static_text(" ");
    let comment_doc = print_comment(docs, comment);
    docs.concat([space, comment_doc])
}

const fn is_space_or_newline(byte: u8) -> bool {
    matches!(byte, b' ' | b'\t' | b'\n' | b'\r')
}

const fn get_left_child_id(expression: &Expr) -> Option<ExprId> {
    match expression {
        Expr::BinaryExpr { left, .. } => Some(*left),
        Expr::IsExpr { subject, .. } => Some(*subject),
        Expr::FieldExpr { target, .. } | Expr::IndexExpr { target, .. } => Some(*target),
        Expr::CallExpr { data, .. } => Some(data.callee),
        _ => None,
    }
}

fn is_balanced(source: &str, start: usize, end: usize) -> bool {
    let mut depth = 0_i32;
    for &byte in &source.as_bytes()[start..end.min(source.len())] {
        if byte == b'(' {
            depth += 1;
        } else if byte == b')' {
            depth -= 1;
            if depth < 0 {
                return false;
            }
        }
    }
    depth == 0
}

fn include_parentheses(printer: &Printer<'_>, start: usize, end: usize) -> usize {
    let bytes = printer.ctx.source.as_bytes();
    let mut candidates = Vec::new();
    let mut index = start;
    while index > 0 {
        let byte = bytes[index - 1];
        if let Some(comment_start) = printer.comment_start_before(index) {
            index = comment_start;
        } else if is_space_or_newline(byte) {
            index -= 1;
        } else if byte == b'(' {
            index -= 1;
            candidates.push(index);
        } else {
            break;
        }
    }
    for candidate in candidates {
        if is_balanced(printer.ctx.source, candidate, end) {
            return candidate;
        }
    }
    start
}

const fn is_name_byte(byte: u8) -> bool {
    byte.is_ascii_alphanumeric() || byte == b'_'
}

fn skip_trivia_forward(printer: &Printer<'_>, offset: usize) -> usize {
    let bytes = printer.ctx.source.as_bytes();
    let mut index = offset.min(bytes.len());
    while index < bytes.len() {
        if let Some(comment_end) = printer.comment_end_at(index) {
            index = comment_end;
        } else if is_space_or_newline(bytes[index]) {
            index += 1;
        } else {
            break;
        }
    }
    index
}

#[must_use]
pub(crate) fn get_header_start(printer: &Printer<'_>, offset: usize) -> usize {
    let bytes = printer.ctx.source.as_bytes();
    let mut start = offset.min(bytes.len());
    loop {
        let index = printer.skip_trivia_backward(start);
        let mut word_start = index;
        while word_start > 0 && is_name_byte(bytes[word_start - 1]) {
            word_start -= 1;
        }
        let word = &printer.ctx.source[word_start..index];
        if word == "export" || word == "async" {
            start = word_start;
        } else {
            return start;
        }
    }
}

fn get_header_end(printer: &Printer<'_>, start: usize, keywords: &[&str]) -> usize {
    let bytes = printer.ctx.source.as_bytes();
    let mut index = skip_trivia_forward(printer, start);
    loop {
        let mut end = index;
        while end < bytes.len() && is_name_byte(bytes[end]) {
            end += 1;
        }
        let word = &printer.ctx.source[index..end];
        if keywords.contains(&word) {
            index = skip_trivia_forward(printer, index + word.len());
        } else if bytes.get(index) == Some(&b'*') {
            index = skip_trivia_forward(printer, index + 1);
        } else {
            return index;
        }
    }
}

#[must_use]
pub(crate) fn is_plain_block_expr(ast: &AstArena, expression: &Expr) -> bool {
    matches!(expression, Expr::BlockExpr { .. })
        && !is_conditional(expression)
        && !is_if_value(ast, expression)
}

#[must_use]
pub(crate) const fn is_conditional(expression: &Expr) -> bool {
    if let Expr::BlockExpr { pos, block, .. } = expression {
        block.pos.line != pos.line || block.pos.column != pos.column
    } else {
        false
    }
}

#[must_use]
pub(crate) fn is_if_value(ast: &AstArena, expression: &Expr) -> bool {
    if let Expr::BlockExpr { pos, block, .. } = expression
        && block.statements.len() == 1
        && !is_conditional(expression)
        && let Some(&stmt_id) = block.statements.first()
        && let Stmt::IfStmt(data) = &ast[stmt_id]
    {
        return data.pos.line == pos.line && data.pos.column == pos.column;
    }
    false
}
