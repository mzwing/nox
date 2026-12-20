//! Flat arena document IR and Wadler/Prettier printer, ported from `tools/fmtdoc.nra`

use std::borrow::Cow;
use std::cell::RefCell;
use std::hint;

use rustc_hash::FxHashMap;

const FIXED_NODE_COUNT: usize = 7;
const MAX_POOLED_ARENA_BYTES: usize = 1024 * 1024;

fn to_u32(len: usize) -> u32 {
    u32::try_from(len).unwrap_or(u32::MAX)
}

/// Printing options controlling target width and indentation
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Options {
    /// Target maximum line width in characters
    pub print_width: i32,
    /// Spaces per indentation level when `use_tabs` is `false`
    pub tab_width: i32,
    /// Whether to indent with tabs instead of spaces
    pub use_tabs: bool,
}

impl Default for Options {
    fn default() -> Self {
        Self {
            print_width: 80,
            tab_width: 2,
            use_tabs: false,
        }
    }
}

/// Compact handle into a [`DocArena`] node pool
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct DocId(u32);

impl DocId {
    /// Forces enclosing groups to break when printed
    pub const BREAK_PARENT: Self = Self(4);
    /// Empty document emitting no output
    pub const EMPTY: Self = Self(0);
    /// Unconditional line break that forces enclosing groups to break
    pub const HARD_LINE: Self = Self(3);
    /// Space when flat, or newline when broken
    pub const LINE: Self = Self(1);
    /// Unconditional break that flushes queued suffixes at the opening line's indent
    pub const OPEN_LINE: Self = Self(5);
    /// Empty when flat, or break that flushes queued suffixes at the opening line's indent when broken
    pub const OPEN_SOFT_LINE: Self = Self(6);
    /// Empty when flat, or newline when broken
    pub const SOFT_LINE: Self = Self(2);
}

impl Default for DocId {
    fn default() -> Self {
        Self::EMPTY
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Mode {
    Flat,
    Break,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Kind {
    Text,
    Verbatim,
    Concat,
    Indent,
    Group,
    Line,
    SoftLine,
    HardLine,
    IfBreak,
    LineSuffix,
    BreakParent,
    OpenLine,
    OpenSoftLine,
}

#[derive(Clone, Copy)]
enum TextSlot {
    None,
    Static(u32),
    Owned(u32),
}

#[derive(Clone, Copy)]
enum Children {
    None,
    One(DocId),
    Two(DocId, DocId),
    Slice(u32, u32),
}

#[derive(Clone, Copy)]
struct DocNode {
    kind: Kind,
    text: TextSlot,
    id: i32,
    children: Children,
    forced: bool,
}

impl std::fmt::Debug for DocNode {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("DocNode")
            .field("kind", &self.kind)
            .field("id", &self.id)
            .field("forced", &self.forced)
            .finish_non_exhaustive()
    }
}

/// Arena-backed document IR avoiding per-node heap allocations and recursive drops
#[derive(Clone, Debug)]
pub struct DocArena {
    nodes: Vec<DocNode>,
    children: Vec<DocId>,
    strings: Vec<String>,
    static_strings: Vec<&'static str>,
}

impl Default for DocArena {
    fn default() -> Self {
        Self::new()
    }
}

impl DocArena {
    /// Creates an arena seeded with the 7 fixed sentinel nodes
    #[must_use]
    pub fn new() -> Self {
        let mut nodes = Vec::with_capacity(64);
        Self::seed_fixed_nodes(&mut nodes);
        Self {
            nodes,
            children: Vec::new(),
            strings: Vec::new(),
            static_strings: Vec::new(),
        }
    }

    fn seed_fixed_nodes(nodes: &mut Vec<DocNode>) {
        let make = |kind, forced| DocNode {
            kind,
            text: TextSlot::None,
            id: -1,
            children: if kind == Kind::Concat {
                Children::Slice(0, 0)
            } else {
                Children::None
            },
            forced,
        };
        nodes.push(make(Kind::Concat, false));
        nodes.push(make(Kind::Line, false));
        nodes.push(make(Kind::SoftLine, false));
        nodes.push(make(Kind::HardLine, true));
        nodes.push(make(Kind::BreakParent, true));
        nodes.push(make(Kind::OpenLine, true));
        nodes.push(make(Kind::OpenSoftLine, false));
        debug_assert_eq!(
            nodes.len(),
            FIXED_NODE_COUNT,
            "fixed node sentinel count mismatch"
        );
    }

    /// Returns total allocated node count (including the 7 fixed sentinel nodes)
    #[must_use]
    pub const fn len(&self) -> usize {
        self.nodes.len()
    }

    /// Returns `true` when no user nodes have been pushed past the 7 fixed sentinels
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.nodes.len() <= FIXED_NODE_COUNT
    }

    /// Resets the arena for reuse while retaining capacity up to `1 MiB`
    pub fn clear(&mut self) {
        self.nodes.truncate(FIXED_NODE_COUNT);
        self.children.clear();
        self.strings.clear();
        self.static_strings.clear();

        let retained_bytes = self.nodes.capacity() * size_of::<DocNode>()
            + self.children.capacity() * size_of::<DocId>()
            + self.strings.capacity() * size_of::<String>()
            + self.static_strings.capacity() * size_of::<&'static str>();
        if retained_bytes > MAX_POOLED_ARENA_BYTES {
            self.nodes.shrink_to(64);
            self.children.shrink_to(64);
            self.strings.shrink_to(32);
            self.static_strings.shrink_to(32);
        }
    }

    fn alloc_node(&mut self, node: DocNode) -> DocId {
        let idx = to_u32(self.nodes.len());
        self.nodes.push(node);
        DocId(idx)
    }

    fn is_forced(&self, id: DocId) -> bool {
        self.nodes[id.0 as usize].forced
    }

    fn resolve_text(&self, slot: TextSlot) -> &str {
        match slot {
            TextSlot::None => "",
            TextSlot::Static(i) => self.static_strings[i as usize],
            TextSlot::Owned(i) => self.strings[i as usize].as_str(),
        }
    }

    /// Allocates a text node referencing a `'static` string, returning [`DocId::EMPTY`] if empty
    #[must_use]
    pub fn static_text(&mut self, value: &'static str) -> DocId {
        if value.is_empty() {
            return DocId::EMPTY;
        }
        let idx = to_u32(self.static_strings.len());
        self.static_strings.push(value);
        self.alloc_node(DocNode {
            kind: Kind::Text,
            text: TextSlot::Static(idx),
            id: -1,
            children: Children::None,
            forced: false,
        })
    }

    /// Allocates a text node from static or owned text, returning [`DocId::EMPTY`] if empty
    #[must_use]
    pub fn text(&mut self, value: impl Into<Cow<'static, str>>) -> DocId {
        match value.into() {
            Cow::Borrowed(s) => self.static_text(s),
            Cow::Owned(s) => {
                if s.is_empty() {
                    return DocId::EMPTY;
                }
                let idx = to_u32(self.strings.len());
                self.strings.push(s);
                self.alloc_node(DocNode {
                    kind: Kind::Text,
                    text: TextSlot::Owned(idx),
                    id: -1,
                    children: Children::None,
                    forced: false,
                })
            }
        }
    }

    /// Allocates a verbatim node whose content bypasses indentation on subsequent lines
    #[must_use]
    pub fn verbatim(&mut self, value: impl Into<String>) -> DocId {
        let s = value.into();
        let forced = s.contains('\n');
        let idx = to_u32(self.strings.len());
        self.strings.push(s);
        self.alloc_node(DocNode {
            kind: Kind::Verbatim,
            text: TextSlot::Owned(idx),
            id: -1,
            children: Children::None,
            forced,
        })
    }

    fn finish_children_slice(&mut self, start: usize) -> DocId {
        let len = self.children.len() - start;
        if len == 0 {
            return DocId::EMPTY;
        }
        if len == 1 {
            return self.children.pop().unwrap_or(DocId::EMPTY);
        }
        let forced = self.children[start..]
            .iter()
            .any(|&child| self.is_forced(child));
        self.alloc_node(DocNode {
            kind: Kind::Concat,
            text: TextSlot::None,
            id: -1,
            children: Children::Slice(to_u32(start), to_u32(len)),
            forced,
        })
    }

    /// Concatenates `parts` into a single node, returning [`DocId::EMPTY`] for an empty sequence
    #[must_use]
    pub fn concat(&mut self, parts: impl IntoIterator<Item = DocId>) -> DocId {
        let start = self.children.len();
        self.children.extend(parts);
        self.finish_children_slice(start)
    }

    /// Joins `parts` with `separator` between adjacent elements
    #[must_use]
    pub fn join(&mut self, separator: DocId, parts: impl IntoIterator<Item = DocId>) -> DocId {
        let start = self.children.len();
        for (index, part) in parts.into_iter().enumerate() {
            if index > 0 {
                self.children.push(separator);
            }
            self.children.push(part);
        }
        self.finish_children_slice(start)
    }

    /// Wraps `inner` between static `open` and `close` delimiters
    #[must_use]
    pub fn wrap(&mut self, open: &'static str, inner: DocId, close: &'static str) -> DocId {
        let open_id = self.static_text(open);
        let close_id = self.static_text(close);
        self.concat([open_id, inner, close_id])
    }

    fn alloc_unary(&mut self, kind: Kind, id: i32, child: DocId) -> DocId {
        let forced = self.is_forced(child);
        self.alloc_node(DocNode {
            kind,
            text: TextSlot::None,
            id,
            children: Children::One(child),
            forced,
        })
    }

    /// Increases indentation by one level for lines emitted inside `child`
    #[must_use]
    pub fn indent(&mut self, child: DocId) -> DocId {
        self.alloc_unary(Kind::Indent, -1, child)
    }

    /// Groups `child` so it prints flat when it fits within `print_width`, or broken otherwise
    #[must_use]
    pub fn group(&mut self, child: DocId) -> DocId {
        self.group_with_id(child, -1)
    }

    /// Like [`Self::group`], tagging the group with `id` for [`Self::if_break`] queries
    #[must_use]
    pub fn group_with_id(&mut self, child: DocId, id: i32) -> DocId {
        self.alloc_unary(Kind::Group, id, child)
    }

    /// Emits `broken` when the group identified by `group_id` (or enclosing group for `-1`) breaks, otherwise `flat`
    #[must_use]
    pub fn if_break(&mut self, broken: DocId, flat: DocId, group_id: i32) -> DocId {
        let forced = self.is_forced(broken) || self.is_forced(flat);
        self.alloc_node(DocNode {
            kind: Kind::IfBreak,
            text: TextSlot::None,
            id: group_id,
            children: Children::Two(broken, flat),
            forced,
        })
    }

    /// Defers `child` until just before the next emitted line break
    #[must_use]
    pub fn line_suffix(&mut self, child: DocId) -> DocId {
        self.alloc_unary(Kind::LineSuffix, -1, child)
    }

    /// Computes flat display width up to `limit`, returning `limit + 1` on forced line breaks
    #[must_use]
    pub fn flat_width(&self, root: DocId, limit: i32) -> i32 {
        let mut width = 0_i32;
        let mut stack = vec![root];
        while let Some(node_id) = stack.pop() {
            if width > limit {
                return width;
            }
            let node = &self.nodes[node_id.0 as usize];
            match node.kind {
                Kind::Text => {
                    width += i32::try_from(self.resolve_text(node.text).chars().count())
                        .unwrap_or(i32::MAX);
                }
                Kind::Verbatim => {
                    let text = self.resolve_text(node.text);
                    if text.contains('\n') {
                        return limit + 1;
                    }
                    width += i32::try_from(text.chars().count()).unwrap_or(i32::MAX);
                }
                Kind::Concat => {
                    if let Children::Slice(start, len) = node.children {
                        let s = start as usize;
                        let e = s + len as usize;
                        stack.extend(self.children[s..e].iter().rev().copied());
                    }
                }
                Kind::Indent | Kind::Group => {
                    if let Children::One(child) = node.children {
                        stack.push(child);
                    }
                }
                Kind::Line => width += 1,
                Kind::HardLine | Kind::OpenLine => return limit + 1,
                Kind::IfBreak => {
                    if let Children::Two(_, flat) = node.children {
                        stack.push(flat);
                    }
                }
                Kind::SoftLine | Kind::OpenSoftLine | Kind::LineSuffix | Kind::BreakParent => {}
            }
        }
        width
    }
}

thread_local! {
    static POOLED_ARENA: RefCell<DocArena> = RefCell::new(DocArena::new());
}

struct ResetArenaOnDrop<'a>(&'a mut DocArena);

impl Drop for ResetArenaOnDrop<'_> {
    fn drop(&mut self) {
        self.0.clear();
    }
}

/// Runs `f` with a cleared thread-local [`DocArena`], resetting it (and shrinking if over `1 MiB`)
/// on return or unwind
pub fn with_pooled_arena<R>(f: impl FnOnce(&mut DocArena) -> R) -> R {
    POOLED_ARENA.with(|cell| {
        if let Ok(mut arena) = cell.try_borrow_mut() {
            arena.clear();
            let guard = ResetArenaOnDrop(&mut arena);
            return f(guard.0);
        }
        let mut fallback = DocArena::new();
        f(&mut fallback)
    })
}

#[derive(Clone, Copy)]
struct Command {
    indent: i32,
    mode: Mode,
    /// `None` encodes a newline queued before a flushed suffix
    node: Option<DocId>,
}

#[derive(Clone, Copy)]
struct Suffix {
    indent: i32,
    mode: Mode,
    node: DocId,
    breaks: bool,
}

struct Printer {
    commands: Vec<Command>,
    suffixes: Vec<Suffix>,
    group_modes: FxHashMap<i32, Mode>,
    scratch: Vec<(Mode, Option<DocId>)>,
}

impl Printer {
    fn find_group_mode(&self, id: i32) -> Mode {
        self.group_modes.get(&id).copied().unwrap_or(Mode::Flat)
    }

    fn flush_suffixes(&mut self, move_to: i32, line_indent: i32, follows_sibling: bool) {
        // Push in reverse so the first suffix added prints first
        for suffix in self.suffixes.drain(..).rev() {
            let indent = if move_to >= 0 {
                move_to
            } else if line_indent >= 0
                && suffix.breaks
                && (follows_sibling || line_indent > suffix.indent)
            {
                line_indent
            } else {
                suffix.indent
            };
            self.commands.push(Command {
                indent,
                mode: suffix.mode,
                node: Some(suffix.node),
            });
            if suffix.breaks {
                self.commands.push(Command {
                    indent,
                    mode: suffix.mode,
                    node: None,
                });
            }
        }
    }

    fn push_expanded(&mut self, arena: &DocArena, item: &DocNode, mode: Mode) {
        match item.children {
            Children::Slice(start, len) => {
                let s = start as usize;
                let e = s + len as usize;
                for &child in arena.children[s..e].iter().rev() {
                    self.scratch.push((mode, Some(child)));
                }
            }
            Children::One(child) => {
                let next_mode = if item.kind == Kind::Group && item.forced {
                    Mode::Break
                } else {
                    mode
                };
                self.scratch.push((next_mode, Some(child)));
            }
            Children::Two(broken, flat) => {
                let group_mode = if item.id == -1 {
                    mode
                } else {
                    self.find_group_mode(item.id)
                };
                let picked = if group_mode == Mode::Break {
                    broken
                } else {
                    flat
                };
                self.scratch.push((mode, Some(picked)));
            }
            Children::None => {}
        }
    }

    fn fits(&mut self, arena: &DocArena, node_id: DocId, entry_mode: Mode, remaining: i32) -> bool {
        let mut width = remaining;
        let mut rest_index = self.commands.len();
        self.scratch.clear();
        self.scratch.push((entry_mode, Some(node_id)));

        while width >= 0 {
            let (mode, maybe_node) = if let Some(pair) = self.scratch.pop() {
                pair
            } else if rest_index > 0 {
                rest_index -= 1;
                let cmd = self.commands[rest_index];
                (cmd.mode, cmd.node)
            } else {
                return true;
            };

            let Some(node) = maybe_node else {
                return true;
            };

            let item = &arena.nodes[node.0 as usize];
            match item.kind {
                Kind::Text => {
                    let text = arena.resolve_text(item.text);
                    let len = if hint::likely(text.is_ascii()) {
                        text.len()
                    } else {
                        text.chars().count()
                    };
                    let chars = i32::try_from(len).unwrap_or(i32::MAX);
                    width -= chars;
                }
                Kind::Verbatim => {
                    let text = arena.resolve_text(item.text);
                    if text.contains('\n') {
                        return false;
                    }
                    let len = if hint::likely(text.is_ascii()) {
                        text.len()
                    } else {
                        text.chars().count()
                    };
                    let chars = i32::try_from(len).unwrap_or(i32::MAX);
                    width -= chars;
                }
                Kind::Concat | Kind::Indent | Kind::Group | Kind::IfBreak => {
                    self.push_expanded(arena, item, mode);
                }
                Kind::Line => {
                    if mode == Mode::Break {
                        return true;
                    }
                    width -= 1;
                }
                Kind::SoftLine | Kind::OpenSoftLine => {
                    if mode == Mode::Break {
                        return true;
                    }
                }
                Kind::HardLine | Kind::OpenLine => return true,
                Kind::LineSuffix | Kind::BreakParent => {}
            }
        }
        false
    }

    fn starts_with_closer(&mut self, arena: &DocArena) -> bool {
        let mut rest_index = self.commands.len();
        self.scratch.clear();
        loop {
            let (mode, maybe_node) = if let Some(pair) = self.scratch.pop() {
                pair
            } else if rest_index > 0 {
                rest_index -= 1;
                let cmd = self.commands[rest_index];
                (cmd.mode, cmd.node)
            } else {
                return false;
            };
            let Some(node) = maybe_node else {
                continue;
            };
            let item = &arena.nodes[node.0 as usize];
            match item.kind {
                Kind::Text | Kind::Verbatim => {
                    let trimmed = arena.resolve_text(item.text).trim();
                    if trimmed.is_empty() {
                        continue;
                    }
                    return trimmed.starts_with(')')
                        || trimmed.starts_with('}')
                        || trimmed.starts_with(']');
                }
                Kind::Concat | Kind::Indent | Kind::Group | Kind::IfBreak => {
                    self.push_expanded(arena, item, mode);
                }
                Kind::Line
                | Kind::SoftLine
                | Kind::HardLine
                | Kind::LineSuffix
                | Kind::BreakParent
                | Kind::OpenLine
                | Kind::OpenSoftLine => {}
            }
        }
    }
}

struct Writer {
    builder: String,
    pending: String,
    at_line_start: bool,
    line_indent: i32,
    column: i32,
    has_line_comment: bool,
    just_opened: bool,
}

impl Writer {
    fn write_text(&mut self, value: &str, options: Options, indent: i32) {
        let trimmed = value.trim_end_matches([' ', '\t']);
        if trimmed.is_empty() {
            if self.just_opened {
                return;
            }
            self.column += i32::try_from(value.chars().count()).unwrap_or(i32::MAX);
            self.pending.push_str(value);
            return;
        }
        // Nothing can follow a line comment on its line
        if self.has_line_comment {
            let break_indent = if value.starts_with("/*") || value.starts_with("//") {
                indent
            } else {
                self.line_indent
            };
            self.write_newline(break_indent, options);
        }
        self.just_opened = false;
        self.column += i32::try_from(value.chars().count()).unwrap_or(i32::MAX);
        if self.at_line_start {
            self.push_indent(options);
            self.at_line_start = false;
        }
        self.builder.push_str(&self.pending);
        self.builder.push_str(trimmed);
        self.pending.clear();
        self.pending.push_str(&value[trimmed.len()..]);
        if value.starts_with("//") {
            self.has_line_comment = true;
        }
    }

    fn push_indent(&mut self, options: Options) {
        let count = usize::try_from(self.line_indent).unwrap_or(0);
        if options.use_tabs {
            for _ in 0..count {
                self.builder.push('\t');
            }
        } else {
            let spaces = count * usize::try_from(options.tab_width).unwrap_or(0);
            for _ in 0..spaces {
                self.builder.push(' ');
            }
        }
    }

    fn write_verbatim(&mut self, value: &str, options: Options) {
        if self.has_line_comment {
            self.write_newline(self.line_indent, options);
        }
        self.just_opened = false;
        let mut lines = value.split('\n');
        if let Some(first) = lines.next() {
            if self.at_line_start {
                self.push_indent(options);
                self.at_line_start = false;
            }
            self.builder.push_str(&self.pending);
            self.builder.push_str(first);
            self.pending.clear();
            self.column += i32::try_from(first.chars().count()).unwrap_or(i32::MAX);
        }
        for line in lines {
            self.builder.push('\n');
            self.builder.push_str(line);
            self.has_line_comment = false;
            self.column = i32::try_from(line.chars().count()).unwrap_or(i32::MAX);
        }
    }

    fn write_newline(&mut self, indent: i32, options: Options) {
        self.pending.clear();
        self.builder.push('\n');
        self.at_line_start = true;
        self.line_indent = indent;
        self.has_line_comment = false;
        self.just_opened = false;
        self.column = indent * options.tab_width;
    }
}

/// Renders `root` from `arena` into a formatted string using `options`
#[must_use]
pub fn print_arena(arena: &DocArena, root: DocId, options: Options) -> String {
    let mut printer = Printer {
        commands: vec![Command {
            indent: 0,
            mode: Mode::Break,
            node: Some(root),
        }],
        suffixes: Vec::new(),
        group_modes: FxHashMap::default(),
        scratch: Vec::new(),
    };
    let mut writer = Writer {
        builder: String::with_capacity(arena.nodes.len().saturating_mul(8).max(64)),
        pending: String::new(),
        at_line_start: true,
        line_indent: 0,
        column: 0,
        has_line_comment: false,
        just_opened: false,
    };
    let mut needs_remeasure = false;

    loop {
        let Some(cmd) = printer.commands.pop() else {
            if printer.suffixes.is_empty() {
                break;
            }
            printer.flush_suffixes(-1, -1, false);
            continue;
        };

        let Some(node) = cmd.node else {
            writer.write_newline(cmd.indent, options);
            continue;
        };

        let item = &arena.nodes[node.0 as usize];
        match item.kind {
            Kind::Text => {
                let value = arena.resolve_text(item.text);
                if !printer.suffixes.is_empty()
                    && (value.starts_with("/*") || value.starts_with("//"))
                {
                    let waiting_indent = printer.suffixes[printer.suffixes.len() - 1].indent;
                    printer.suffixes.push(Suffix {
                        indent: waiting_indent,
                        mode: cmd.mode,
                        node,
                        breaks: true,
                    });
                    writer.column -=
                        i32::try_from(writer.pending.chars().count()).unwrap_or(i32::MAX);
                    writer.pending.clear();
                } else {
                    writer.write_text(value, options, cmd.indent);
                }
            }
            Kind::Concat => {
                if let Children::Slice(start, len) = item.children {
                    let s = start as usize;
                    let e = s + len as usize;
                    for &child in arena.children[s..e].iter().rev() {
                        printer.commands.push(Command {
                            indent: cmd.indent,
                            mode: cmd.mode,
                            node: Some(child),
                        });
                    }
                }
            }
            Kind::Indent => {
                if let Children::One(child) = item.children {
                    printer.commands.push(Command {
                        indent: cmd.indent + 1,
                        mode: cmd.mode,
                        node: Some(child),
                    });
                }
            }
            Kind::Group => {
                if let Children::One(child) = item.children {
                    let group_mode = if cmd.mode == Mode::Flat && !needs_remeasure {
                        if item.forced { Mode::Break } else { Mode::Flat }
                    } else {
                        needs_remeasure = false;
                        let remaining = options.print_width - writer.column;
                        if !item.forced && printer.fits(arena, child, Mode::Flat, remaining) {
                            Mode::Flat
                        } else {
                            Mode::Break
                        }
                    };
                    printer.commands.push(Command {
                        indent: cmd.indent,
                        mode: group_mode,
                        node: Some(child),
                    });
                    if item.id != -1 {
                        printer.group_modes.insert(item.id, group_mode);
                    }
                }
            }
            Kind::IfBreak => {
                let group_mode = if item.id == -1 {
                    cmd.mode
                } else {
                    printer.find_group_mode(item.id)
                };
                if let Children::Two(broken, flat) = item.children {
                    let picked = if group_mode == Mode::Break {
                        broken
                    } else {
                        flat
                    };
                    printer.commands.push(Command {
                        indent: cmd.indent,
                        mode: cmd.mode,
                        node: Some(picked),
                    });
                }
            }
            Kind::LineSuffix => {
                if let Children::One(child) = item.children {
                    printer.suffixes.push(Suffix {
                        indent: cmd.indent,
                        mode: cmd.mode,
                        node: child,
                        breaks: false,
                    });
                }
            }
            Kind::OpenSoftLine if cmd.mode == Mode::Flat => {}
            Kind::OpenLine | Kind::OpenSoftLine => {
                if cmd.mode == Mode::Flat {
                    needs_remeasure = true;
                }
                writer.write_newline(cmd.indent, options);
                if !printer.suffixes.is_empty() {
                    writer.just_opened = true;
                    printer.commands.push(cmd);
                    printer.flush_suffixes(cmd.indent, -1, false);
                }
            }
            Kind::HardLine if writer.just_opened => {}
            Kind::Line | Kind::SoftLine | Kind::HardLine => {
                if cmd.mode == Mode::Flat && item.kind != Kind::HardLine {
                    if item.kind == Kind::Line {
                        writer.write_text(" ", options, cmd.indent);
                    }
                } else {
                    if cmd.mode == Mode::Flat {
                        needs_remeasure = true;
                    }
                    if printer.suffixes.is_empty() {
                        writer.write_newline(cmd.indent, options);
                    } else {
                        printer.commands.push(cmd);
                        let follows_sibling = !printer.starts_with_closer(arena);
                        printer.flush_suffixes(-1, cmd.indent, follows_sibling);
                    }
                }
            }
            Kind::Verbatim => writer.write_verbatim(arena.resolve_text(item.text), options),
            Kind::BreakParent => {}
        }
    }

    writer.builder
}

// Text format reader for the `fmt-doc` tests

struct Frame {
    head: String,
    id: i32,
    has_id: bool,
    children: Vec<DocId>,
    line: i32,
    column: i32,
}

fn fail_at(line: i32, column: i32, message: &str) -> String {
    format!("{line}:{column}: {message}")
}

const fn is_word_byte(byte: u8) -> bool {
    byte.is_ascii_alphanumeric() || byte == b'-'
}

fn read_string(
    source: &str,
    start: usize,
    line: i32,
    column: i32,
) -> Result<(usize, String), String> {
    let bytes = source.as_bytes();
    let mut out = String::new();
    let mut offset = start + 1;
    while offset < bytes.len() {
        let byte = bytes[offset];
        if byte == b'"' {
            return Ok((offset + 1, out));
        }
        if byte == b'\n' {
            break;
        }
        if byte == b'\\' && offset + 1 < bytes.len() {
            let escaped = bytes[offset + 1];
            if escaped == b'n' {
                return Err(fail_at(line, column, "a text cannot hold a line break"));
            }
            if escaped == b't' {
                out.push('\t');
                offset += 2;
            } else {
                let ch = source[offset + 1..]
                    .chars()
                    .next()
                    .ok_or_else(|| fail_at(line, column, "unterminated text"))?;
                out.push(ch);
                offset += 1 + ch.len_utf8();
            }
        } else {
            let ch = source[offset..]
                .chars()
                .next()
                .ok_or_else(|| fail_at(line, column, "unterminated text"))?;
            out.push(ch);
            offset += ch.len_utf8();
        }
    }
    Err(fail_at(line, column, "unterminated text"))
}

fn close_frame(
    arena: &mut DocArena,
    frame: Frame,
    line: i32,
    column: i32,
) -> Result<DocId, String> {
    let count = frame.children.len();
    match frame.head.as_str() {
        "concat" => Ok(arena.concat(frame.children)),
        "join" => {
            let mut iter = frame.children.into_iter();
            let Some(separator) = iter.next() else {
                return Err(fail_at(frame.line, frame.column, "join needs a separator"));
            };
            Ok(arena.join(separator, iter))
        }
        "indent" | "group" | "suffix" | "group-id" => {
            if count != 1 {
                return Err(fail_at(
                    frame.line,
                    frame.column,
                    &format!("{} needs one form", frame.head),
                ));
            }
            let Some(inner) = frame.children.into_iter().next() else {
                return Err(fail_at(frame.line, frame.column, "missing child"));
            };
            match frame.head.as_str() {
                "indent" => Ok(arena.indent(inner)),
                "group" => Ok(arena.group(inner)),
                "suffix" => Ok(arena.line_suffix(inner)),
                _ => {
                    if !frame.has_id {
                        return Err(fail_at(frame.line, frame.column, "group-id needs a number"));
                    }
                    Ok(arena.group_with_id(inner, frame.id))
                }
            }
        }
        "ifbreak" | "ifbreak-id" => {
            if count != 2 {
                return Err(fail_at(
                    frame.line,
                    frame.column,
                    &format!("{} needs two forms", frame.head),
                ));
            }
            if frame.head == "ifbreak-id" && !frame.has_id {
                return Err(fail_at(
                    frame.line,
                    frame.column,
                    "ifbreak-id needs a number",
                ));
            }
            let mut iter = frame.children.into_iter();
            let (Some(broken), Some(flat)) = (iter.next(), iter.next()) else {
                return Err(fail_at(frame.line, frame.column, "missing children"));
            };
            Ok(arena.if_break(broken, flat, frame.id))
        }
        "" => Err(fail_at(line, column, "empty form")),
        other => Err(fail_at(
            frame.line,
            frame.column,
            &format!("unknown form {other}"),
        )),
    }
}

fn add_doc(frames: &mut [Frame], top_level: &mut Vec<DocId>, document: DocId) {
    if let Some(frame) = frames.last_mut() {
        frame.children.push(document);
    } else {
        top_level.push(document);
    }
}

fn read_word(
    frames: &mut [Frame],
    top_level: &mut Vec<DocId>,
    word: &str,
    line: i32,
    column: i32,
) -> Result<(), String> {
    if let Some(frame) = frames.last_mut() {
        if frame.head.is_empty() {
            word.clone_into(&mut frame.head);
            return Ok(());
        }
        if !frame.has_id && (frame.head == "group-id" || frame.head == "ifbreak-id") {
            let number = word
                .parse::<i32>()
                .map_err(|err| fail_at(line, column, &err.to_string()))?;
            frame.id = number;
            frame.has_id = true;
            return Ok(());
        }
    }
    let doc = match word {
        "line" => DocId::LINE,
        "softline" => DocId::SOFT_LINE,
        "hardline" => DocId::HARD_LINE,
        "breakparent" => DocId::BREAK_PARENT,
        _ => return Err(fail_at(line, column, &format!("unknown word {word}"))),
    };
    add_doc(frames, top_level, doc);
    Ok(())
}

/// # Errors
/// Returns `line:column: message` when the document text is malformed
pub fn read_document(source: &str, arena: &mut DocArena) -> Result<DocId, String> {
    let bytes = source.as_bytes();
    let mut frames: Vec<Frame> = Vec::new();
    let mut top_level: Vec<DocId> = Vec::new();
    let mut offset = 0_usize;
    let mut line = 1_i32;
    let mut line_start = 0_usize;

    while offset < bytes.len() {
        let byte = bytes[offset];
        let column = i32::try_from(offset - line_start + 1).unwrap_or(i32::MAX);
        match byte {
            b'\n' => {
                line += 1;
                offset += 1;
                line_start = offset;
            }
            b' ' | b'\t' | b'\r' => offset += 1,
            b';' => {
                while offset < bytes.len() && bytes[offset] != b'\n' {
                    offset += 1;
                }
            }
            b'(' => {
                frames.push(Frame {
                    head: String::new(),
                    id: -1,
                    has_id: false,
                    children: Vec::new(),
                    line,
                    column,
                });
                offset += 1;
            }
            b')' => {
                let Some(frame) = frames.pop() else {
                    return Err(fail_at(line, column, "unexpected )"));
                };
                let closed = close_frame(arena, frame, line, column)?;
                add_doc(&mut frames, &mut top_level, closed);
                offset += 1;
            }
            b'"' => {
                let (end, value) = read_string(source, offset, line, column)?;
                offset = end;
                let doc = arena.text(value);
                add_doc(&mut frames, &mut top_level, doc);
            }
            b if is_word_byte(b) => {
                let start = offset;
                while offset < bytes.len() && is_word_byte(bytes[offset]) {
                    offset += 1;
                }
                read_word(
                    &mut frames,
                    &mut top_level,
                    &source[start..offset],
                    line,
                    column,
                )?;
            }
            _ => {
                let ch = source[offset..].chars().next().unwrap_or('?');
                return Err(fail_at(line, column, &format!("unexpected character {ch}")));
            }
        }
    }

    if let Some(unclosed) = frames.last() {
        return Err(fail_at(unclosed.line, unclosed.column, "unclosed ("));
    }
    if top_level.len() != 1 {
        return Err(fail_at(1, 1, "expected one document"));
    }
    Ok(top_level.swap_remove(0))
}

/// Runs a `fmt-doc` script (option lines starting with `@` followed by a document form)
///
/// # Errors
/// Returns an error string on invalid `@` options or malformed document text
pub fn format_doc_script(source: &str) -> Result<String, String> {
    let mut options = Options::default();
    let mut body = String::new();
    for line in source.split('\n') {
        if line.starts_with('@') {
            let words: Vec<&str> = line.trim().split(' ').collect();
            let name = words[0];
            match name {
                "@useTabs" => options.use_tabs = true,
                "@width" | "@tabWidth" => {
                    if words.len() != 2 {
                        return Err(format!("{name} needs a number"));
                    }
                    let number = words[1].parse::<i32>().map_err(|err| err.to_string())?;
                    if name == "@width" {
                        options.print_width = number;
                    } else {
                        options.tab_width = number;
                    }
                }
                _ => return Err(format!("unknown option {name}")),
            }
        } else {
            body.push_str(line);
        }
        body.push('\n');
    }
    with_pooled_arena(|arena| {
        let document = read_document(&body, arena).map_err(|err| format!("error {err}"))?;
        Ok(print_arena(arena, document, options))
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn arena_prints_groups_if_break_suffixes_verbatim_and_open_lines() {
        let mut arena = DocArena::new();
        let comma = arena.static_text(",");
        let comma_sep = arena.concat([comma, DocId::LINE]);
        let nested_words = [
            arena.static_text("nested"),
            DocId::LINE,
            arena.text("value"),
        ];
        let nested_concat = arena.concat(nested_words);
        let nested_grp = arena.group(nested_concat);
        let alpha = arena.text("alpha");
        let beta = arena.text(String::from("beta"));
        let joined = arena.join(comma_sep, [alpha, beta, nested_grp]);
        let trailing_comma = arena.static_text(",");
        let trailing = arena.if_break(trailing_comma, DocId::EMPTY, -1);
        let arg_inner = arena.concat([DocId::SOFT_LINE, joined, trailing]);
        let arg_block = arena.indent(arg_inner);
        let fn_open = arena.static_text("fn(");
        let fn_close = arena.static_text(")");
        let call_inner = arena.concat([fn_open, arg_block, DocId::SOFT_LINE, fn_close]);
        let call = arena.group_with_id(call_inner, 42);
        let broke_tag = arena.static_text(" /* broke */");
        let flat_tag = arena.static_text(" /* flat */");
        let tag = arena.if_break(broke_tag, flat_tag, 42);
        let body_word = arena.text("body");
        let verb = arena.verbatim("/* keep\n   indent */");
        let block_inner = arena.concat([
            DocId::OPEN_LINE,
            DocId::HARD_LINE,
            body_word,
            DocId::LINE,
            verb,
        ]);
        let block_body = arena.indent(block_inner);
        let inner_word = arena.static_text("inner");
        let soft_inner = arena.concat([DocId::OPEN_SOFT_LINE, inner_word]);
        let soft_body = arena.indent(soft_inner);
        let bracket_close = arena.static_text("]");
        let soft_grp_inner = arena.concat([soft_body, DocId::SOFT_LINE, bracket_close]);
        let soft_grp = arena.group(soft_grp_inner);
        let forced_word = arena.static_text("forced");
        let line_word = arena.static_text("line");
        let forced_inner = arena.concat([forced_word, DocId::LINE, DocId::BREAK_PARENT, line_word]);
        let forced_grp = arena.group(forced_inner);
        let suffix_word = arena.static_text(" // trailing");
        let suffix = arena.line_suffix(suffix_word);
        let brace_open = arena.static_text(" {");
        let brace_close = arena.static_text("}");
        let bracket_open = arena.static_text(" [");
        let root = arena.concat([
            call,
            tag,
            brace_open,
            suffix,
            block_body,
            DocId::HARD_LINE,
            brace_close,
            bracket_open,
            soft_grp,
            forced_grp,
        ]);

        let out_12 = print_arena(
            &arena,
            root,
            Options {
                print_width: 12,
                tab_width: 2,
                use_tabs: false,
            },
        );
        assert_eq!(
            out_12,
            "fn(\n  alpha,\n  beta,\n  nested\n  value,\n) /* broke */ {\n   // trailing\n\n  body\n  /* keep\n   indent */\n} [\n  inner\n]forced\nline"
        );

        let out_80_tabs = print_arena(
            &arena,
            root,
            Options {
                print_width: 80,
                tab_width: 2,
                use_tabs: true,
            },
        );
        assert_eq!(
            out_80_tabs,
            "fn(alpha, beta, nested value) /* flat */ {\n\t // trailing\n\n\tbody\n\t/* keep\n   indent */\n} [inner]forced\nline"
        );
    }

    #[test]
    fn pooled_arena_resets_retains_normal_capacity_and_shrinks_oversized() {
        let initial_cap = with_pooled_arena(|arena| {
            assert_eq!(arena.len(), FIXED_NODE_COUNT);
            assert!(arena.is_empty());
            let parts: Vec<DocId> = (0..128).map(|i| arena.text(format!("item_{i}"))).collect();
            let doc = arena.join(DocId::LINE, parts);
            let out = print_arena(arena, doc, Options::default());
            assert!(out.contains("item_127"));
            assert_eq!(arena.flat_width(doc, 100), 101);
            arena.nodes.capacity()
        });

        with_pooled_arena(|arena| {
            assert_eq!(arena.len(), FIXED_NODE_COUNT);
            assert!(arena.is_empty());
            assert!(arena.nodes.capacity() >= initial_cap);
            let inner = with_pooled_arena(|nested| {
                let d = nested.static_text("nested");
                print_arena(nested, d, Options::default())
            });
            assert_eq!(inner, "nested");
            assert_eq!(arena.concat([]), DocId::EMPTY);
            assert_eq!(arena.join(DocId::LINE, []), DocId::EMPTY);
            let single = arena.static_text("only");
            assert_eq!(arena.concat([single]), single);
            assert_eq!(arena.join(DocId::LINE, [single]), single);

            for _ in 0..45_000 {
                let _ = arena.static_text("x");
            }
            assert!(arena.nodes.capacity() * size_of::<DocNode>() > MAX_POOLED_ARENA_BYTES);
        });

        with_pooled_arena(|arena| {
            assert_eq!(arena.len(), FIXED_NODE_COUNT);
            assert!(arena.nodes.capacity() * size_of::<DocNode>() <= MAX_POOLED_ARENA_BYTES);
        });
    }
}
