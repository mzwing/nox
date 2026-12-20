//! Per-file arena storage and 1-based typed handles for AST nodes

use std::num::NonZeroU32;
use std::ops::{Index, IndexMut};

use crate::ast::{Expr, Pattern, Stmt};

macro_rules! define_arena_id {
    ($name:ident, $doc:literal) => {
        #[doc = $doc]
        #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
        #[repr(transparent)]
        pub struct $name(NonZeroU32);

        impl $name {
            /// Returns the 0-based index into the owning `AstArena` slice
            #[must_use]
            pub const fn index(self) -> usize {
                (self.0.get() - 1) as usize
            }

            /// Wraps a 0-based slice index into a 1-based arena handle
            ///
            /// # Panics
            /// Panics if `index + 1` overflows `u32`
            #[must_use]
            pub fn from_index(index: usize) -> Self {
                let one_based = index
                    .checked_add(1)
                    .and_then(|value| u32::try_from(value).ok())
                    .and_then(NonZeroU32::new)
                    .expect("AST arena exceeded u32 capacity");
                Self(one_based)
            }
        }
    };
}

define_arena_id!(ExprId, "Per-file 1-based handle to an `Expr` in `AstArena`");
define_arena_id!(StmtId, "Per-file 1-based handle to a `Stmt` in `AstArena`");
define_arena_id!(
    PatId,
    "Per-file 1-based handle to a `Pattern` in `AstArena`"
);

const _: () = assert!(
    size_of::<Option<ExprId>>() == 4,
    "Option<ExprId> must keep niche"
);
const _: () = assert!(
    size_of::<Option<StmtId>>() == 4,
    "Option<StmtId> must keep niche"
);
const _: () = assert!(
    size_of::<Option<PatId>>() == 4,
    "Option<PatId> must keep niche"
);

/// Contiguous per-file storage for expressions, statements, and patterns
#[derive(Clone, Debug, Default)]
pub struct AstArena {
    exprs: Vec<Expr>,
    stmts: Vec<Stmt>,
    patterns: Vec<Pattern>,
}

impl AstArena {
    /// Creates an empty AST arena with no preallocated capacity
    #[must_use]
    pub const fn new() -> Self {
        Self {
            exprs: Vec::new(),
            stmts: Vec::new(),
            patterns: Vec::new(),
        }
    }

    /// Creates an arena pre-sized heuristically from the source byte length
    #[must_use]
    pub fn with_capacity_for_source(source_len: usize) -> Self {
        if source_len == 0 {
            return Self::new();
        }
        Self {
            exprs: Vec::with_capacity((source_len / 16).max(8)),
            stmts: Vec::with_capacity((source_len / 48).max(4)),
            patterns: Vec::with_capacity(source_len / 128),
        }
    }

    /// Stores `expr` in the arena and returns its 1-based handle
    ///
    /// # Panics
    /// Panics if expression storage exceeds `u32::MAX` entries
    pub fn alloc_expr(&mut self, expr: Expr) -> ExprId {
        let id = ExprId::from_index(self.exprs.len());
        self.exprs.push(expr);
        id
    }

    /// Stores `stmt` in the arena and returns its 1-based handle
    ///
    /// # Panics
    /// Panics if statement storage exceeds `u32::MAX` entries
    pub fn alloc_stmt(&mut self, stmt: Stmt) -> StmtId {
        let id = StmtId::from_index(self.stmts.len());
        self.stmts.push(stmt);
        id
    }

    /// Stores `pattern` in the arena and returns its 1-based handle
    ///
    /// # Panics
    /// Panics if pattern storage exceeds `u32::MAX` entries
    pub fn alloc_pattern(&mut self, pattern: Pattern) -> PatId {
        let id = PatId::from_index(self.patterns.len());
        self.patterns.push(pattern);
        id
    }

    /// Returns all allocated expression nodes in insertion order
    #[must_use]
    pub fn exprs(&self) -> &[Expr] {
        &self.exprs
    }

    /// Returns all allocated statement nodes in insertion order
    #[must_use]
    pub fn stmts(&self) -> &[Stmt] {
        &self.stmts
    }

    /// Returns all allocated pattern nodes in insertion order
    #[must_use]
    pub fn patterns(&self) -> &[Pattern] {
        &self.patterns
    }

    /// Returns mutable access to all allocated expression nodes
    pub fn exprs_mut(&mut self) -> &mut [Expr] {
        &mut self.exprs
    }

    /// Returns mutable access to all allocated statement nodes
    pub fn stmts_mut(&mut self) -> &mut [Stmt] {
        &mut self.stmts
    }

    /// Returns mutable access to all allocated pattern nodes
    pub fn patterns_mut(&mut self) -> &mut [Pattern] {
        &mut self.patterns
    }

    /// Returns the total number of stored expressions, statements, and patterns
    #[must_use]
    pub const fn len(&self) -> usize {
        self.exprs.len() + self.stmts.len() + self.patterns.len()
    }

    /// Returns whether the arena holds no expression, statement, or pattern nodes
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.exprs.is_empty() && self.stmts.is_empty() && self.patterns.is_empty()
    }

    /// Releases spare capacity from the expression, statement, and pattern vectors
    pub fn shrink_to_fit(&mut self) {
        self.exprs.shrink_to_fit();
        self.stmts.shrink_to_fit();
        self.patterns.shrink_to_fit();
    }

    pub(crate) fn truncate(&mut self, exprs: usize, stmts: usize, patterns: usize) {
        self.exprs.truncate(exprs);
        self.stmts.truncate(stmts);
        self.patterns.truncate(patterns);
    }
}

impl Index<ExprId> for AstArena {
    type Output = Expr;

    fn index(&self, index: ExprId) -> &Self::Output {
        &self.exprs[index.index()]
    }
}

impl IndexMut<ExprId> for AstArena {
    fn index_mut(&mut self, index: ExprId) -> &mut Self::Output {
        &mut self.exprs[index.index()]
    }
}

impl Index<StmtId> for AstArena {
    type Output = Stmt;

    fn index(&self, index: StmtId) -> &Self::Output {
        &self.stmts[index.index()]
    }
}

impl IndexMut<StmtId> for AstArena {
    fn index_mut(&mut self, index: StmtId) -> &mut Self::Output {
        &mut self.stmts[index.index()]
    }
}

impl Index<PatId> for AstArena {
    type Output = Pattern;

    fn index(&self, index: PatId) -> &Self::Output {
        &self.patterns[index.index()]
    }
}

impl IndexMut<PatId> for AstArena {
    fn index_mut(&mut self, index: PatId) -> &mut Self::Output {
        &mut self.patterns[index.index()]
    }
}
