//! The collections the port shares: Narra's `Map` and `Set` keep insertion order, and
//! checker tables are indexed by Narra `int` values, which can be the sentinel -1

use std::hint::likely;
use std::ops::{Index, IndexMut};

use indexmap::{IndexMap, IndexSet};
use rustc_hash::FxBuildHasher;

/// A Narra `Map`: iteration visits keys in first-insertion order
pub type Map<K, V> = IndexMap<K, V, FxBuildHasher>;

/// A Narra `Set` (std/set): values in the order they were added
pub type Set<T> = IndexSet<T, FxBuildHasher>;

/// A checker table (`Array<T>` indexed by `int`)
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Table<T>(pub Vec<T>);

impl<T> Default for Table<T> {
    fn default() -> Self {
        Self(Vec::new())
    }
}

impl<T> Table<T> {
    /// Creates an empty table
    #[must_use]
    pub const fn new() -> Self {
        Self(Vec::new())
    }

    /// Creates a table containing `count` clones of `value` (empty when `count <= 0`)
    #[must_use]
    pub fn filled(value: T, count: i32) -> Self
    where
        T: Clone,
    {
        Self(vec![value; usize::try_from(count).unwrap_or(0)])
    }

    /// Returns the number of entries as a Narra `int`
    #[must_use]
    #[expect(
        clippy::cast_possible_truncation,
        clippy::cast_possible_wrap,
        reason = "tables stay far below i32::MAX entries"
    )]
    pub const fn len(&self) -> i32 {
        self.0.len() as i32
    }

    /// Returns whether the table contains no entries
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    /// Pushes value and returns its index
    pub fn push(&mut self, value: T) -> i32 {
        self.0.push(value);
        self.len() - 1
    }

    /// Returns the entry at `index`, or `None` for negative or out-of-bounds indices
    #[inline]
    #[must_use]
    pub fn get(&self, index: i32) -> Option<&T> {
        if likely(index >= 0) {
            self.0.get(index.cast_unsigned() as usize)
        } else {
            None
        }
    }

    /// Returns an iterator over table entries in index order
    pub fn iter(&self) -> std::slice::Iter<'_, T> {
        self.0.iter()
    }
}

impl<T> Index<i32> for Table<T> {
    type Output = T;

    #[expect(
        clippy::cast_sign_loss,
        reason = "a negative index is a bug, as in upstream"
    )]
    fn index(&self, index: i32) -> &T {
        &self.0[index as usize]
    }
}

impl<T> IndexMut<i32> for Table<T> {
    #[expect(
        clippy::cast_sign_loss,
        reason = "a negative index is a bug, as in upstream"
    )]
    fn index_mut(&mut self, index: i32) -> &mut T {
        &mut self.0[index as usize]
    }
}

impl<'a, T> IntoIterator for &'a Table<T> {
    type IntoIter = std::slice::Iter<'a, T>;
    type Item = &'a T;

    fn into_iter(self) -> Self::IntoIter {
        self.0.iter()
    }
}

impl<T> FromIterator<T> for Table<T> {
    fn from_iter<I: IntoIterator<Item = T>>(iter: I) -> Self {
        Self(iter.into_iter().collect())
    }
}
