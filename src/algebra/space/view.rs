//! Borrowed access to stored pieces for clients inside the crate.
//!
//! A client visits endpoint pairs and keys caches by stored identity. It needs neither the piece maps of
//! [`Relation`] and [`Set`] nor the tests of a clause.
use crate::algebra::{Key, Relation, Set, Space, Union};
use crate::solver::{Clause, Formula};
use std::collections::BTreeMap;
use std::sync::Arc;

/// One declared endpoint pair of a relation. Its points use the input
/// coordinates of `source` and the output coordinates of `target`.
#[derive(Clone, Copy, Debug)]
pub(crate) struct PairView<'a> {
    pub(crate) source: &'a Space,
    pub(crate) target: &'a Space,
    pub(crate) points: &'a Formula,
}

impl<K: Key> Union<K> {
    /// The stored points of one declared space, or of one declared pair of spaces.
    pub(crate) fn points_in(&self, key: &K) -> Option<&Formula> {
        self.0.get(key)
    }
}

impl Relation {
    /// Every declared endpoint pair in key order, including pairs without points.
    pub(crate) fn pair_views(&self) -> impl ExactSizeIterator<Item = PairView<'_>> + Clone {
        self.0.iter().map(|((source, target), points)| PairView { source, target, points })
    }
}

impl Set {
    /// Every declared space in key order with its points over input coordinates.
    pub(crate) fn space_views(&self) -> impl ExactSizeIterator<Item = (&Space, &Formula)> + Clone {
        self.0.iter()
    }
}

/// The stored form of some points as an exact key. Equal identities have equal
/// points. Equal points can still have different identities.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct Identity<'a>(&'a [Clause]);

impl<'a> Identity<'a> {
    pub(crate) fn of(points: &'a Formula) -> Self {
        Self(points.clauses())
    }
}

/// Values keyed by the identity of stored points. A lookup borrows the points.
/// Tables share the keys they copy from each other.
#[derive(Debug)]
pub(crate) struct PieceMap<V>(BTreeMap<Arc<[Clause]>, V>);

impl<V> Default for PieceMap<V> {
    fn default() -> Self {
        Self(BTreeMap::new())
    }
}

impl<V> PieceMap<V> {
    pub(crate) fn get(&self, points: &Formula) -> Option<&V> {
        self.0.get(points.clauses())
    }

    pub(crate) fn insert(&mut self, points: &Formula, value: V) {
        self.0.insert(Arc::from(points.clauses()), value);
    }

    /// Copy the entry of `points` from `other` and return its value here.
    pub(crate) fn adopt(&mut self, other: &Self, points: &Formula) -> Option<&V>
    where
        V: Clone,
    {
        let (key, value) = other.0.get_key_value(points.clauses())?;
        Some(self.0.entry(key.clone()).or_insert_with(|| value.clone()))
    }
}
