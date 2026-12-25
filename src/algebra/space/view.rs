//! Borrowed access to stored pieces for clients inside the crate.
//!
//! A client visits endpoint pairs, restricts their points by the sign of affine
//! forms and keys caches by stored identity. It needs neither the piece maps of
//! [`Relation`] and [`Set`] nor the tests of a clause.
use crate::algebra::{Key, Relation, Set, Side, Space, Union, lex_less};
use crate::solver::{Atom, Clause, Formula};
use crate::{Affine, Result};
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

/// A sign test on an integer affine form.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Sign {
    Negative,
    Zero,
    Positive,
    Nonzero,
}

impl Sign {
    pub(crate) fn predicate(self, form: Affine) -> Formula {
        Formula::all([self.test(form)])
    }

    pub(in crate::algebra) fn test(self, form: Affine) -> Atom {
        match self {
            Self::Negative => Atom::ge(-form - Affine::constant(1)),
            Self::Zero => Atom::eq(form),
            Self::Nonzero => Atom::ne(form),
            Self::Positive => Atom::ge(form - Affine::constant(1)),
        }
    }
}

/// The points of `points` where every form has its sign.
pub(crate) fn where_signs(
    points: &Formula,
    forms: impl IntoIterator<Item = (Affine, Sign)>,
) -> Result<Formula> {
    points.and(&Formula::all(forms.into_iter().map(|(form, sign)| sign.test(form))))
}

/// The pairs whose endpoints agree on each of their first `n` coordinates.
pub(crate) fn same_coordinates(n: usize) -> Formula {
    let equal = Side::Input
        .vars(n)
        .zip(Side::Output.vars(n))
        .map(|(a, b)| Atom::eq(Affine::variable(a) - Affine::variable(b)));
    Formula::all(equal)
}

/// The pairs whose second endpoint does not come after the first lexicographically.
pub(crate) fn lex_not_after(n: usize) -> Formula {
    let mut bad = lex_less(Side::Output, Side::Input, n);
    bad.union(&same_coordinates(n));
    bad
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
