//! The stored form of sets and relations, and the operations that do not look at coordinates.
use super::{Side, bind_known, parameter};
use crate::algebra::{Key, Space};
use crate::name::Var;
use crate::runtime::{self, Traversal};
use crate::solver::{Atom, Clause, Formula};
use crate::{Affine, Int, Name, Result, Values, invalid};
use std::collections::{BTreeMap, BTreeSet, HashMap, btree_map::Entry};

pub(crate) type Pair = (Space, Space);

/// The tuple space at one end of a pair.
pub(in crate::algebra) fn endpoint(pair: &Pair, side: Side) -> &Space {
    match side {
        Side::Input => &pair.0,
        Side::Output => &pair.1,
        Side::Temporary => unreachable!("a temporary is not a relation endpoint"),
    }
}
pub(in crate::algebra) type Pieces<K> = BTreeMap<K, Formula>;

/// The piece pairs that one `coalesce` compares at most.
pub(crate) const COALESCE_PAIRS: usize = 50_000_000;

/// Integer tuples in named spaces with a sorted list of declared parameters. The key tells what
/// a member is: a point of a [`Set`] or a pair of points of a [`Relation`]. Code that takes
/// either is generic over its [`Key`](crate::Key). Equality and hashing compare the stored pieces, not the
/// members.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Union<K>(pub(crate) Pieces<K>, pub(crate) Vec<Name>);

/// A union of integer tuple spaces.
pub type Set = Union<Space>;

/// Integer pairs across tuple spaces. Composition follows traversal order.
pub type Relation = Union<(Space, Space)>;

impl<K> serde::Serialize for Union<K>
where
    Self: std::fmt::Display,
{
    fn serialize<S: serde::Serializer>(&self, out: S) -> std::result::Result<S::Ok, S::Error> {
        out.collect_str(self)
    }
}

impl<'de, K> serde::Deserialize<'de> for Union<K>
where
    Self: std::str::FromStr<Err = crate::Error>,
{
    fn deserialize<D: serde::Deserializer<'de>>(input: D) -> std::result::Result<Self, D::Error> {
        let text = <String as serde::Deserialize>::deserialize(input)?;
        text.parse().map_err(serde::de::Error::custom)
    }
}

impl<K> Default for Union<K> {
    fn default() -> Self {
        Self(Pieces::new(), Vec::new())
    }
}

// Exact probes need no key order. Borrow the pieces so traversal and the
// result still follow the ordered map. Avoid a full scan for sparse queries.
pub(in crate::algebra) fn lookup<'a, K: Ord + std::hash::Hash>(
    pieces: &'a Pieces<K>,
    probes: usize,
) -> Result<impl Fn(&K) -> Option<&'a Formula>> {
    let index = if pieces.len() > 1 && pieces.len() <= probes {
        Traversal::default().add(pieces.len())?;
        Some(pieces.iter().collect::<HashMap<_, _>>())
    } else {
        None
    };
    Ok(move |key: &K| match &index {
        Some(index) => index.get(key).copied(),
        None => pieces.get(key),
    })
}

// Pair keys sort by input first. Seek directly to its output range.
pub(in crate::algebra) fn outputs_from<'a>(
    pieces: &'a Pieces<Pair>,
    input: &Space,
) -> impl Iterator<Item = (&'a Space, &'a Formula)> {
    pieces
        .range((input.clone(), Space::PARAMETERS)..)
        .take_while(move |((a, _), _)| a == input)
        .map(|((_, b), f)| (b, f))
}

fn include_free_parameters(names: &mut Vec<Name>, formula: &Formula) {
    for name in formula.variables().filter_map(parameter) {
        if let Err(index) = names.binary_search(&name) {
            names.insert(index, name);
        }
    }
}

/// The sorted union of two sorted parameter lists.
pub(crate) fn aligned(left: &[Name], right: &[Name]) -> Vec<Name> {
    let mut names = left.to_vec();
    include_params(&mut names, right);
    names
}

pub(in crate::algebra) fn include_params(names: &mut Vec<Name>, extra: &[Name]) {
    if extra.is_empty() || names == extra {
        return;
    }
    names.extend_from_slice(extra);
    names.sort_unstable();
    names.dedup();
}

/// The sorted parameter list `names`, which must cover `current`.
pub(in crate::algebra) fn ordered_params(current: &[Name], names: &[Name]) -> Result<Vec<Name>> {
    let mut sorted = names.to_vec();
    sorted.sort_unstable();
    sorted.dedup();
    if sorted.len() != names.len() || current.iter().any(|n| sorted.binary_search(n).is_err()) {
        return Err(invalid("expected unique names covering all parameters"));
    }
    Ok(sorted)
}

/// Append `added` to `known`. The clauses of `known` stay as they are unless they have locals to
/// number or a copy among the new ones.
fn join(known: &mut Formula, added: Formula) {
    let added = added.canonical();
    let settled = {
        let copies: BTreeSet<&Clause> = added.clauses().iter().collect();
        !known.variables().any(Var::is_local)
            && !known.clauses().iter().any(|row| copies.contains(row))
    };
    known.append(added);
    if !settled {
        *known = std::mem::take(known).canonical();
    }
}

/// Collect an owned union, moving clauses.
impl<K: Key> FromIterator<Self> for Union<K> {
    fn from_iter<T: IntoIterator<Item = Self>>(iter: T) -> Self {
        let mut pieces = iter.into_iter();
        let mut out = pieces.next().unwrap_or_default();
        let mut added = Pieces::new();
        for piece in pieces {
            include_params(&mut out.1, &piece.1);
            for (key, f) in piece.0 {
                added.entry(key).or_default().append(f);
            }
        }
        for (key, known) in &mut out.0 {
            join(known, added.remove(key).unwrap_or_default());
        }
        out.0.extend(added.into_iter().map(|(key, f)| (key, f.canonical())));
        out
    }
}

/// The operations of sets and relations alike.
impl<K: Key> Union<K> {
    /// Retain declared parameters and include every free parameter introduced by a transform.
    pub(crate) fn derived(pieces: Pieces<K>, declared: &[Name]) -> Self {
        let mut names = declared.to_vec();
        for formula in pieces.values() {
            include_free_parameters(&mut names, formula);
        }
        Self(pieces, names)
    }

    pub(in crate::algebra) fn with_pieces(&self, pieces: Pieces<K>) -> Self {
        Self(pieces, self.1.clone())
    }

    /// Give each piece the key and the formula of `change`. Pieces with equal keys merge without
    /// copies.
    pub(in crate::algebra) fn map_pieces<L: Key>(
        &self,
        mut change: impl FnMut(&K, &Formula) -> Result<(L, Formula)>,
    ) -> Result<Union<L>> {
        let mut out = Union(Pieces::new(), self.1.clone());
        let mut merged = BTreeSet::new();
        let mut visits = Traversal::default();
        for (key, f) in &self.0 {
            visits.step()?;
            let (key, piece) = change(key, f)?;
            match out.0.entry(key) {
                Entry::Vacant(entry) => {
                    entry.insert(piece);
                }
                Entry::Occupied(mut entry) => {
                    entry.get_mut().append(piece);
                    merged.insert(entry.key().clone());
                }
            }
        }
        for (_, f) in out.0.iter_mut().filter(|(key, _)| merged.contains(*key)) {
            *f = std::mem::take(f).canonical();
        }
        Ok(out)
    }

    /// Change each formula under its key, in parallel for many keys. A key without a result
    /// goes. The result also declares the sorted parameters `names`.
    pub(in crate::algebra) fn transform(
        &self,
        names: &[Name],
        change: impl Fn(&K, &Formula) -> Option<Result<Formula>> + Sync,
    ) -> Result<Self> {
        Traversal::default().add(self.0.len())?;
        let pieces = runtime::map(self.0.iter(), |(k, f)| {
            Ok(change(k, f).transpose()?.map(|g| (k.clone(), g)))
        })?;
        Ok(Self(pieces.into_iter().flatten().collect(), aligned(&self.1, names)))
    }

    /// Like [`Self::transform`], keeping every key and the declared parameters.
    pub(in crate::algebra) fn refine(
        &self,
        change: impl Fn(&K, &Formula) -> Result<Formula> + Sync,
    ) -> Result<Self> {
        self.transform(&[], |key, f| Some(change(key, f)))
    }

    /// Rewrite each formula in place.
    pub(in crate::algebra) fn each(mut self, change: impl FnMut(&mut Formula)) -> Self {
        self.0.values_mut().for_each(change);
        self
    }

    /// The same pieces without copies, where copies can differ in the names of their
    /// locals and in locals that repeat another one.
    pub(in crate::algebra) fn canonical(self) -> Self {
        self.each(|f| *f = std::mem::take(f).canonical())
    }

    /// The declared parameters in name order, including parameters that no
    /// constraint uses.
    pub fn parameters(&self) -> &[Name] {
        &self.1
    }

    /// The declared spaces, or pairs of spaces, in order, including those without pieces.
    pub fn keys(&self) -> impl ExactSizeIterator<Item = &K> {
        self.0.keys()
    }

    /// Substitute the supplied parameter values in every piece.
    /// Remove bound names from [`Self::parameters`]. Unbound names
    /// stay symbolic. Ignore extra bindings.
    pub fn bind(&self, values: &Values) -> Result<Self> {
        let mut visits = Traversal::default();
        let mut pieces = Pieces::new();
        for (key, points) in &self.0 {
            visits.add(points.clauses().len().max(1))?;
            pieces.insert(key.clone(), bind_known(points, values));
        }
        let unbound = self.1.iter().copied().filter(|name| !values.contains_key(name));
        Ok(Self(pieces, unbound.collect()))
    }

    /// Declare exactly `names`. They must cover the present parameters.
    pub fn align_params(&self, names: &[Name]) -> Result<Self> {
        let params = ordered_params(&self.1, names)?;
        Ok(Self(self.0.clone(), params))
    }

    #[must_use]
    pub fn union(&self, other: &Self) -> Self {
        Self::union_all([self, other])
    }

    /// Merge many inputs without repeatedly cloning the accumulated union.
    pub fn union_all<'a>(pieces: impl IntoIterator<Item = &'a Self>) -> Self {
        pieces.into_iter().cloned().collect()
    }

    /// Add all members of the candidate and return exactly those absent before the update.
    /// A covered candidate yields `Some` with zero pieces. On `None` (insufficient
    /// budget) or an error, the receiver is unchanged.
    ///
    /// The budget counts pieces in the inputs and difference, plus comparisons during
    /// subtraction and merging. The union has at most the combined input piece count.
    /// Use [`crate::Request`] for nested solver work.
    pub fn try_extend(&mut self, candidate: &Self, budget: usize) -> Result<Option<Self>> {
        let mut visits = Traversal::default();
        visits.add(self.0.len())?;
        let inputs = self.piece_count() + candidate.piece_count();
        let Some(mut left) = budget.checked_sub(inputs) else { return Ok(None) };
        let mut updates = Pieces::new();
        let mut delta = Pieces::new();
        let empty = Formula::default();
        for (key, incoming) in &candidate.0 {
            visits.step()?;
            let known = self.0.get(key).unwrap_or(&empty);
            let Some(mut fresh) = incoming.without_bounded(known, &mut left)? else {
                return Ok(None);
            };
            let Some(rest) = left.checked_sub(fresh.clauses().len()) else { return Ok(None) };
            left = rest;
            if !fresh.feasible()? {
                fresh = Formula::default();
            }
            if !fresh.clauses().is_empty() {
                let mut union = known.clone();
                if !union.extend_merged(incoming, &mut left)? {
                    return Ok(None);
                }
                updates.insert(key.clone(), union);
            } else if !self.0.contains_key(key) {
                updates.insert(key.clone(), Formula::default());
            }
            delta.insert(key.clone(), fresh);
        }
        runtime::check()?;
        self.0.extend(updates);
        self.1 = aligned(&self.1, &candidate.1);
        Ok(Some(self.with_pieces(delta)))
    }

    pub fn intersection(&self, other: &Self) -> Result<Self> {
        Ok(self.transform(&other.1, |k, f| Some(f.and(other.0.get(k)?)))?.canonical())
    }

    pub fn difference(&self, other: &Self) -> Result<Self> {
        let rest = self.transform(&other.1, |k, f| {
            Some(other.0.get(k).map_or_else(|| Ok(f.clone()), |g| f.minus(g)))
        })?;
        Ok(rest.canonical())
    }

    /// Does every member of `self` belong to `other` at every parameter binding?
    pub fn is_subset(&self, other: &Self) -> Result<bool> {
        let empty = Formula::default();
        let counterexample = runtime::first(self.0.iter(), |(space, f)| {
            let g = other.0.get(space).unwrap_or(&empty);
            Ok((!f.is_subset(g)?).then_some(()))
        })?;
        Ok(counterexample.is_none())
    }

    /// Compare membership at every parameter binding. Rust's `==`
    /// compares the stored pieces and parameter declarations.
    /// For repeated queries see [`Self::prepare_comparison`].
    pub fn is_equal(&self, other: &Self) -> Result<bool> {
        Ok(self.is_subset(other)? && other.is_subset(self)?)
    }

    /// True if every parameter binding yields an empty result.
    pub fn is_empty(&self) -> Result<bool> {
        let mut visits = Traversal::default();
        for points in self.0.values() {
            visits.step()?;
            if points.feasible()? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Lattice points in the closed convex hull, per tuple space.
    /// Parameters are joint coordinates. Use [`Self::bind`] first
    /// to take the hull of one fiber. The hull can fill integer
    /// holes. Use [`Self::simplify`] to preserve all holes.
    pub fn integer_hull(&self) -> Result<Self> {
        self.map_pieces(|key, f| Ok((key.clone(), f.integer_hull()?)))
    }

    /// Drop pieces whose constraints imply those of another piece.
    /// This cheap syntactic check preserves membership. When the
    /// comparison budget runs out, the remaining pieces stay.
    #[must_use]
    pub fn coalesce(&self) -> Self {
        let mut pairs = COALESCE_PAIRS;
        self.clone().each(|f| f.absorb_within(&mut pairs))
    }

    /// Remove implied constraints and merge pieces when the union
    /// keeps exactly the same members. For a cheaper first pass,
    /// use [`Self::coalesce`].
    pub fn simplify(&self) -> Result<Self> {
        let everywhere = Formula::all([]);
        self.refine(|_, f| crate::solver::reduce(f, &everywhere))
    }

    /// Simplify under an assumption. The result agrees with `self`
    /// inside `context` and may differ outside it. Use [`Self::intersection`]
    /// to exclude everything outside the context.
    pub fn gist(&self, context: &Self) -> Result<Self> {
        let nowhere = Formula::default();
        self.refine(|key, f| crate::solver::reduce(f, context.0.get(key).unwrap_or(&nowhere)))
    }

    /// Count stored pieces, including any that overlap or are empty.
    pub fn piece_count(&self) -> usize {
        self.0.values().map(|f| f.clauses().len()).sum()
    }
}

impl From<&Values> for Set {
    /// The parameters with these values.
    fn from(values: &Values) -> Self {
        let equal = |(&name, value): (&Name, &Int)| {
            Atom::eq(Affine::parameter(name) - Affine::constant(value.clone()))
        };
        let points = Formula::all(values.iter().map(equal));
        Self::derived(Pieces::from([(Space::PARAMETERS, points)]), &[])
    }
}

impl Set {
    /// Every value of the parameters, as `{ : }`.
    pub fn universe() -> Self {
        Self::from(&Values::new())
    }

    /// Declared tuple spaces, including spaces without pieces.
    pub fn spaces(&self) -> impl ExactSizeIterator<Item = &Space> {
        self.keys()
    }
}

impl Relation {
    pub(crate) fn include_parameters(&mut self, parameters: &[Name]) {
        include_params(&mut self.1, parameters);
    }
}
