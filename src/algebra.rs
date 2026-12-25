//! Integer sets and relations over named tuple spaces.
//!
//! Parse a [`Set`] of points and a [`Relation`] of pairs, or construct them
//! with [`Builder`]. Apply a relation with [`Relation::image`] and compose
//! relations in traversal order with [`Relation::then`].
//!
//! ```
//! use icosa::{Relation, Set, Values};
//! let reads: Relation = "[N] -> { C[i] -> A[i+1] : 0 <= i < N }".parse()?;
//! let active: Set = "{ C[0]; C[2] }".parse()?;
//! let inputs = reads.image(&active)?.bind(&Values::from([("N".into(), 2.into())]))?;
//! assert!(inputs.is_equal(&"{ A[1] }".parse()?)?);
//! # Ok::<(), icosa::Error>(())
//! ```
use crate::runtime;
mod builder;
mod cardinality;
mod closure;
mod comparison;
mod extrema;
mod flow;
mod image;
pub(crate) use image::EndpointPair;
mod interchange;
mod piece;
mod shape;
pub(crate) use shape::check_depth;
pub use shape::{Key, Space, SpaceError};
mod space;
use crate::name::{Assignment, Var};
use crate::runtime::Traversal;
use crate::solver::{Atom, Formula, Test};
pub use crate::solver::{Condition, Floor, Index, Piece};
use crate::{Affine, Error, Int, LimitReason, Name, Result, Values, invalid};
pub(crate) use builder::Definitions;
pub use builder::{Builder, Expr, Predicate, Tuple, set, tuple};
pub use cardinality::{PiecewisePolynomial, Polynomial, QuasiFold, QuasiPolynomial};
pub use closure::{Closure, Demand, DemandResult, DemandStatus, Scope};
pub(crate) use closure::{Walk, WalkSearch};
pub use comparison::PreparedComparison;
pub use extrema::{AxisBounds, FiberStride, ParametricVertex, Stride};
pub(crate) use flow::ConflictOrder;
pub use flow::{Flow, Wrapped};
pub use interchange::{
    BasicPiece, BasicView, ConstraintMatrices, Dim, LinearForm, MatrixLimits,
    SparseConstraintMatrices,
};
use num_traits::{Signed, ToPrimitive, Zero};
pub(crate) use space::view::{
    Identity, PairView, PieceMap, Sign, lex_not_after, same_coordinates, where_signs,
};
pub use space::{Hull, Piecewise, Relation, Set, Union};
use std::borrow::Cow;
use std::collections::{BTreeMap, HashMap};
use std::fmt::{self, Display};

/// One integer point of a tuple space.
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct Point {
    pub space: Space,
    pub coordinates: Vec<Int>,
}

impl Point {
    /// A point of the flat tuple `name`. Panics past `u16::MAX` coordinates.
    pub fn new(
        name: impl Into<Name>,
        coordinates: impl IntoIterator<Item = impl Into<Int>>,
    ) -> Self {
        let coordinates: Vec<Int> = coordinates.into_iter().map(Into::into).collect();
        let space = Space::tuple(name, coordinates.len()).expect("too many point coordinates");
        Self { space, coordinates }
    }

    fn from_values(space: &Space, side: Side, values: &Assignment) -> Self {
        let coordinates =
            side.vars(space.arity()).map(|x| values.get(&x).cloned().unwrap_or_default());
        Self { space: space.clone(), coordinates: coordinates.collect() }
    }
}

impl Display for Point {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.space.write(f, &mut |f, i| match self.coordinates.get(i) {
            Some(x) => write!(f, "{x}"),
            None => Ok(()),
        })
    }
}

pub(crate) fn coordinates(p: &Point, side: Side) -> impl Iterator<Item = Atom> {
    side.vars(p.coordinates.len())
        .zip(&p.coordinates)
        .map(|(x, value)| Atom::eq(Affine::variable(x) - Affine::constant(value.clone())))
}

pub(crate) type Pair = (Space, Space);
type Pieces<K> = BTreeMap<K, Formula>;

// Exact probes need no key order. Borrow the pieces so traversal and the
// result still follow the ordered map. Avoid a full scan for sparse queries.
fn lookup<'a, K: Ord + std::hash::Hash>(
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
fn outputs_from<'a>(
    pieces: &'a Pieces<Pair>,
    input: &Space,
) -> impl Iterator<Item = (&'a Space, &'a Formula)> {
    pieces
        .range((input.clone(), Space::PARAMETERS)..)
        .take_while(move |((a, _), _)| a == input)
        .map(|((_, b), f)| (b, f))
}

/// The piece pairs that one `coalesce` compares at most.
pub(crate) const COALESCE_PAIRS: usize = 50_000_000;

/// The coordinates of one endpoint, or the temporary copies that an operation adds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Side {
    Input,
    Output,
    Temporary,
}

impl Side {
    /// Coordinate `i`. A tuple has at most `u16::MAX` coordinates.
    pub(crate) fn var(self, i: usize) -> Var {
        match self {
            Self::Input => Var::Input(narrow(i)),
            Self::Output => Var::Output(narrow(i)),
            Self::Temporary => Var::Temporary(u32::from(narrow(i))),
        }
    }

    pub(crate) fn vars(self, n: usize) -> impl Iterator<Item = Var> + Clone {
        (0..n).map(move |i| self.var(i))
    }

    pub(crate) fn index(self, x: Var) -> Option<usize> {
        match (self, x) {
            (Self::Input, Var::Input(i)) | (Self::Output, Var::Output(i)) => Some(usize::from(i)),
            (Self::Temporary, Var::Temporary(i)) => usize::try_from(i).ok(),
            _ => None,
        }
    }

    /// The other endpoint. A temporary stays a temporary.
    fn opposite(self) -> Self {
        match self {
            Self::Input => Self::Output,
            Self::Output => Self::Input,
            Self::Temporary => Self::Temporary,
        }
    }
}

fn narrow(i: usize) -> u16 {
    u16::try_from(i).expect("a coordinate index fits a tuple arity")
}

/// Move the coordinates of side `from` to side `to`.
pub(crate) fn rename(f: &Formula, from: Side, to: Side) -> Formula {
    f.rename(|x| from.index(x).map_or(x, |i| to.var(i)))
}

/// Move the output coordinates after the first `n` coordinates of `side`.
fn append_outputs(f: &Formula, side: Side, n: usize) -> Formula {
    f.rename(|x| Side::Output.index(x).map_or(x, |i| side.var(n + i)))
}

/// Swap the input and output coordinates.
pub(crate) fn swap(x: Var) -> Var {
    match x {
        Var::Input(i) => Var::Output(i),
        Var::Output(i) => Var::Input(i),
        _ => x,
    }
}

// An equality with just one unknown fixes that coordinate whenever the
// guard holds, even if the coefficient is not a unit.
fn pivot(atom: &Atom, side: Side) -> Option<(usize, Var)> {
    if atom.1 != Test::Equal {
        return None;
    }
    let mut unknown = atom.0.variables().filter(|&x| side.index(x).is_some() || x.is_local());
    let x = unknown.next()?;
    if unknown.next().is_some() {
        return None;
    }
    Some((side.index(x)?, x))
}

fn include_free_parameters(names: &mut Vec<Name>, formula: &Formula) {
    for name in formula.variables().filter_map(parameter) {
        if let Err(index) = names.binary_search(&name) {
            names.insert(index, name);
        }
    }
}

fn parameter(x: Var) -> Option<Name> {
    if let Var::Parameter(name) = x { Some(name) } else { None }
}

pub(crate) fn bind<'a>(f: &'a Formula, params: &Values) -> Result<Cow<'a, Formula>> {
    let mut required = f.variables().filter_map(parameter).peekable();
    if required.peek().is_none() {
        return Ok(Cow::Borrowed(f));
    }
    if let Some(name) = required.filter(|x| !params.contains_key(x)).min() {
        return Err(Error::Missing(name.to_string()));
    }
    Ok(Cow::Owned(bind_known(f, params)))
}

pub(crate) fn bind_known(f: &Formula, params: &Values) -> Formula {
    if params.is_empty() {
        return f.clone();
    }
    f.replace(|x| match parameter(x).and_then(|name| params.get(&name)) {
        Some(value) => Affine::constant(value.clone()),
        None => Affine::variable(x),
    })
}

fn parameter_values(values: &Assignment) -> Values {
    values.iter().filter_map(|(&x, v)| Some((parameter(x)?, v.clone()))).collect()
}

pub(crate) fn witness(left: &Space, right: &Space, values: &Assignment) -> (Point, Point, Values) {
    (
        Point::from_values(left, Side::Input, values),
        Point::from_values(right, Side::Output, values),
        parameter_values(values),
    )
}

/// The sorted union of two sorted parameter lists.
pub(crate) fn aligned(left: &[Name], right: &[Name]) -> Vec<Name> {
    let mut names = left.to_vec();
    include_params(&mut names, right);
    names
}

fn include_params(names: &mut Vec<Name>, extra: &[Name]) {
    if extra.is_empty() || names == extra {
        return;
    }
    names.extend_from_slice(extra);
    names.sort_unstable();
    names.dedup();
}

/// The sorted parameter list `names`, which must cover `current`.
fn ordered_params(current: &[Name], names: &[Name]) -> Result<Vec<Name>> {
    let mut sorted = names.to_vec();
    sorted.sort_unstable();
    sorted.dedup();
    if sorted.len() != names.len() || current.iter().any(|n| sorted.binary_search(n).is_err()) {
        return Err(invalid("expected unique names covering all parameters"));
    }
    Ok(sorted)
}

/// Collect an owned union, moving clauses.
impl<K: Key> FromIterator<Self> for Union<K> {
    fn from_iter<T: IntoIterator<Item = Self>>(iter: T) -> Self {
        let mut pieces = iter.into_iter();
        let mut out = pieces.next().unwrap_or_default();
        for piece in pieces {
            include_params(&mut out.1, &piece.1);
            for (key, f) in piece.0 {
                out.0.entry(key).or_default().append(f);
            }
        }
        out.canonical()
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

    fn with_pieces(&self, pieces: Pieces<K>) -> Self {
        Self(pieces, self.1.clone())
    }

    /// Give each piece the key and the formula of `change`. Pieces with equal keys merge.
    fn map_pieces<L: Key>(
        &self,
        mut change: impl FnMut(&K, &Formula) -> Result<(L, Formula)>,
    ) -> Result<Union<L>> {
        let mut out = Union(Pieces::new(), self.1.clone());
        let mut visits = Traversal::default();
        for (key, f) in &self.0 {
            visits.step()?;
            let (key, piece) = change(key, f)?;
            out.0.entry(key).or_default().append(piece);
        }
        Ok(out)
    }

    /// Change each formula under its key, in parallel for many keys. A key without a result
    /// goes. The result also declares the sorted parameters `names`.
    fn transform(
        &self,
        names: &[Name],
        change: impl Fn(&K, &Formula) -> Option<Result<Formula>> + Sync,
    ) -> Result<Self> {
        Traversal::default().add(self.0.len())?;
        let pieces =
            runtime::map(self.0.iter(), |(k, f)| change(k, f).map(|r| r.map(|g| (k.clone(), g))))
                .flatten()
                .collect::<Result<_>>()?;
        Ok(Self(pieces, aligned(&self.1, names)))
    }

    /// Like [`Self::transform`], keeping every key and the declared parameters.
    fn refine(&self, change: impl Fn(&K, &Formula) -> Result<Formula> + Sync) -> Result<Self> {
        self.transform(&[], |key, f| Some(change(key, f)))
    }

    /// Rewrite each formula in place.
    fn each(mut self, change: impl FnMut(&mut Formula)) -> Self {
        self.0.values_mut().for_each(change);
        self
    }

    /// The same pieces without copies, where copies can differ in the names of their
    /// locals and in locals that repeat another one.
    fn canonical(self) -> Self {
        self.each(|f| *f = std::mem::take(f).canonical())
    }

    /// Require a value for every free parameter and return a parameter-free union.
    pub(crate) fn specialize(mut self, values: &Values) -> Result<Self> {
        for points in self.0.values_mut() {
            if let Cow::Owned(bound) = bind(points, values)? {
                *points = bound;
            }
        }
        self.1.clear();
        Ok(self)
    }

    /// The declared parameters in name order, including parameters that no
    /// constraint uses.
    pub fn parameters(&self) -> &[Name] {
        &self.1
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
            let Some(fresh) = incoming.fresh_points(known, &mut left)? else { return Ok(None) };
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

    /// The same members with each local as the floor of an affine form of the coordinates, the
    /// parameters and earlier locals. One piece can become several.
    pub fn define_locals(&self) -> Result<Self> {
        self.refine(|_, f| f.defined())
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

    /// The first key with a member, and the values of that member.
    fn first_member(&self) -> Result<Option<(&K, Assignment)>> {
        for (key, f) in &self.0 {
            if let Some(values) = f.sample()? {
                return Ok(Some((key, values)));
            }
        }
        Ok(None)
    }
}

impl Set {
    /// Declared tuple spaces, including spaces without pieces.
    pub fn spaces(&self) -> impl ExactSizeIterator<Item = &Space> {
        self.0.keys()
    }

    pub fn sample(&self) -> Result<Option<(Point, Values)>> {
        Ok(self.first_member()?.map(|(space, values)| {
            (Point::from_values(space, Side::Input, &values), parameter_values(&values))
        }))
    }

    /// Substitute an affine expression of parameters for a parameter, once, in every piece.
    /// Parameters in the replacement remain free.
    pub fn substitute(&self, name: Name, replacement: &Affine) -> Result<Self> {
        if replacement.variables().any(|x| parameter(x).is_none()) {
            return Err(invalid("expected an expression of parameters"));
        }
        let x = Var::Parameter(name);
        let mut out =
            self.map_pieces(|space, f| Ok((space.clone(), f.substitute(x, replacement))))?;
        if out.1.binary_search(&name).is_ok() {
            out.1.retain(|&p| p != name || replacement.contains(x));
            let added: Vec<_> = replacement.parameters().map(|(p, _)| p).collect();
            include_params(&mut out.1, &added);
        }
        Ok(out)
    }

    /// Restrict parameter valuations to the anonymous zero-dimensional set
    /// `context`. Parameters stay symbolic. Use [`Self::bind`] to substitute values.
    pub fn assuming(&self, context: &Self) -> Result<Self> {
        let guard = context.parameter_guard()?;
        self.transform(&context.1, |_, f| Some(f.and(&guard)))
    }

    pub(crate) fn parameter_guard(&self) -> Result<Formula> {
        if self.0.keys().any(|space| space != &Space::SCALAR && space != &Space::PARAMETERS) {
            return Err(invalid("expected [] as parameter context"));
        }
        let mut guard = Formula::default();
        for f in self.0.values() {
            guard.union(f);
        }
        Ok(guard)
    }

    // Enumerate a bounded parameter context with the ordinary integer scan.
    pub(crate) fn bindings(&self, limit: usize) -> Result<Vec<Values>> {
        let flat = self.parameter_guard()?.rename(|x| match x {
            Var::Parameter(name) => self.1.binary_search(&name).map_or(x, |i| Side::Input.var(i)),
            _ => x,
        });
        Space::tuple(Name::ANONYMOUS, self.1.len())?;
        let points = scan(&flat, self.1.len(), &mut scan_allowance(limit), limit)?;
        Ok(points.into_iter().map(|point| self.1.iter().copied().zip(point).collect()).collect())
    }

    /// Count distinct points at one parameter binding. A missing free
    /// parameter returns [`Error::Missing`]. For a symbolic count use [`Self::cardinality`].
    pub fn count(&self, params: &Values) -> Result<Int> {
        self.total(params, None)
    }

    /// Sum a coordinate over a fixed fiber, counting overlapping pieces once.
    /// Use [moment](Self::moment) to leave parameters symbolic.
    pub fn sum(&self, axis: usize, params: &Values) -> Result<Int> {
        self.total(params, Some(axis))
    }

    fn total(&self, params: &Values, axis: Option<usize>) -> Result<Int> {
        let mut result = Int::default();
        for (space, f) in &self.0 {
            let n = space.arity();
            if axis.is_some_and(|i| i >= n) {
                return Err(invalid("sum axis outside tuple"));
            }
            let names: Vec<_> = Side::Input.vars(n).collect();
            let sum = axis.map(|i| names[i]);
            result += crate::solver::count::total(bind(f, params)?.as_ref(), &names, sum)?;
        }
        Ok(result)
    }

    /// Enumerate only after fixing parameters. Limit both output and scanned coordinates.
    pub fn points(&self, params: &Values, limit: usize) -> Result<Vec<Point>> {
        let mut out = Vec::new();
        let mut work = scan_allowance(limit);
        for (space, f) in &self.0 {
            let left = limit - out.len();
            let fixed = bind(f, params)?;
            for coordinates in scan(&fixed, space.arity(), &mut work, left)? {
                out.push(Point { space: space.clone(), coordinates });
            }
        }
        Ok(out)
    }

    /// One lexicographic minimum per nonempty tuple space at fixed parameters.
    pub fn lex_min(&self, params: &Values) -> Result<Vec<Point>> {
        runtime::map(self.0.iter(), |(space, f)| {
            let axes: Vec<_> = Side::Input.vars(space.arity()).collect();
            let coordinates = bind(f, params)?.lex_min(&axes)?;
            Ok(coordinates.map(|coordinates| Point { space: space.clone(), coordinates }))
        })
        .filter_map(Result::transpose)
        .collect()
    }
}

/// The candidate coordinates that a scan for `limit` points inspects at most.
fn scan_allowance(limit: usize) -> usize {
    limit.saturating_mul(64).max(1024)
}

/// The points of `f` over the first `arity` inputs, at most `limit` of them.
fn scan(f: &Formula, arity: usize, work: &mut usize, limit: usize) -> Result<Vec<Vec<Int>>> {
    let mut points = Vec::new();
    enumerate(f, arity, &mut Vec::new(), work, &mut points, limit)?;
    Ok(points)
}

/// Append the points of `f` over the first `arity` inputs, at most `limit` of them.
fn enumerate(
    f: &Formula,
    arity: usize,
    prefix: &mut Vec<Int>,
    work: &mut usize,
    out: &mut Vec<Vec<Int>>,
    limit: usize,
) -> Result<()> {
    fn emit(out: &mut Vec<Vec<Int>>, point: &[Int], limit: usize) -> Result<()> {
        if out.len() == limit {
            return Err(Error::Limit(LimitReason::Points));
        }
        out.push(point.to_vec());
        Ok(())
    }

    let i = prefix.len();
    if i == arity {
        if f.sample()?.is_some() {
            emit(out, prefix, limit)?;
        }
        return Ok(());
    }
    let x = Side::Input.var(i);
    let test = if i + 1 == arity { f.univariate_test(x) } else { None };
    let projected = if test.is_some() {
        Cow::Borrowed(f)
    } else {
        Cow::Owned(f.clone().project(Side::Input.vars(arity).skip(i + 1))?)
    };
    let Some(range) = projected.image_bounds(&Affine::variable(x))? else { return Ok(()) };
    let (lo, hi) = range.min.zip(range.max).ok_or(Error::Unbounded)?;
    let step = projected.stride(x);
    let size = ((&hi - &lo) / &step + Int::from(1))
        .to_usize()
        .ok_or(Error::Limit(LimitReason::ScanRange))?;
    *work = work.checked_sub(size).ok_or(Error::Limit(LimitReason::ScanRange))?;
    for delta in 0..size {
        crate::runtime::charge(crate::Work::Scan)?;
        let value = &lo + &step * Int::from(delta);
        if let Some(test) = &test {
            if !test(&value) {
                continue;
            }
            crate::runtime::charge(crate::Work::Sample)?;
            prefix.push(value);
            emit(out, prefix, limit)?;
        } else {
            let fixed = f.substitute(x, &Affine::constant(value.clone()));
            prefix.push(value);
            enumerate(&fixed, arity, prefix, work, out, limit)?;
        }
        prefix.pop();
    }
    Ok(())
}

impl Relation {
    /// Does some parameter valuation admit a pair (x, x)? Both endpoints
    /// must have the same tuple space, including names and wrapping.
    pub fn has_fixed_point(&self) -> Result<bool> {
        for ((source, target), pairs) in &self.0 {
            // Identify the output coordinates with the inputs directly.
            if source == target && rename(pairs, Side::Output, Side::Input).sample()?.is_some() {
                return Ok(true);
            }
        }
        Ok(false)
    }

    pub fn sample(&self) -> Result<Option<(Point, Point, Values)>> {
        Ok(self.first_member()?.map(|((a, b), values)| witness(a, b, &values)))
    }

    pub(crate) fn include_parameters(&mut self, parameters: &[Name]) {
        include_params(&mut self.1, parameters);
    }

    /// Select within existing endpoint pairs. A missing result omits the
    /// space. An empty formula retains its declaration.
    pub(crate) fn select_pairs(
        &self,
        parameters: &[Name],
        mut select: impl FnMut(&Space, &Space, &Formula) -> Result<Option<Formula>>,
    ) -> Result<Self> {
        let mut visits = Traversal::default();
        let mut pieces = Pieces::new();
        for (key @ (a, b), pairs) in &self.0 {
            visits.step()?;
            if let Some(selected) = select(a, b, pairs)? {
                pieces.insert(key.clone(), selected);
            }
        }
        Ok(Self::derived(pieces, &aligned(&self.1, parameters)))
    }

    /// Group all endpoint pairs with the same input space, preserving declarations.
    pub fn by_source(&self) -> Result<BTreeMap<Space, Self>> {
        let mut rows = BTreeMap::new();
        let mut visits = Traversal::default();
        for (pair @ (source, _), f) in &self.0 {
            visits.step()?;
            let row = rows.entry(source.clone()).or_insert_with(|| self.with_pieces(Pieces::new()));
            row.0.insert(pair.clone(), f.clone());
        }
        Ok(rows)
    }

    #[must_use]
    pub fn reverse(&self) -> Self {
        self.with_pieces(
            self.0.iter().map(|((a, b), f)| ((b.clone(), a.clone()), f.rename(swap))).collect(),
        )
    }

    /// Relational composition in traversal order, matching tuple spaces.
    pub fn then(&self, other: &Self) -> Result<Self> {
        let mut out = Self(Pieces::new(), aligned(&self.1, &other.1));
        self.first_composed(other, |a, c, pairs| {
            out.0.entry((a.clone(), c.clone())).or_default().append(pairs);
            Ok(None::<()>)
        })?;
        Ok(out.each(Formula::absorb))
    }

    // A universal predicate over a composition can inspect the contribution
    // of each middle space separately and stop at the first counterexample.
    pub(crate) fn first_composed<T>(
        &self,
        other: &Self,
        mut visit: impl FnMut(&Space, &Space, Formula) -> Result<Option<T>>,
    ) -> Result<Option<T>> {
        if self.0.is_empty() || other.0.is_empty() {
            return Ok(None);
        }
        let mut visits = Traversal::default();
        let mut index = HashMap::<_, Vec<_>>::new();
        for ((mid, c), g) in &other.0 {
            visits.step()?;
            index.entry(mid).or_default().push((c, g));
        }
        for ((a, b), f) in &self.0 {
            visits.step()?;
            let Some(next) = index.get(b) else { continue };
            // Substitute the outputs of a function. Otherwise eliminate the middle tuple.
            let left = image::Endpoint::function(f, b.arity())
                .ok_or_else(|| rename(f, Side::Output, Side::Temporary));
            for &(c, g) in next {
                visits.step()?;
                let pairs = match &left {
                    Ok(function) => function.then(g)?,
                    Err(pairs) => pairs
                        .and(&rename(g, Side::Input, Side::Temporary))?
                        .project(Side::Temporary.vars(b.arity()))?,
                };
                if let Some(found) = visit(a, c, pairs)? {
                    return Ok(Some(found));
                }
            }
        }
        Ok(None)
    }

    /// Enumerate pairs with parameter values fixed, up to a hard output limit.
    pub fn pairs(&self, params: &Values, limit: usize) -> Result<Vec<(Point, Point)>> {
        let mut result = Vec::new();
        for ((left, right), formula) in &self.0 {
            let (n, m) = (left.arity(), right.arity());
            Space::tuple(Name::ANONYMOUS, n + m)?;
            let flat = append_outputs(&*bind(formula, params)?, Side::Input, n);
            let left_over = limit - result.len();
            let points = scan(&flat, n + m, &mut scan_allowance(left_over), left_over)?;
            for mut coordinates in points {
                let target = coordinates.split_off(n);
                result.push((
                    Point { space: left.clone(), coordinates },
                    Point { space: right.clone(), coordinates: target },
                ));
            }
        }
        Ok(result)
    }
}

/// Strict lexicographic order from the coordinates of `left` to those of `right`.
pub(crate) fn lex_less(left: Side, right: Side, n: usize) -> Formula {
    let gaps =
        left.vars(n).zip(right.vars(n)).map(|(a, b)| Affine::variable(b) - Affine::variable(a));
    lex_positive(gaps, false)
}

/// Test lexicographic positivity, allowing the zero vector when `ties` is true.
pub(crate) fn lex_positive(gaps: impl Iterator<Item = Affine>, ties: bool) -> Formula {
    let mut result = Formula::default();
    let mut prefix = Vec::new();
    let mut gaps = gaps.peekable();
    while let Some(diff) = gaps.next() {
        if let Some(value) = diff.value() {
            if value.is_zero() {
                continue;
            }
            if value.is_positive() {
                result.push_clause(prefix);
            }
            return result;
        }
        // Fold a final tie into the last inequality, keeping scalar cuts in one piece.
        if ties && gaps.peek().is_none() {
            prefix.push(Atom::ge(diff));
            result.push_clause(prefix);
            return result;
        }
        let strict = Sign::Positive.test(diff.clone());
        result.push_clause(prefix.iter().cloned().chain([strict]).collect());
        prefix.push(Sign::Zero.test(diff));
    }
    if ties {
        result.push_clause(prefix);
    }
    result
}
