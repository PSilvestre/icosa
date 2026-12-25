//! Symbolic live storage under an accepted clock.
//!
//! A value is live at cut `t` iff its acquire has time ⪯ t and some acquire
//! or hold of it has time ⪰ t. Both sides are existential, so a live set is
//! a composition with the clock, one lexicographic comparison with the cut
//! parameters and a projection. An allocation is live iff some value backed
//! by it was acquired by the cut and some value backed by it is kept from
//! the cut, so gaps between aliased values stay live.
mod profile;
pub(crate) use profile::Endpoints;
pub use profile::{StorageProfile, SymbolicPeak};

use crate::{invalid, traverse};
use icosa::runtime::charge;
use icosa::{
    Builder, Error, Expr, Int, Name, Point, Problem, Relation, Result, Set, Space, Values,
    algebra::{BasicPiece, Dim, LinearForm, PiecewisePolynomial, Test, tuple},
    runtime::Work,
    schedule::Times,
};
use std::collections::BTreeMap;
use std::sync::Arc;

/// A storage model for one program. Composition follows data left to right.
///
/// [`Storage::prepare`] returns [`Error::Invalid`]
/// unless `acquires` maps exactly one event to each value, `holds` targets
/// only values, `backing` gives each value exactly one allocation, `bytes`
/// gives each value and allocation exactly one nonnegative size in an
/// anonymous one-dimensional tuple and `pools` partition the allocations
/// with unique names. `bytes` may also size other tuples.
#[derive(Clone, Debug, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Storage {
    /// Logical values, for example `Activation[l,b]`.
    pub values: Set,
    /// Event to value: a reservation or definition. Several values per event
    /// model multiple outputs.
    pub acquires: Relation,
    /// Event to value: a completed read, a caller-supplied transfer
    /// completion or a release. Nothing is inferred from a wait.
    pub holds: Relation,
    /// Value to allocation. Several values on one allocation are views.
    pub backing: Relation,
    /// Value or allocation to its size `[n]` with `n >= 0`. Products of
    /// parameters are not affine, so bind them first.
    pub bytes: Relation,
    /// Disjoint pools covering every allocation, in report order.
    pub pools: Vec<Pool>,
}

/// Allocations sharing one capacity. `None` means unlimited.
#[derive(Clone, Debug, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Pool {
    pub name: Name,
    pub allocations: Set,
    #[serde(deserialize_with = "crate::text::capacity")]
    pub capacity: Option<u128>,
}

/// Live values and allocations at a symbolic cut. Each set has the original
/// parameters followed by [`Retention::cut_parameters`].
#[derive(Clone, Debug)]
pub struct Live {
    pub values: Set,
    pub allocations: Set,
    model: Arc<Model>,
}

impl Live {
    /// Exact live bytes of one pool as a function of the parameters and the
    /// cut. Maximize `physical` over a parameter context to bound the pool there.
    pub fn usage(&self, pool: impl Into<Name>) -> Result<Usage> {
        let Storage { backing, bytes, .. } = &self.model.storage;
        let allocations = self.model.allocations(pool.into())?;
        let values = self.values.intersection(&backing.preimage(allocations)?)?;
        let allocations = self.allocations.intersection(allocations)?;
        Ok(Usage { logical: values.weighted(bytes)?, physical: allocations.weighted(bytes)? })
    }
}

/// Live bytes of one pool as functions of the parameters and the cut.
/// `logical` sums the live values backed by the pool. `physical` sums its
/// live allocations once each, so views share bytes.
#[derive(Clone, Debug)]
pub struct Usage {
    pub logical: PiecewisePolynomial,
    pub physical: PiecewisePolynomial,
}

/// One step of an execution.
#[derive(serde::Serialize, Clone, Debug, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
pub enum Cut {
    /// A time tuple of the clock, or its prefix for a shorter depth.
    Time(Vec<Int>),
    /// The number of earlier instances in a serial order.
    Ordinal(usize),
    /// Elapsed ticks since the start.
    Tick(#[serde(serialize_with = "crate::text::decimal")] u128),
}

/// The largest physical usage of one pool at fixed parameters.
///
/// `logical` is measured at the same cut. Ties select the earliest cut. A pool
/// without allocations at these parameters reports zero and no cut. Live
/// zero-byte allocations still give a cut.
#[derive(serde::Serialize, Clone, Debug, PartialEq, Eq)]
pub struct Peak {
    pub pool: Name,
    pub parameters: Values,
    pub cut: Option<Cut>,
    #[serde(serialize_with = "crate::text::decimal")]
    pub logical: u128,
    #[serde(serialize_with = "crate::text::decimal")]
    pub physical: u128,
}

/// One allocation live at a peak, with the hold events at or after the cut.
#[derive(serde::Serialize, Clone, Debug, PartialEq, Eq)]
pub struct Retained {
    pub allocation: Point,
    #[serde(serialize_with = "crate::text::decimal")]
    pub bytes: u128,
    pub holders: Vec<Point>,
}

/// The first pool, in caller order, whose peak exceeds its capacity.
/// `excess` is the physical peak minus the capacity. `retained` lists the
/// live allocations at the peak, largest first.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Overrun {
    pub peak: Peak,
    pub capacity: u128,
    pub excess: u128,
    pub retained: Vec<Retained>,
}

/// Concrete evidence for one execution at fixed parameters.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RetentionCheck {
    /// Peaks per pool in caller order.
    Fits(Vec<Peak>),
    Exceeds(Box<Overrun>),
    /// An acquire or hold event at these parameters has no clock.
    MissingClock(Point),
}

/// A validated, owned storage model.
#[derive(Clone, Debug)]
pub(crate) struct Model {
    events: Set,
    storage: Storage,
}

impl std::ops::Deref for Model {
    type Target = Storage;
    fn deref(&self) -> &Storage {
        &self.storage
    }
}

/// Each acquire before the other events that hold its value.
pub(crate) fn storage_orders(problem: &Problem, model: &Model) -> Result<Relation> {
    if !model.events.is_subset(problem.domain())? {
        return Err(invalid("storage event outside the problem domain"));
    }
    let pairs = model.acquires.then(&model.holds.reverse())?;
    pairs.difference(&model.events.identity()?)
}

/// `orders` are the [`storage_orders`] of the layout.
pub(crate) fn check_lifetimes(times: &Times, orders: &Relation) -> Result<()> {
    if !times.guarantees(orders)? {
        return Err(invalid("each acquire must precede the holds of its value"));
    }
    Ok(())
}

impl Storage {
    pub fn prepare(self) -> Result<PreparedStorage> {
        check_values(&self)?;
        let allocations = self.backing.range()?;
        check_bytes(&self.bytes, &self.values, &allocations)?;
        check_pools(&self.pools, &allocations)?;
        let events = self.acquires.domain()?.union(&self.holds.domain()?);
        Ok(PreparedStorage(Arc::new(Model { storage: self, events })))
    }
}

impl Model {
    // Each value to the events that can keep it live: its holds, or its
    // acquire if it has no hold. Holds never precede their acquire, so
    // adding the acquire of a held value would only split live windows.
    fn keeps(&self) -> Result<Relation> {
        if self.holds.keys().next().is_none() {
            return Ok(self.acquires.clone());
        }
        let scratch = self.values.difference(&self.holds.range()?)?;
        Ok(self.holds.union(&self.acquires.restrict_range(&scratch)?))
    }

    fn allocations(&self, pool: Name) -> Result<&Set> {
        let pool = self.pools.iter().find(|p| p.name == pool).ok_or_else(|| unknown_pool(pool))?;
        Ok(&pool.allocations)
    }

    pub(crate) fn parameters(&self) -> impl Iterator<Item = &Name> {
        let sets =
            std::iter::once(&self.values).chain(self.pools.iter().map(|pool| &pool.allocations));
        let relations = [&self.acquires, &self.holds, &self.backing, &self.bytes];
        let relations = relations.into_iter().flat_map(Relation::parameters);
        sets.flat_map(Set::parameters).chain(relations)
    }
}

fn check_values(storage: &Storage) -> Result<()> {
    let Storage { values, acquires, holds, backing, .. } = storage;
    if !backing.is_single_valued()? || !backing.domain()?.is_equal(values)? {
        return Err(invalid("expected exactly one allocation for each value"));
    }
    if !acquires.is_injective()? || !acquires.range()?.is_equal(values)? {
        return Err(invalid("expected exactly one acquire for each value"));
    }
    if !holds.range()?.is_subset(values)? {
        return Err(invalid("hold of an unknown value"));
    }
    Ok(())
}

fn check_bytes(bytes: &Relation, values: &Set, allocations: &Set) -> Result<()> {
    let scalar = Space::tuple(Name::ANONYMOUS, 1)?;
    if bytes.keys().any(|(_, size)| *size != scalar) {
        return Err(invalid("expected bytes in an anonymous one-dimensional tuple"));
    }
    let size = Expr::var("n");
    let negative = Builder::default().set(tuple("", [&size]), [size.lt(0)])?;
    if !bytes.restrict_range(&negative)?.is_empty()? {
        return Err(invalid("negative byte count"));
    }
    let sized = bytes.domain()?;
    let covered = values.is_subset(&sized)? && allocations.is_subset(&sized)?;
    if !covered || !bytes.is_single_valued()? {
        return Err(invalid("expected one byte count for each value and allocation"));
    }
    Ok(())
}

fn check_pools(pools: &[Pool], allocations: &Set) -> Result<()> {
    traverse(pools.len().saturating_mul(pools.len()))?;
    for (i, pool) in pools.iter().enumerate() {
        let earlier = &pools[..i];
        if earlier.iter().any(|p| p.name == pool.name) {
            return Err(invalid(format!("duplicate pool '{}'", pool.name)));
        }
        if !pool.allocations.is_subset(allocations)? {
            return Err(invalid(format!("pool '{}' contains an unknown allocation", pool.name)));
        }
        for other in earlier {
            if !pool.allocations.intersection(&other.allocations)?.is_empty()? {
                let (a, b) = (other.name, pool.name);
                return Err(invalid(format!("pools '{a}' and '{b}' overlap")));
            }
        }
    }
    if !allocations.is_subset(&Set::union_all(pools.iter().map(|p| &p.allocations)))? {
        return Err(invalid("pools miss an allocation"));
    }
    Ok(())
}

pub(crate) fn unknown_pool(name: Name) -> Error {
    invalid(format!("unknown pool '{name}'"))
}

fn cut_names(depth: usize) -> Vec<Name> {
    (0..depth).map(|i| Name::text(&format!("cut{i}"))).collect()
}

/// The times of `clock` whose first `depth` coordinates are at the cut or after it, or at the
/// cut or before it.
fn side(clock: &Relation, depth: usize, after: bool) -> Result<Set> {
    // The lexicographic comparison has a quadratic number of tests.
    charge(Work::Expansion, depth.saturating_mul(depth) / 32)?;
    let Some((_, time)) = clock.keys().next() else { return Ok(Set::default()) };
    // `later - earlier - least >= 0` or `== 0` on one coordinate.
    let compare = |axis: usize, test: Test, least: i32| {
        let sign = if after { 1 } else { -1 };
        let terms = vec![(Dim::Param(axis), (-sign).into()), (Dim::Input(axis), sign.into())];
        (LinearForm { constant: (-least).into(), terms }, test)
    };
    let cases = (0..depth).map(|first| {
        let tied = (0..first).map(|axis| compare(axis, Test::Equal, 0));
        let decided = compare(first, Test::Nonnegative, i32::from(first + 1 < depth));
        BasicPiece { locals: Vec::new(), constraints: tied.chain([decided]).collect() }
    });
    // Without a coordinate every time is at the cut.
    let cases = cases.chain((depth == 0).then(BasicPiece::default));
    Set::from_basic_spaces(&cut_names(depth), [(time, cases)])
}

/// The inputs of `stamps` with a time in `times`.
fn select(stamps: &Relation, times: &Set) -> Result<Set> {
    stamps.restrict_range(times)?.domain()
}

/// The first and last events of each value or allocation. They depend on the
/// layout only, so a family of clocks shares them.
struct Lifetimes {
    starts: Relation,
    ends: Relation,
}

impl Lifetimes {
    fn of_values(model: &Model) -> Result<Self> {
        Ok(Self { starts: model.acquires.reverse(), ends: model.keeps()?.reverse() })
    }

    fn of_allocations(model: &Model) -> Result<Self> {
        let Self { starts, ends } = Self::of_values(model)?;
        let owners = model.backing.reverse();
        Ok(Self { starts: owners.then(&starts)?, ends: owners.then(&ends)? })
    }

    /// Acquired by the cut and kept from it, on the first `depth` time coordinates.
    fn live(&self, clock: &Relation, depth: usize) -> Result<Set> {
        let (acquired, kept) = (self.starts.then(clock)?, self.ends.then(clock)?);
        let born = select(&acquired, &side(clock, depth, false)?)?;
        born.intersection(&select(&kept, &side(clock, depth, true)?)?)
    }
}

/// Clock-independent validation shared by all orders of the same layout.
/// Changing a mapping or the set of uses requires a new preparation.
#[derive(Clone, Debug)]
pub struct PreparedStorage(Arc<Model>);

impl PreparedStorage {
    pub(crate) fn model(&self) -> &Model {
        &self.0
    }
    /// Split each value into the independently releasable units it covers.
    /// `regions` maps values to one or more physical units. `sizes` maps
    /// each unit to its byte count. Each access covers the entire view.
    /// For partial reads supply separate view values for the accessed slices.
    /// Shared units count once physically and once per view logically.
    pub fn regions(
        acquires: &Relation,
        holds: &Relation,
        regions: &Relation,
        sizes: &Relation,
        pools: Vec<Pool>,
    ) -> Result<Self> {
        let values = regions.domain()?;
        if !acquires.range()?.is_equal(&values)? || !holds.range()?.is_subset(&values)? {
            return Err(invalid("region coverage must match the acquired values"));
        }
        let units = regions.range()?;
        let parts = values.identity()?.range_product(regions)?;
        let backing = regions.domain_product(&units.identity()?)?;
        let sizes = sizes.restrict_domain(&units)?;
        Storage {
            values: parts.range()?,
            acquires: acquires.then(&parts)?,
            holds: holds.then(&parts)?,
            bytes: sizes.union(&backing.then(&sizes)?),
            backing,
            pools,
        }
        .prepare()
    }

    /// Attach a new event clock without validating the layout again.
    pub fn at(&self, clock: &Relation) -> Result<Retention> {
        let times = Times::from_maps([clock])?;
        let model = self.0.clone();
        let cuts = cut_names(clock_depth(clock));
        if model.parameters().chain(clock.parameters()).any(|p| cuts.contains(p)) {
            return Err(invalid("inputs use a reserved cut parameter"));
        }
        let missing = model.events.difference(&clock.domain()?)?.sample()?.map(|(point, _)| point);
        // Tied events are simultaneous, so only an earlier hold is wrong.
        let reversed = model.holds.then(&model.acquires.reverse())?;
        if !times.ordered(&reversed, None)?.is_empty()? {
            return Err(invalid("a hold precedes the acquire of its value"));
        }
        Ok(Retention { model, clock: clock.clone(), missing })
    }
}

/// Live storage under one clock. See [`Storage`] for the model.
#[derive(Clone, Debug)]
pub struct Retention {
    model: Arc<Model>,
    clock: Relation,
    missing: Option<Point>,
}

impl Retention {
    /// Length of the clock time tuple.
    pub fn depth(&self) -> usize {
        clock_depth(&self.clock)
    }

    /// One acquire or hold event without a clock. Symbolic live sets and
    /// usage are [`Error::Invalid`] while this is set.
    pub fn missing(&self) -> Option<&Point> {
        self.missing.as_ref()
    }

    /// Reserved parameter names `cut0` through `cut{depth-1}`.
    pub fn cut_parameters(depth: usize) -> Vec<Name> {
        cut_names(depth)
    }

    /// The model with the time of each event at `params`, for cuts of length `depth`.
    pub(crate) fn timed(
        &self,
        params: &Values,
        depth: usize,
        limit: usize,
    ) -> Result<(&Model, BTreeMap<Point, Point>)> {
        self.check_depth(depth)?;
        let times = self.clock.restrict_domain(&self.model.events)?.pairs(params, limit)?;
        Ok((&self.model, times.into_iter().collect()))
    }

    /// Live sets at a symbolic cut on the first `depth` time coordinates,
    /// inclusive on both sides. `depth` equal to [`Self::depth`] certifies
    /// this fixed order. A shorter prefix treats all events tied on it as
    /// simultaneous. Depth zero is valid only for a zero-dimensional clock.
    pub fn live(&self, depth: usize) -> Result<Live> {
        self.check_symbolic(depth)?;
        let values = Lifetimes::of_values(&self.model)?.live(&self.clock, depth)?;
        let allocations = Lifetimes::of_allocations(&self.model)?.live(&self.clock, depth)?;
        Ok(Live { values, allocations, model: Arc::clone(&self.model) })
    }

    /// Bytes of every allocation in the pool, independent of the clock.
    pub fn reserved(&self, pool: impl Into<Name>) -> Result<PiecewisePolynomial> {
        self.model.allocations(pool.into())?.weighted(&self.model.bytes)
    }

    fn check_symbolic(&self, depth: usize) -> Result<()> {
        if self.missing.is_some() {
            return Err(invalid("an acquire or hold event has no clock"));
        }
        self.check_depth(depth)
    }

    fn check_depth(&self, depth: usize) -> Result<()> {
        if depth > self.depth() || (depth == 0 && self.depth() > 0) {
            return Err(invalid("cut depth must be between one and the clock depth"));
        }
        Ok(())
    }
}

// The arity of the common time space. An empty clock has depth 0.
fn clock_depth(clock: &Relation) -> usize {
    clock.keys().next().map_or(0, |(_, time)| time.arity())
}
