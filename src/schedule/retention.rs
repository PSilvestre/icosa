//! Symbolic live storage under an accepted clock.
//!
//! A value is live at cut `t` iff its acquire has time ⪯ t and some acquire
//! or hold of it has time ⪰ t. Both sides are existential, so a live set is
//! a composition with the clock, one lexicographic comparison with the cut
//! parameters and a projection. An allocation is live iff some value backed
//! by it was acquired by the cut and some value backed by it is kept from
//! the cut, so gaps between aliased values stay live.
mod optimize;
mod profile;
pub(super) mod replay;
pub(super) mod score;
pub use optimize::{Choice, Frontier};
pub(super) use profile::Endpoints;
pub use profile::{StorageProfile, SymbolicPeak};

use crate::algebra::{Side, Sign, Space, aligned, lex_less, lex_positive};
use crate::runtime::Traversal;
use crate::schedule::Times;
use crate::solver::Formula;
use crate::{
    Affine, Error, Int, Name, PiecewisePolynomial, Point, Relation, Result, Set, Values, invalid,
};
use std::collections::BTreeMap;
use std::sync::Arc;

/// A storage model for one program. Composition follows data left to right.
///
/// [`Storage::prepare`] returns [`Error::Invalid`](crate::Error::Invalid)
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
    #[serde(deserialize_with = "crate::schedule::solve::capacity")]
    pub capacity: Option<u128>,
}

/// Live values and allocations at a symbolic cut. Each set has the original
/// parameters followed by [`Retention::cut_parameters`].
#[derive(Clone, Debug)]
pub struct Live {
    pub values: Set,
    pub allocations: Set,
}

/// Live bytes of one pool as functions of the parameters and the cut.
/// `logical` sums the live values backed by the pool. `physical` sums its
/// live allocations once each, so views share bytes.
#[derive(Clone, Debug)]
pub struct Usage {
    pub logical: PiecewisePolynomial,
    pub physical: PiecewisePolynomial,
}

/// The largest physical usage of one pool at fixed parameters.
///
/// `logical` is measured at the same cut. Ties select the earliest cut. From
/// [`Retention::check`], `cut` is the clock time tuple, or its prefix for a
/// shorter depth. From a storage search it holds one serial step ordinal.
/// A pool without allocations at these parameters reports zero with an
/// empty `cut`. Live zero-byte allocations still give a cut.
#[derive(serde::Serialize, Clone, Debug, PartialEq, Eq)]
pub struct Peak {
    pub pool: Name,
    pub parameters: Values,
    pub cut: Vec<Int>,
    #[serde(serialize_with = "crate::schedule::solve::decimal")]
    pub logical: u128,
    #[serde(serialize_with = "crate::schedule::solve::decimal")]
    pub physical: u128,
}

/// One allocation live at a peak, with the hold events at or after the cut.
#[derive(serde::Serialize, Clone, Debug, PartialEq, Eq)]
pub struct Retained {
    pub allocation: Point,
    #[serde(serialize_with = "crate::schedule::solve::decimal")]
    pub bytes: u128,
    pub holders: Vec<Point>,
}

/// The first pool, in caller order, whose peak exceeds its capacity.
/// `excess` is the physical peak minus the capacity. `retained` lists the
/// live allocations at the peak, largest first.
#[derive(serde::Serialize, Clone, Debug, PartialEq, Eq)]
pub struct Violation {
    pub peak: Peak,
    #[serde(serialize_with = "crate::schedule::solve::decimal")]
    pub capacity: u128,
    #[serde(serialize_with = "crate::schedule::solve::decimal")]
    pub excess: u128,
    pub retained: Vec<Retained>,
}

/// Concrete evidence for one execution at fixed parameters.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RetentionCheck {
    /// Peaks per pool in caller order.
    Fits(Vec<Peak>),
    Exceeds(Box<Violation>),
    /// An acquire or hold event at these parameters has no clock.
    MissingClock(Point),
}

/// A validated, owned storage model.
#[derive(Clone, Debug)]
pub(super) struct Model {
    events: Set,
    storage: Storage,
}

impl std::ops::Deref for Model {
    type Target = Storage;
    fn deref(&self) -> &Storage {
        &self.storage
    }
}

impl crate::Problem {
    pub(super) fn storage_orders(&self, model: &Model) -> Result<Relation> {
        if !model.events.is_subset(self.domain())? {
            return Err(invalid("storage event outside the problem domain"));
        }
        let pairs = model.acquires.then(&model.holds.reverse())?;
        pairs.difference(&model.events.identity()?)
    }
}

/// `lifetimes` are the [`crate::Problem::storage_orders`] of the layout.
pub(super) fn check_lifetimes(times: &Times, lifetimes: &Relation) -> Result<()> {
    if !times.guarantees(lifetimes)? {
        return Err(invalid("rules must order each acquire before the holds of its value"));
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
        if self.holds.pair_views().next().is_none() {
            return Ok(self.acquires.clone());
        }
        let scratch = self.values.difference(&self.holds.range()?)?;
        Ok(self.holds.union(&self.acquires.restrict_range(&scratch)?))
    }

    pub(super) fn parameters(&self) -> impl Iterator<Item = &Name> {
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
    let count = Affine::variable(Side::Output.var(0));
    let negative = Sign::Negative.predicate(count);
    let scalar = Space::tuple(Name::ANONYMOUS, 1)?;
    let mut visits = Traversal::default();
    for pair in bytes.pair_views() {
        visits.step()?;
        if *pair.target != scalar {
            return Err(invalid("expected bytes in an anonymous one-dimensional tuple"));
        }
        if pair.points.intersects(&negative)? {
            return Err(invalid("negative byte count"));
        }
    }
    let sized = bytes.domain()?;
    let covered = values.is_subset(&sized)? && allocations.is_subset(&sized)?;
    if !covered || !bytes.is_single_valued()? {
        return Err(invalid("expected one byte count for each value and allocation"));
    }
    Ok(())
}

fn check_pools(pools: &[Pool], allocations: &Set) -> Result<()> {
    let mut visits = Traversal::default();
    for (i, pool) in pools.iter().enumerate() {
        visits.add(i.saturating_add(1))?;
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

fn unknown_pool(name: Name) -> Error {
    invalid(format!("unknown pool '{name}'"))
}

fn cut_names(depth: usize) -> Vec<Name> {
    (0..depth).map(|i| Name::text(&format!("cut{i}"))).collect()
}

// The lexicographic comparisons have a quadratic number of tests.
fn charge_order(depth: usize) -> Result<()> {
    crate::solver::check_size(depth, depth)?;
    crate::runtime::expansion(depth.saturating_mul(depth))
}

// Compare the time prefix to the cut, including events on the cut.
fn side(k: usize, after: bool) -> Formula {
    let cuts = cut_names(k);
    let gaps = Side::Output.vars(k).zip(cuts).map(|(time, cut)| {
        let (time, cut) = (Affine::variable(time), Affine::parameter(cut));
        if after { time - cut } else { cut - time }
    });
    lex_positive(gaps, true)
}

// Inputs of `stamps` with some time satisfying `condition`. Each piece
// projects only its time coordinates, so affine times substitute directly.
fn select(stamps: &Relation, condition: &Formula, cuts: &[Name]) -> Result<Set> {
    let mut out = BTreeMap::<_, Formula>::new();
    let mut visits = Traversal::default();
    for pair in stamps.pair_views() {
        visits.step()?;
        let selected =
            pair.points.and(condition)?.project(Side::Output.vars(pair.target.arity()))?;
        out.entry(pair.source.clone()).or_default().append(selected);
    }
    Ok(Set::derived(out, &aligned(stamps.parameters(), cuts)))
}

// Inputs acquired by the cut and kept from it, on a prefix of `depth`.
fn between(acquired: &Relation, kept: &Relation, depth: usize) -> Result<Set> {
    charge_order(depth)?;
    let cuts = cut_names(depth);
    let born = select(acquired, &side(depth, false), &cuts)?;
    born.intersection(&select(kept, &side(depth, true), &cuts)?)
}

/// Clock-independent validation shared by all orders of the same layout.
/// Changing a mapping or the set of uses requires a new preparation.
#[derive(Clone, Debug)]
pub struct PreparedStorage(Arc<Model>);

impl PreparedStorage {
    pub(super) fn model(&self) -> &Model {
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
        // One common time space and a single time per instance.
        Times::from_maps([clock])?;
        let model = self.0.clone();
        let cuts = cut_names(clock_depth(clock));
        if model.parameters().chain(clock.parameters()).any(|p| cuts.contains(p)) {
            return Err(invalid("inputs use a reserved cut parameter"));
        }
        let missing = model.events.difference(&clock.domain()?)?.sample()?.map(|(point, _)| point);
        let retention = Retention { model, clock: clock.clone(), missing };
        retention.check_lifetimes()?;
        Ok(retention)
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
    /// usage are [`Error::Invalid`](crate::Error::Invalid) while this is set.
    pub fn missing(&self) -> Option<&Point> {
        self.missing.as_ref()
    }

    /// Reserved parameter names `cut0` through `cut{depth-1}`.
    pub fn cut_parameters(depth: usize) -> Vec<Name> {
        cut_names(depth)
    }

    /// Live sets at a symbolic cut on the first `depth` time coordinates,
    /// inclusive on both sides. `depth` equal to [`Self::depth`] certifies
    /// this fixed order. A shorter prefix treats all events tied on it as
    /// simultaneous. Depth zero is valid only for a zero-dimensional clock.
    pub fn live(&self, depth: usize) -> Result<Live> {
        self.check_symbolic(depth)?;
        let acquired = self.stamps(&self.model.acquires)?;
        let kept = self.stamps(&self.model.keeps()?)?;
        let values = between(&acquired, &kept, depth)?;
        // Reuse the value times instead of composing the clock again.
        let owners = self.model.backing.reverse();
        let allocations = between(&owners.then(&acquired)?, &owners.then(&kept)?, depth)?;
        Ok(Live { values, allocations })
    }

    /// Exact live bytes of one pool as a function of the parameters and the
    /// cut. Maximize `physical` over a parameter context to bound the pool there.
    pub fn usage(&self, pool: impl Into<Name>, depth: usize) -> Result<Usage> {
        let pool = pool.into();
        let allocations = self.pool(pool)?;
        let live = self.live(depth)?;
        let backed = self.model.backing.preimage(allocations)?;
        let values = live.values.intersection(&backed)?;
        let allocations = live.allocations.intersection(allocations)?;
        let bytes = &self.model.bytes;
        Ok(Usage { logical: values.weighted(bytes)?, physical: allocations.weighted(bytes)? })
    }

    /// Bytes of every allocation in the pool, independent of the clock.
    pub fn reserved(&self, pool: impl Into<Name>) -> Result<PiecewisePolynomial> {
        let pool = pool.into();
        self.pool(pool)?.weighted(&self.model.bytes)
    }

    fn pool(&self, name: Name) -> Result<&Set> {
        let pool = self.model.pools.iter().find(|pool| pool.name == name);
        pool.map(|pool| &pool.allocations).ok_or_else(|| unknown_pool(name))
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

    // Each input of `events` with the time of its events.
    fn stamps(&self, events: &Relation) -> Result<Relation> {
        events.reverse().then(&self.clock)
    }

    // A hold strictly before the acquire of its value. Events without a
    // clock contribute no pairs.
    fn check_lifetimes(&self) -> Result<()> {
        let Some(time) = self.clock.pair_views().next().map(|p| p.target) else { return Ok(()) };
        charge_order(time.arity())?;
        let order = lex_less(Side::Input, Side::Output, time.arity());
        let earlier =
            Relation::derived(BTreeMap::from([((time.clone(), time.clone()), order)]), &[]);
        let acquired = self.stamps(&self.model.acquires)?;
        if self.model.holds.image_intersects(&self.clock, &acquired, &earlier)? {
            return Err(invalid("a hold precedes the acquire of its value"));
        }
        Ok(())
    }
}

// The arity of the common time space. An empty clock has depth 0.
fn clock_depth(clock: &Relation) -> usize {
    clock.pair_views().next().map_or(0, |pair| pair.target.arity())
}
