//! Concrete storage of one execution at fixed parameters.
//!
//! [`Events`] enumerates a model at one binding, independent of any clock.
//! The caller states the steps that each event occupies. That choice alone
//! defines the peak, which is always the earliest step with the most live
//! bytes:
//!
//! | Peak | A step is | An event occupies |
//! | --- | --- | --- |
//! | serial | a position in a total order | its own position |
//! | clock cut | a distinct time prefix | its own prefix, together with all ties |
//! | timed | an elapsed tick | every tick from its start to its end |
use super::{Cut, Model, Overrun, Peak, Retained, Retention, RetentionCheck};
use crate::runtime::{self, Traversal};
use crate::{Error, Name, Point, Relation, Result, Values, Work, invalid};
use num_traits::ToPrimitive;
use std::collections::BTreeMap;

/// An inclusive range of steps.
#[derive(Clone, Copy, Debug)]
pub(in crate::schedule) struct Span<T> {
    pub(in crate::schedule) first: T,
    pub(in crate::schedule) last: T,
}

impl<T: Copy + Ord> Span<T> {
    pub(in crate::schedule) fn at(step: T) -> Self {
        Self { first: step, last: step }
    }

    fn join(self, other: Self) -> Self {
        Self { first: self.first.min(other.first), last: self.last.max(other.last) }
    }

    fn contains(self, step: T) -> bool {
        self.first <= step && step <= self.last
    }
}

/// One end of a span. At equal steps every start precedes every end.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(in crate::schedule) enum Change {
    Start,
    End,
}

/// Visit both ends of each span in step order, with ties in input order.
/// Returns the earliest step with the most live bytes, or none without spans.
pub(in crate::schedule) fn busiest<T: Copy + Ord>(
    spans: impl IntoIterator<Item = (Span<T>, u128)>,
    mut visit: impl FnMut(Change, usize),
) -> Result<Option<(T, u128)>> {
    let mut changes = Vec::new();
    for (index, (span, bytes)) in spans.into_iter().enumerate() {
        changes.push((span.first, Change::Start, index, bytes));
        changes.push((span.last, Change::End, index, bytes));
    }
    changes.sort_unstable();
    let (mut live, mut best) = (0u128, None::<(T, u128)>);
    for (step, change, index, bytes) in changes {
        visit(change, index);
        match change {
            Change::Start => {
                live = live.checked_add(bytes).ok_or_else(overflow)?;
                if best.is_none_or(|(_, peak)| live > peak) {
                    best = Some((step, live));
                }
            }
            Change::End => live -= bytes,
        }
    }
    Ok(best)
}

/// The physical peak of one pool, with the logical bytes and allocations live
/// at the same step. A pool without allocations has no step and no bytes.
#[derive(Debug)]
pub(in crate::schedule) struct PoolPeak<T> {
    pub(in crate::schedule) pool: Name,
    pub(in crate::schedule) capacity: Option<u128>,
    pub(in crate::schedule) step: Option<T>,
    pub(in crate::schedule) logical: u128,
    pub(in crate::schedule) physical: u128,
}

impl<T> PoolPeak<T> {
    pub(in crate::schedule) fn report(
        self,
        parameters: Values,
        cut: impl FnOnce(T) -> Cut,
    ) -> Peak {
        let Self { pool, step, logical, physical, .. } = self;
        Peak { pool, parameters, cut: step.map(cut), logical, physical }
    }
}

/// A storage model enumerated at one parameter binding.
#[derive(Debug)]
pub(in crate::schedule) struct Events {
    /// Distinct acquire and hold events in point order.
    points: Vec<Point>,
    values: Vec<Value>,
    allocations: Vec<Allocation>,
    pools: Vec<Pool>,
}

#[derive(Debug)]
struct Value {
    bytes: u128,
    acquire: usize,
    holds: Vec<usize>,
}

#[derive(Debug)]
struct Allocation {
    point: Point,
    bytes: u128,
    /// The values it backs, never empty.
    values: Vec<usize>,
}

#[derive(Debug)]
struct Pool {
    name: Name,
    capacity: Option<u128>,
    members: Vec<usize>,
}

fn overflow() -> Error {
    invalid("storage totals overflow u128")
}

fn sorted<T: Ord>(mut items: Vec<T>) -> Vec<T> {
    items.sort_unstable();
    items.dedup();
    items
}

fn find(index: &[Point], point: &Point) -> Result<usize> {
    index.binary_search(point).map_err(|_| invalid(format!("undeclared storage point {point}")))
}

fn sizes(bytes: &Relation, params: &Values, limit: usize) -> Result<BTreeMap<Point, u128>> {
    let pairs = bytes.pairs(params, limit)?.into_iter();
    pairs
        .map(|(point, size)| {
            let bytes = size.coordinates.first().and_then(ToPrimitive::to_u128);
            Ok((point, bytes.ok_or_else(|| invalid("byte counts must be nonnegative u128"))?))
        })
        .collect()
}

impl Events {
    /// Each enumeration is bounded by `limit`. A byte count above `u128` is
    /// [`Error::Invalid`](crate::Error::Invalid).
    pub(in crate::schedule) fn new(model: &Model, params: &Values, limit: usize) -> Result<Self> {
        let measured = model.values.union(&model.backing.range()?);
        let sizes = sizes(&model.bytes.restrict_domain(&measured)?, params, limit)?;
        let size = |point: &Point| {
            let bytes = sizes.get(point).copied();
            bytes.ok_or_else(|| invalid(format!("missing byte count for {point}")))
        };
        // The model gives each value one allocation and one acquire, so both
        // sorted lists name the same values. Holds name no other value.
        let backing = sorted(model.backing.pairs(params, limit)?);
        let acquires = sorted(model.acquires.reverse().pairs(params, limit)?);
        let holds = sorted(model.holds.reverse().pairs(params, limit)?);
        let points = sorted(acquires.iter().chain(&holds).map(|(_, e)| e.clone()).collect());
        let places = sorted(backing.iter().map(|(_, a)| a.clone()).collect());

        let mut allocations = Vec::with_capacity(places.len());
        for point in &places {
            let (point, bytes) = (point.clone(), size(point)?);
            allocations.push(Allocation { point, bytes, values: Vec::new() });
        }
        let mut values = Vec::with_capacity(backing.len());
        let mut holds = holds.iter().peekable();
        let mut visits = Traversal::default();
        for ((value, allocation), (_, acquire)) in backing.iter().zip(&acquires) {
            visits.step()?;
            allocations[find(&places, allocation)?].values.push(values.len());
            let mut events = Vec::new();
            while let Some((_, event)) = holds.next_if(|(held, _)| held == value) {
                visits.step()?;
                events.push(find(&points, event)?);
            }
            let acquire = find(&points, acquire)?;
            values.push(Value { bytes: size(value)?, acquire, holds: events });
        }
        let mut pools = Vec::with_capacity(model.pools.len());
        for super::Pool { name, allocations: members, capacity } in &model.pools {
            let members = members.points(params, limit)?;
            let members = members.iter().map(|p| find(&places, p)).collect::<Result<_>>()?;
            pools.push(Pool { name: *name, capacity: *capacity, members });
        }
        Ok(Self { points, values, allocations, pools })
    }

    /// Values that each have their own allocation, outside any pool. `values` gives the acquire
    /// of each value, its bytes and its distinct holds, as positions in `points`.
    pub(in crate::schedule) fn unshared(
        points: Vec<Point>,
        values: impl IntoIterator<Item = (usize, u128, Vec<usize>)>,
    ) -> Self {
        let (mut owned, mut allocations) = (Vec::new(), Vec::new());
        for (acquire, bytes, holds) in values {
            let (point, values) = (points[acquire].clone(), vec![owned.len()]);
            allocations.push(Allocation { point, bytes, values });
            owned.push(Value { bytes, acquire, holds });
        }
        Self { points, values: owned, allocations, pools: Vec::new() }
    }

    /// The acquire, the bytes and the holds of each value, in the order of [`Self::locate`].
    pub(in crate::schedule) fn values(&self) -> impl Iterator<Item = (usize, u128, &[usize])> {
        self.values.iter().map(|value| (value.acquire, value.bytes, value.holds.as_slice()))
    }

    /// Look up every event, in the order that [`Self::occupy`] takes.
    pub(in crate::schedule) fn locate<T, E>(
        &self,
        find: impl FnMut(&Point) -> std::result::Result<T, E>,
    ) -> std::result::Result<Vec<T>, E> {
        self.points.iter().map(find).collect()
    }

    /// Place every event, in the order of [`Self::locate`]. A value lives
    /// from its acquire through its last hold. An allocation lives from the
    /// first acquire through the last hold of its values, including gaps
    /// between aliases. A hold before its acquire is
    /// [`Error::Invalid`](crate::Error::Invalid).
    pub(in crate::schedule) fn occupy<T: Copy + Ord>(
        &self,
        steps: Vec<Span<T>>,
    ) -> Result<Occupancy<'_, T>> {
        runtime::charge_many(Work::MemoryEvent, steps.len())?;
        let mut visits = Traversal::default();
        let mut values = Vec::with_capacity(self.values.len());
        for Value { acquire, holds, .. } in &self.values {
            visits.add(holds.len().saturating_add(1))?;
            let mut live = steps[*acquire];
            for &hold in holds.iter().filter(|&hold| hold != acquire) {
                // A separate read can start only after the acquire has completed.
                if steps[hold].first < steps[*acquire].last {
                    return Err(invalid("a hold precedes the acquire of its value"));
                }
                live = live.join(steps[hold]);
            }
            values.push(live);
        }
        let allocations = self.allocations.iter().map(|allocation| {
            let spans = allocation.values.iter().map(|&v| values[v]);
            spans.reduce(Span::join).expect("an allocation backs some value")
        });
        Ok(Occupancy { allocations: allocations.collect(), events: self, steps, values })
    }
}

/// Live storage of one execution. Each quantity is computed on request.
#[derive(Debug)]
pub(in crate::schedule) struct Occupancy<'e, T> {
    events: &'e Events,
    steps: Vec<Span<T>>,
    values: Vec<Span<T>>,
    allocations: Vec<Span<T>>,
}

impl<'e, T: Copy + Ord> Occupancy<'e, T> {
    /// Each allocation with its bytes and the steps that it occupies.
    pub(in crate::schedule) fn allocations(
        &self,
    ) -> impl Iterator<Item = (&'e Point, u128, Span<T>)> {
        let allocations = self.events.allocations.iter().zip(&self.allocations);
        allocations.map(|(allocation, &span)| (&allocation.point, allocation.bytes, span))
    }

    /// Physical bytes times elapsed units, summed over the allocations.
    pub(in crate::schedule) fn memory_time(
        &self,
        elapsed: impl Fn(Span<T>) -> u128,
    ) -> Result<u128> {
        let mut visits = Traversal::default();
        let mut total = 0u128;
        for (allocation, &span) in self.events.allocations.iter().zip(&self.allocations) {
            visits.step()?;
            let cost = allocation.bytes.checked_mul(elapsed(span));
            total = cost.and_then(|cost| total.checked_add(cost)).ok_or_else(overflow)?;
        }
        Ok(total)
    }

    /// One peak per pool in caller order.
    pub(in crate::schedule) fn peaks(&self) -> Result<Vec<PoolPeak<T>>> {
        self.events.pools.iter().map(|pool| self.peak(pool)).collect()
    }

    fn peak(&self, pool: &Pool) -> Result<PoolPeak<T>> {
        let &Pool { name, capacity, ref members } = pool;
        let mut visits = Traversal::default();
        visits.add(members.len())?;
        let span = |&a: &usize| (self.allocations[a], self.events.allocations[a].bytes);
        let peak = busiest(members.iter().map(span), |_, _| {})?;
        let mut logical = 0u128;
        if let Some((step, _)) = peak {
            for &a in members.iter().filter(|&&a| self.allocations[a].contains(step)) {
                let values = &self.events.allocations[a].values;
                visits.add(values.len())?;
                for &v in values.iter().filter(|&&v| self.values[v].contains(step)) {
                    let sum = logical.checked_add(self.events.values[v].bytes);
                    logical = sum.ok_or_else(overflow)?;
                }
            }
        }
        let (step, physical) = peak.unzip();
        Ok(PoolPeak { pool: name, capacity, step, logical, physical: physical.unwrap_or(0) })
    }

    /// The allocations of `pool` that are live at `step`, largest first, then by allocation.
    pub(in crate::schedule) fn retained(&self, pool: Name, step: T) -> Result<Vec<Retained>> {
        let mut visits = Traversal::default();
        let mut live = Vec::new();
        let pools = self.events.pools.iter().filter(|p| p.name == pool);
        for &a in pools.flat_map(|p| &p.members) {
            visits.step()?;
            if self.allocations[a].contains(step) {
                let Allocation { point, bytes, values } = &self.events.allocations[a];
                let holders = self.holders(values, step, &mut visits)?;
                live.push(Retained { allocation: point.clone(), bytes: *bytes, holders });
            }
        }
        live.sort_by(|x, y| y.bytes.cmp(&x.bytes).then_with(|| x.allocation.cmp(&y.allocation)));
        Ok(live)
    }

    // Distinct hold events at or after `step`, in step order. Acquires are
    // not holders, so scratch has none.
    fn holders(&self, values: &[usize], step: T, visits: &mut Traversal) -> Result<Vec<Point>> {
        let mut holders = Vec::new();
        for &v in values {
            let holds = &self.events.values[v].holds;
            visits.add(holds.len())?;
            let holds = holds.iter().map(|&e| (self.steps[e].last, e));
            holders.extend(holds.filter(|&(last, _)| last >= step));
        }
        let holders = sorted(holders).into_iter();
        Ok(holders.map(|(_, e)| self.events.points[e].clone()).collect())
    }
}

impl Retention {
    /// Sweep the execution given by the clock at fixed parameters.
    ///
    /// Events tied on the first `depth` time coordinates share a step and
    /// overlap. `depth` ranges from one to [`Self::depth`], or is zero for a
    /// zero-dimensional clock. Each pool reports its earliest physical peak
    /// in caller order, with the logical bytes live at the same step.
    /// [`Peak::cut`] is the time prefix of that step, and is absent when
    /// the pool has no allocation at `params`. The first pool above its capacity
    /// gives [`RetentionCheck::Exceeds`] with its live allocations, largest
    /// first. Each lists its hold events at or after the cut, so scratch
    /// lists none. An event without a time at `params` gives
    /// [`RetentionCheck::MissingClock`]. The result describes this execution
    /// only. Each enumeration is bounded by `limit`.
    pub fn check(&self, params: &Values, depth: usize, limit: usize) -> Result<RetentionCheck> {
        self.check_depth(depth)?;
        let events = Events::new(&self.model, params, limit)?;
        let times = self.clock.restrict_domain(&self.model.events)?.pairs(params, limit)?;
        let times: BTreeMap<_, _> = times.into_iter().collect();
        let steps = events.locate(|point| {
            let time = times.get(point).ok_or_else(|| point.clone())?;
            Ok(Span::at(&time.coordinates[..depth]))
        });
        let steps = match steps {
            Ok(steps) => steps,
            Err(missing) => return Ok(RetentionCheck::MissingClock(missing)),
        };
        let live = events.occupy(steps)?;
        let mut peaks = Vec::new();
        for found in live.peaks()? {
            let (step, capacity) = (found.step, found.capacity);
            let peak = found.report(params.clone(), |time| Cut::Time(time.to_vec()));
            if let (Some(step), Some(capacity)) = (step, capacity)
                && peak.physical > capacity
            {
                let retained = live.retained(peak.pool, step)?;
                let excess = peak.physical - capacity;
                let overrun = Overrun { peak, capacity, excess, retained };
                return Ok(RetentionCheck::Exceeds(Box::new(overrun)));
            }
            peaks.push(peak);
        }
        Ok(RetentionCheck::Fits(peaks))
    }
}
