//! How searches measure a checked clock over a whole context and rank the result.
use crate::algebra::Sign;
use crate::name::Var;
use crate::solver::Formula;
use crate::{Affine, Error, Int, Kind, Relation, Result, Rule, Set};
use num_traits::Signed;
use std::collections::BTreeMap;

/// Independent maxima over the context, compared in field order.
#[derive(serde::Serialize, Clone, Copy, Debug, Default, Eq, Ord, PartialEq, PartialOrd)]
pub struct SlotUsage {
    /// Peak live bytes of the modeled values.
    #[serde(serialize_with = "crate::schedule::solve::decimal")]
    pub peak_bytes: u128,
    /// Total slot capacity, including idle slots.
    #[serde(serialize_with = "crate::schedule::solve::decimal")]
    pub reserved_bytes: u128,
}

/// The order in which every search minimizes, field by field. A search
/// leaves the fields that it does not measure at their default.
///
#[derive(Default, PartialEq, Eq, PartialOrd, Ord)]
pub(in crate::schedule) struct Score {
    pub(in crate::schedule) excess: Int,
    pub(in crate::schedule) slots: Option<SlotUsage>,
    /// Weighted costs by priority.
    pub(in crate::schedule) goals: BTreeMap<u32, Int>,
    pub(in crate::schedule) peaks: Int,
}

impl Score {
    /// Add the cost of one goal at its priority.
    pub(in crate::schedule) fn charge(
        &mut self,
        (priority, weight): (u32, u32),
        cost: impl Into<Int>,
    ) {
        *self.goals.entry(priority).or_default() += cost.into() * weight;
    }
}

/// Bytes above each capacity, summed. Zero iff every bounded pool fits.
pub(in crate::schedule) fn excess(pools: impl IntoIterator<Item = (Int, Option<u128>)>) -> Int {
    let bounded = pools.into_iter().filter_map(|(bytes, capacity)| Some((bytes, capacity?)));
    bounded.map(|(bytes, capacity)| (bytes - Int::from(capacity)).max(Int::ZERO)).sum()
}

/// Distances between the ticks of related instances, over a whole context.
/// Only the first time coordinate is a tick. Later coordinates can order a
/// pair within the same tick without incurring a penalty.
pub(in crate::schedule) struct TickGaps<'a> {
    clock: &'a Relation,
    instances: Relation,
    context: Formula,
}

impl<'a> TickGaps<'a> {
    pub(in crate::schedule) fn new(clock: &'a Relation, context: &Set) -> Result<Self> {
        Ok(Self { clock, instances: clock.reverse(), context: context.parameter_guard()? })
    }

    /// The largest absolute distance, or for `Kind::Align` one if any pair is
    /// apart and zero otherwise.
    pub(in crate::schedule) fn worst(&self, kind: Kind, rule: &Rule) -> Result<Int> {
        crate::runtime::charge(crate::Work::Region)?;
        let delta = Affine::variable(Var::Output(0)) - Affine::variable(Var::Input(0));
        let links = self.instances.then(rule.pairs())?.then(self.clock)?;
        let mut worst = Int::ZERO;
        for pair in links.pair_views() {
            let active = pair.points.and(&self.context)?;
            if pair.source.arity() == 0 || pair.target.arity() == 0 {
                if active.sample()?.is_some() {
                    return Err(Error::Unsupported("gap requires a timestamp coordinate"));
                }
            } else if kind == Kind::Align {
                if active.intersects(&Sign::Nonzero.predicate(delta.clone()))? {
                    return Ok(Int::from(1));
                }
            } else if let Some(bounds) = active.image_bounds(&delta)? {
                let (lo, hi) = bounds.min.zip(bounds.max).ok_or(Error::Unbounded)?;
                worst = worst.max(lo.abs()).max(hi.abs());
            }
        }
        Ok(worst)
    }
}
