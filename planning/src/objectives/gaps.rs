//! Tick distances of related instances without enumeration.
use crate::variables;
use icosa::runtime::charge;
use icosa::{
    Error, Int, Relation, Result, Rule, Set, algebra::tuple, runtime::Work, schedule::Kind,
};
use num_traits::Signed;

/// Distances between the ticks of related instances, over a whole context.
/// Only the first time coordinate is a tick. Later coordinates can order a
/// pair within the same tick without incurring a penalty.
pub(super) struct TickGaps<'a> {
    ticks: Relation,
    instances: Relation,
    context: &'a Set,
}

impl<'a> TickGaps<'a> {
    /// `clock` maps to one anonymous time tuple with at least one coordinate.
    pub(super) fn new(clock: &Relation, context: &'a Set) -> Result<Self> {
        let time = variables(clock.keys().next().map_or(1, |(_, time)| time.arity()));
        let first = tuple("", &time).to(tuple("", &time[..1]), [])?;
        let ticks = clock.then(&first)?;
        Ok(Self { instances: ticks.reverse(), ticks, context })
    }

    /// The largest absolute distance, or for `Kind::Align` one if any pair is
    /// apart and zero otherwise.
    pub(super) fn worst(&self, kind: Kind, rule: &Rule) -> Result<Int> {
        charge(Work::Region, 1)?;
        let links = self.instances.then(rule.pairs())?.then(&self.ticks)?;
        let Some((low, high)) = links.deltas()?.assuming(self.context)?.axis_range(0)? else {
            return Ok(Int::ZERO);
        };
        let worst = low.zip(high).map(|(low, high)| low.abs().max(high.abs()));
        if kind == Kind::Align {
            return Ok(Int::from(worst != Some(Int::ZERO)));
        }
        worst.ok_or(Error::Unbounded)
    }
}
