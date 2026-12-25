//! Tick distances of related instances without enumeration.
use crate::algebra::Sign;
use crate::name::Var;
use crate::solver::Formula;
use crate::{Affine, Error, Int, Kind, Relation, Result, Rule, Set};
use num_traits::Signed;

/// Distances between the ticks of related instances, over a whole context.
/// Only the first time coordinate is a tick. Later coordinates can order a
/// pair within the same tick without incurring a penalty.
pub(super) struct TickGaps<'a> {
    clock: &'a Relation,
    instances: Relation,
    context: Formula,
}

impl<'a> TickGaps<'a> {
    pub(super) fn new(clock: &'a Relation, context: &Set) -> Result<Self> {
        Ok(Self { clock, instances: clock.reverse(), context: context.parameter_guard()? })
    }

    /// The largest absolute distance, or for `Kind::Align` one if any pair is
    /// apart and zero otherwise.
    pub(super) fn worst(&self, kind: Kind, rule: &Rule) -> Result<Int> {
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
