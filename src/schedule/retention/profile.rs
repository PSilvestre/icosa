//! A fixed clock and parameter context. Keep the counts when capacities change.
use super::{Model, Retention, between, clock_depth, cut_names, select, side, unknown_pool};
use crate::algebra::Space;
use crate::name::Var;
use crate::solver::Formula;
use crate::{Affine, Int, Name, PiecewisePolynomial, Relation, Result, Set, Values, invalid};
use num_traits::Zero;
use std::collections::BTreeMap;

/// An attaining cut for one pool over the specified context. The set and
/// relation are specialized to `parameters` and `cut`, without enumeration.
/// Holds map outstanding events to the allocations they retain.
#[derive(serde::Serialize, Debug)]
pub struct SymbolicPeak {
    pub pool: Name,
    pub parameters: Values,
    pub cut: Vec<Int>,
    pub bytes: Int,
    pub allocations: Set,
    pub holds: Relation,
}

struct Counts {
    capacity: Option<u128>,
    live: Set,
    physical: PiecewisePolynomial,
}

/// Exact live bytes for all pools under one clock prefix. Construct with
/// [`Retention::profile`]. Updating a capacity reuses every count.
pub struct StorageProfile<'a> {
    model: &'a Model,
    clock: &'a Relation,
    context: Set,
    cuts: Vec<Name>,
    counts: BTreeMap<Name, Counts>,
}

/// The first and last events of each allocation. They depend on the layout
/// only, so resolve them once for a family of clocks.
pub(in crate::schedule) struct Endpoints<'a> {
    model: &'a Model,
    starts: Relation,
    ends: Relation,
}

impl<'a> Endpoints<'a> {
    pub(in crate::schedule) fn new(model: &'a Model) -> Result<Self> {
        let units = model.backing.reverse();
        Ok(Self {
            model,
            starts: units.then(&model.acquires.reverse())?,
            ends: units.then(&model.keeps()?.reverse())?,
        })
    }

    /// Count every cut on the first `depth` time coordinates, or on all of
    /// them. The clock must cover all events of the model and order each
    /// acquire before the holds of its value.
    pub(in crate::schedule) fn profile(
        &self,
        clock: &'a Relation,
        context: &Set,
        depth: Option<usize>,
    ) -> Result<StorageProfile<'a>> {
        let model = self.model;
        let depth = depth.unwrap_or_else(|| clock_depth(clock));
        let cuts = cut_names(depth);
        let declared = model.parameters().chain(context.parameters()).chain(clock.parameters());
        let mut names: Vec<_> = declared.copied().collect();
        names.sort_unstable();
        names.dedup();
        if cuts.iter().any(|cut| names.contains(cut)) {
            return Err(invalid("inputs use a reserved cut parameter"));
        }
        let context = parameter_set(context.parameter_guard()?, &names);
        let acquired = self.starts.then(clock)?;
        let kept = self.ends.then(clock)?;
        let live = between(&acquired, &kept, depth)?.assuming(&context)?;
        let mut counts = BTreeMap::new();
        for super::Pool { name, allocations: pool, capacity } in &model.pools {
            crate::runtime::charge(crate::Work::Region)?;
            let live = live.intersection(pool)?;
            let physical = live.weighted(&model.bytes)?;
            counts.insert(*name, Counts { capacity: *capacity, live, physical });
        }
        Ok(StorageProfile { model, clock, context, cuts, counts })
    }
}

impl Retention {
    /// Prepare symbolic counts on the anonymous parameter set `context`.
    /// Parameters omitted from the context remain free.
    pub fn profile(&self, context: &Set, depth: usize) -> Result<StorageProfile<'_>> {
        self.check_symbolic(depth)?;
        Endpoints::new(&self.model)?.profile(&self.clock, context, Some(depth))
    }
}

fn parameter_set(guard: Formula, names: &[Name]) -> Set {
    Set::derived(BTreeMap::from([(Space::SCALAR, guard)]), names)
}

impl StorageProfile<'_> {
    /// Change just this profile. `None` removes a limit.
    pub fn set_capacity(&mut self, pool: impl Into<Name>, bytes: Option<u128>) -> Result<()> {
        let pool = pool.into();
        self.counts.get_mut(&pool).ok_or_else(|| unknown_pool(pool))?.capacity = bytes;
        Ok(())
    }

    /// The subset of the context where every cut fits every bounded pool.
    /// Project the cuts of violations before taking the complement.
    pub fn fitting(&self) -> Result<Set> {
        let mut bad = Formula::default();
        for pool in self.counts.values() {
            crate::runtime::charge(crate::Work::Region)?;
            if let Some(limit) = pool.capacity {
                let over = pool.physical.above(&Int::from(limit))?;
                let cuts = self.cuts.iter().map(|&cut| Var::Parameter(cut));
                bad.append(over.parameter_guard()?.project(cuts)?);
            }
        }
        self.context.difference(&parameter_set(bad, self.context.parameters()))
    }

    pub(in crate::schedule) fn maxima(&self) -> Result<BTreeMap<Name, Int>> {
        self.counts.iter().map(|(&name, pool)| Ok((name, pool.physical.maximum()?))).collect()
    }

    /// Recover a maximizing assignment and its live backing units. A zero
    /// maximum still has a witness in any nonempty context. The cut can
    /// fall between events. Returns `None` only for an empty context.
    pub fn peak(&self, pool: impl Into<Name>) -> Result<Option<SymbolicPeak>> {
        let pool = pool.into();
        let counts = self.counts.get(&pool).ok_or_else(|| unknown_pool(pool))?;
        let usage = &counts.physical;
        let bytes = usage.maximum()?;
        let points = if bytes.is_zero() {
            self.context.clone()
        } else {
            usage.above(&(&bytes - 1))?.intersection(&self.context)?
        };
        let Some((_, mut at)) = points.sample()? else {
            if self.context.is_empty()? {
                return Ok(None);
            }
            return Err(invalid("maximum has no attaining cut"));
        };
        for &name in self.context.parameters().iter().chain(&self.cuts) {
            at.entry(name).or_default();
        }
        if usage.evaluate(&at)? != bytes {
            return Err(invalid("peak witness does not attain the maximum"));
        }
        let allocations = counts.live.clone().specialize(&at)?;
        let holds = self.remaining(&allocations, &at)?;
        let cut = self.cuts.iter().map(|name| at.remove(name).unwrap()).collect();
        Ok(Some(SymbolicPeak { pool, parameters: at, cut, bytes, allocations, holds }))
    }

    fn remaining(&self, allocations: &Set, at: &Values) -> Result<Relation> {
        let from_cut = side(self.cuts.len(), true).replace(|x| match x {
            Var::Parameter(name) if at.contains_key(&name) => Affine::constant(at[&name].clone()),
            _ => Affine::variable(x),
        });
        let later = select(self.clock, &from_cut, &[])?;
        let model = self.model;
        let holds = model.holds.restrict_domain(&later)?.then(&model.backing)?.specialize(at)?;
        holds.restrict_range(allocations)
    }
}
