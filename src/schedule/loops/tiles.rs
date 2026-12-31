//! Sets of values of the first levels.
use super::{Entry, Schedule};
use crate::algebra::{Side, Space, Stride};
use crate::name::Var;
use crate::runtime::Limit;
use crate::solver::{Atom, Formula, Test, locals};
use crate::{Affine, Error, Name, Result, Set, invalid};
use num_traits::One;
use std::collections::BTreeMap;

fn tuples(depth: usize, points: Formula) -> Result<Set> {
    let space = Space::tuple(Name::ANONYMOUS, depth)?;
    Ok(Set::derived(BTreeMap::from([(space, points)]), &[]))
}

/// The points of the only space of `set`.
fn points(set: &Set) -> Formula {
    let mut all = Formula::default();
    for space in set.spaces() {
        all.append(set.points_in(space).cloned().unwrap_or_default());
    }
    all
}

fn level(k: usize) -> Var {
    Side::Temporary.var(k)
}

/// Whether the bounds of a statement remove a test from its lattice.
fn is_shape(Atom(_, test): &Atom) -> bool {
    matches!(test, Test::Equal | Test::Divisible(_, true))
}

impl Entry {
    /// The coordinates without the bounds of the domain: the equalities and strides remain.
    fn lattice(&self) -> Result<Formula> {
        let active = self.guard();
        if let [row] = active.clauses()
            && locals(row).is_empty()
        {
            let hull = self.active().affine_hull()?;
            let shape = Formula::all(row.iter().filter(|atom| is_shape(atom)).cloned());
            return if self.has_quotients() { Ok(shape) } else { shape.and(&points(&hull)) };
        }
        let instances = self.active();
        let mut lattice = points(&instances.affine_hull()?);
        for axis in 0..self.space.arity() {
            for stride in instances.stride(axis)?.into_values() {
                if let Stride::Periodic { step, offset } = stride
                    && !step.is_one()
                {
                    let shift = Affine::variable(Side::Input.var(axis)) - Affine::constant(offset);
                    lattice =
                        lattice.and(&Formula::all([Atom(shift, Test::Divisible(step, true))]))?;
                }
            }
        }
        Ok(lattice)
    }

    fn has_quotients(&self) -> bool {
        let last = self.guard().names().into_iter().filter_map(|x| Side::Input.index(x)).max();
        last.is_some_and(|last| last >= self.space.arity())
    }

    /// The values of the first `depth` levels at the coordinates in `guard`. Level `k` is
    /// temporary `k`.
    fn values(&self, guard: &Formula, depth: usize) -> Result<Formula> {
        let mut values = guard.clone();
        for (k, value) in self.levels.iter().enumerate().take(depth) {
            values = values.and(&value.constraints(level(k)))?;
        }
        let inputs: Vec<_> =
            values.names().into_iter().filter(|&x| Side::Input.index(x).is_some()).collect();
        values.project(inputs)
    }
}

impl Schedule {
    /// The values of the first `depth` levels that `instances` have.
    fn prefixes(&self, instances: &Set, depth: usize) -> Result<Set> {
        let image = self.times().prefix(self.problem().domain(), depth)?.image(instances)?;
        tuples(depth, points(&image))
    }

    /// The levels that a region of [`Shape`](super::Shape) reads, and its values there with
    /// temporary `k` for level `k`.
    pub(super) fn region(&self, region: &Set) -> Result<(usize, Formula)> {
        let serial = self.serial();
        let (depth, points_of) = serial.resolved(region)?;
        let values = points(&points_of);
        Ok((depth, values.rename(|x| Side::Input.index(x).map_or(x, level))))
    }

    fn resolved(&self, region: &Set) -> Result<(usize, Set)> {
        let domain = self.problem().domain();
        let spaces: Vec<_> = region.spaces().collect();
        let is_empty = region.is_empty()?;
        if let [space] = spaces.as_slice()
            && space.name() == Name::ANONYMOUS
        {
            let depth = space.arity();
            if domain.spaces().any(|space| space.name() == Name::ANONYMOUS) {
                return Err(invalid("a statement has no name, so a region needs instances"));
            }
            if depth == 0 || depth > self.times().width() {
                return Err(invalid("a region needs values of the first levels of the schedule"));
            }
            let all = self.prefixes(domain, depth)?;
            if !is_empty && all.intersection(region)?.is_empty()? {
                return Err(invalid(format!("no instance has levels in the region {region}")));
            }
            return Ok((depth, merged(region, &all)?));
        }
        if let Some(space) = spaces.iter().find(|space| domain.points_in(space).is_none()) {
            return Err(invalid(format!("a region has the unknown statement {}", space.name())));
        }
        let inside = domain.intersection(region)?;
        if !is_empty && inside.is_empty()? {
            return Err(invalid(format!("no instance is in the region {region}")));
        }
        let outside = domain.difference(region)?;
        let last = self.times().entries().map(Entry::tail).max().unwrap_or_default();
        for depth in 0..=last {
            let values = self.prefixes(&inside, depth)?;
            if values.intersection(&self.prefixes(&outside, depth)?)?.is_empty()? {
                let all = self.prefixes(domain, depth)?;
                return Ok((depth, merged(&values, &all)?));
            }
        }
        let example = inside.sample()?.map(|(point, _)| point.to_string()).unwrap_or_default();
        Err(invalid(format!("no loop separates the region of {example} from the other instances")))
    }

    /// The whole tiles, where a tile is a value of the first `depth` levels: the tiles from which
    /// the bounds of the domain remove no point.
    ///
    /// A later level counts if its values are bounded for fixed values of the levels before it,
    /// also without the bounds of the domain. Then each of these values has an instance, for each
    /// statement in the tile and all values of the levels between that occur in it.
    pub fn whole(&self, depth: usize) -> Result<Set> {
        let serial = self.serial();
        let last = serial.times().entries().map(Entry::tail).max().unwrap_or_default();
        if depth == 0 || depth > last {
            return Err(invalid("a tile needs a value of the first levels of the schedule"));
        }
        let all = serial.prefixes(self.problem().domain(), depth)?;
        let mut broken = Formula::default();
        for (entry, _) in self.pieces()? {
            let lattice = entry.lattice()?;
            for k in depth..entry.tail() {
                let possible = entry.values(&lattice, k + 1)?;
                let spans = possible.spans(level(k), &[])?;
                if spans.iter().any(|span| span.lower.is_empty() || span.upper.is_empty()) {
                    continue;
                }
                let present = entry.values(entry.guard(), k + 1)?;
                let before = present.clone().project([level(k)])?;
                let missing = before.and(&possible)?.minus(&present)?;
                broken.append(missing.project((depth..=k).map(level))?);
            }
        }
        let broken = broken.rename(|x| Side::Temporary.index(x).map_or(x, |k| Side::Input.var(k)));
        merged(&all.difference(&tuples(depth, broken)?)?, &all)
    }
}

/// `values` with as few pieces as possible, where only the points of `all` matter. A shape that
/// is too hard to simplify stays.
fn merged(values: &Set, all: &Set) -> Result<Set> {
    let shorter = |shorter: Result<Set>| match shorter {
        Ok(set) => Ok(Some(set)),
        Err(Error::Limit(Limit::Cap(_)) | Error::Unsupported(_)) => Ok(None),
        Err(error) => Err(error),
    };
    let values = shorter(values.simplify())?.unwrap_or_else(|| values.clone());
    if values.piece_count() > 1
        && let Some(hull) = shorter(values.integer_hull())?
        && hull.intersection(all)?.is_subset(&values)?
    {
        return Ok(hull);
    }
    Ok(values)
}
