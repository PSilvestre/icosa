//! Sets of values of the first levels.
use super::{Entry, Level, Schedule};
use crate::algebra::{Side, Space, Stride};
use crate::name::Var;
use crate::runtime::Limit;
use crate::solver::{Atom, Formula, Test, locals};
use crate::{Affine, Error, Name, Result, Set, invalid};
use num_traits::One;
use std::collections::{BTreeMap, BTreeSet};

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

/// The number of a level as the coordinate of a tuple, and back.
fn coordinate(x: Var) -> Var {
    Side::Temporary.index(x).map_or(x, |k| Side::Input.var(k))
}

/// The equalities and strides that every clause proves.
fn shared(points: &Formula) -> Result<Formula> {
    let is_stride = |atom: &&Atom| {
        let test = matches!(atom.1, Test::Equal | Test::Divisible(_, true));
        test && locals(std::slice::from_ref(*atom)).is_empty()
    };
    let mut shared: Vec<Atom> = Vec::new();
    for atom in points.clauses().iter().flatten().filter(is_stride) {
        let fails = Formula::all([atom.clone().negate()]);
        if !shared.contains(atom) && !points.intersects(&fails)? {
            shared.push(atom.clone());
        }
    }
    Ok(Formula::all(shared))
}

impl Entry {
    /// The coordinates without the bounds of the domain. The equalities and strides that all
    /// instances share remain.
    fn lattice(&self) -> Result<Formula> {
        let mut lattice = shared(self.guard())?;
        if self.has_quotients() {
            // These tests read coordinates that the instances do not have.
            return Ok(lattice);
        }
        let instances = self.active();
        lattice = lattice.and(&points(&instances.affine_hull()?))?;
        if self.guard().clauses().iter().all(|row| locals(row).is_empty()) {
            return Ok(lattice);
        }
        // A local variable can hide a stride.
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

    /// The number of levels that a region of [`Shape`](super::Shape) reads, and its values there
    /// with temporary `k` for level `k`. The second formula has the same values of each statement,
    /// with the equalities between its levels.
    pub(super) fn region(&self, region: &Set) -> Result<(usize, Formula, Formula)> {
        let serial = self.serial();
        let (depth, inside) = serial.resolved(region)?;
        let inside = points(&inside).rename(|x| Side::Input.index(x).map_or(x, level));
        let mut hulls: Vec<Formula> = Vec::new();
        for (entry, _) in serial.pieces()? {
            let values = entry.values(entry.guard(), depth)?;
            let hull = points(&tuples(depth, values.rename(coordinate))?.affine_hull()?);
            if !hulls.contains(&hull) {
                hulls.push(hull);
            }
        }
        let mut related = Formula::default();
        for hull in hulls {
            let hull = hull.rename(|x| Side::Input.index(x).map_or(x, level));
            related.append(inside.and(&hull)?);
        }
        Ok((depth, inside, related.canonical()))
    }

    /// The first levels of the statements in `instances` that leave one level open, or all.
    fn first_open(&self, instances: &Set) -> usize {
        let names: BTreeSet<_> = instances.spaces().cloned().collect();
        let entries = self.times().entries().filter(|entry| names.contains(entry.space()));
        let varies = |level: &Level| level.value.value().is_none();
        let first = entries.map(|entry| {
            let open = entry.levels().iter().position(varies);
            open.map_or(entry.tail(), |k| k + 1)
        });
        first.max().unwrap_or_default()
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
            let width = self.times().width();
            if depth == 0 || depth > width {
                return Err(invalid(format!(
                    "the schedule has {width} levels, so a region has 1 to {width} of them, \
                     not {depth}"
                )));
            }
            let all = self.prefixes(domain, depth)?;
            if !is_empty && all.intersection(region)?.is_empty()? {
                return Err(invalid(format!("no instance has levels in the region {region}")));
            }
            return Ok((depth, merged(region, &all)?));
        }
        if let Some(space) = spaces.iter().find(|space| domain.points_in(space).is_none()) {
            let (name, arity) = (space.name(), space.arity());
            let known = domain.spaces().find(|space| space.name() == name);
            return Err(invalid(known.map_or_else(
                || format!("a region has the unknown statement {name}"),
                |known| format!("statement {name} has {} coordinates, not {arity}", known.arity()),
            )));
        }
        let inside = domain.intersection(region)?;
        if !is_empty && inside.is_empty()? {
            return Err(invalid(format!("no instance is in the region {region}")));
        }
        let outside = domain.difference(region)?;
        let last = self.times().entries().map(Entry::tail).max().unwrap_or_default();
        for depth in self.first_open(&inside)..=last {
            let values = self.prefixes(&inside, depth)?;
            if values.intersection(&self.prefixes(&outside, depth)?)?.is_empty()? {
                let all = self.prefixes(domain, depth)?;
                return Ok((depth, merged(&values, &all)?));
            }
        }
        let example = inside.sample()?.map_or_default(|(point, _)| point.to_string());
        Err(invalid(format!("no loop separates the region of {example} from the other instances")))
    }

    /// The whole tiles, where a tile is a value of the first `depth` levels: the tiles from which
    /// the bounds of the domain remove no point.
    ///
    /// A later level counts if its values are bounded for fixed values of the levels before it,
    /// also without the bounds of the domain. Then each of these values has an instance, for each
    /// statement in the tile and all values of the levels between that occur in it. Equalities and
    /// strides that all instances of a statement share are not bounds.
    pub fn whole(&self, depth: usize) -> Result<Set> {
        let serial = self.serial();
        let last = serial.times().entries().map(Entry::tail).max().unwrap_or_default();
        if depth == 0 || depth > last {
            return Err(invalid(format!(
                "the schedule has {last} levels, so a tile has 1 to {last} of them, not {depth}"
            )));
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
        let broken = broken.rename(coordinate);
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
