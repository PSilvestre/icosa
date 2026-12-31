//! Sets of values of the first levels.
use super::partial::{Fragment, is_quotient};
use super::{Entry, Level, Schedule};
use crate::algebra::{Side, Space};
use crate::name::Var;
use crate::runtime::Limit;
use crate::solver::{Clause, Formula};
use crate::{Error, Name, Result, Set, Test, invalid};
use std::collections::{BTreeMap, BTreeSet};
use std::ops::Range;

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

/// The coordinate `k` of a tuple for level `k`.
fn coordinate(x: Var) -> Var {
    Side::Temporary.index(x).map_or(x, |k| Side::Input.var(k))
}

/// Level `k` for the coordinate `k` of a tuple.
fn level_of(x: Var) -> Var {
    Side::Input.index(x).map_or(x, level)
}

/// Values of the first `depth` levels, where level `k` is temporary `k`.
pub(super) struct Points {
    pub(super) depth: usize,
    pub(super) inside: Formula,
    /// The same values of each statement, with the equalities between its levels. Only a cut
    /// needs them.
    pub(super) related: Option<Formula>,
}

impl Fragment {
    /// The coordinates and the quotients where the levels of the fragment hold, without the bounds
    /// of the domain: the equalities and strides that all its instances share, and the remainders
    /// that they have.
    fn lattice(&self) -> Result<Formula> {
        let arity = self.entry.space.arity();
        let guard = self.entry.guard();
        let quotients = guard.names().into_iter().filter(|&x| is_quotient(x, arity));
        let instances = guard.clone().project(quotients)?;
        let tests: BTreeSet<Clause> = instances
            .clauses()
            .iter()
            .map(|row| {
                row.iter().filter(|a| matches!(a.1, Test::Divisible(_, true))).cloned().collect()
            })
            .collect();
        let mut remainders = Formula::default();
        for row in tests {
            remainders.append(Formula::all(row));
        }
        let instances = BTreeMap::from([(self.entry.space.clone(), instances)]);
        let hull = points(&Set::derived(instances, &[]).lattice_hull()?);
        hull.and(&remainders)?.and(&self.quotients)
    }
}

impl Entry {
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

    /// The runs of levels from `depth` on that have bounds at the coordinates in `lattice`, for
    /// fixed values of the levels before them.
    fn counted(&self, lattice: &Formula, depth: usize) -> Result<Vec<Range<usize>>> {
        let mut runs: Vec<Range<usize>> = Vec::new();
        for k in depth..self.levels.len() {
            let spans = self.values(lattice, k + 1)?.spans(level(k), &[])?;
            if spans.iter().any(|span| span.lower.is_empty() || span.upper.is_empty()) {
                continue;
            }
            match runs.last_mut() {
                Some(run) if run.end == k => run.end += 1,
                _ => runs.push(k..k + 1),
            }
        }
        Ok(runs)
    }
}

impl Schedule {
    /// The values of the first `depth` levels that `instances` have.
    fn prefixes(&self, instances: &Set, depth: usize) -> Result<Set> {
        let image = self.times().prefix(self.problem().domain(), depth)?.image(instances)?;
        tuples(depth, points(&image))
    }

    /// The values that a region of [`Shape`](super::Shape) selects.
    pub(super) fn region(&self, region: &Set) -> Result<Points> {
        let (depth, inside) = self.serial().resolved(region)?;
        let inside = points(&inside).rename(level_of);
        Ok(Points { depth, inside, related: None })
    }

    /// The same for a region that cuts the scans.
    pub(super) fn cut(&self, region: &Set) -> Result<Points> {
        let serial = self.serial();
        let Points { depth, inside, .. } = serial.region(region)?;
        let mut hulls: Vec<Formula> = Vec::new();
        for Fragment { entry, .. } in serial.fragments()? {
            let values = entry.values(entry.guard(), depth)?;
            let hull = points(&tuples(depth, values.rename(coordinate))?.affine_hull()?);
            if !hulls.contains(&hull) {
                hulls.push(hull);
            }
        }
        let mut related = Formula::default();
        for hull in hulls {
            related.append(inside.and(&hull.rename(level_of))?);
        }
        Ok(Points { depth, inside, related: Some(related.canonical()) })
    }

    /// Check that `what` can have values of `depth` levels.
    fn check_depth(&self, depth: usize, what: &str) -> Result<()> {
        let width = self.times().width();
        if (1..=width).contains(&depth) {
            return Ok(());
        }
        Err(invalid(format!(
            "the schedule has {width} levels, so {what} has 1 to {width} of them, not {depth}"
        )))
    }

    /// The first levels of the statements in `instances` that leave one level open, or all.
    fn first_open(&self, instances: &Set) -> usize {
        let names: BTreeSet<_> = instances.spaces().cloned().collect();
        let entries = self.times().entries().filter(|entry| names.contains(entry.space()));
        let varies = |level: &Level| level.value.value().is_none();
        let first = entries.map(|entry| {
            let open = entry.levels().iter().position(varies);
            open.map_or(entry.levels().len(), |k| k + 1)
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
            self.check_depth(depth, "a region")?;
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
        for depth in self.first_open(&inside)..=self.times().width() {
            let values = self.prefixes(&inside, depth)?;
            if values.intersection(&self.prefixes(&outside, depth)?)?.is_empty()? {
                let all = self.prefixes(domain, depth)?;
                return Ok((depth, merged(&values, &all)?));
            }
        }
        let example = inside.sample()?.map_or_default(|(point, _)| point.to_string());
        Err(invalid(format!("no loop separates the region of {example} from the other instances")))
    }

    /// The whole tiles, where a tile is a value of the first `depth` levels that an instance has:
    /// the tiles from which the bounds of the domain remove no point.
    ///
    /// A later level counts if its values are bounded for fixed values of the levels before it,
    /// also without the bounds of the domain. Then each of these values has an instance, for each
    /// statement that has one in the tile. A level that does not count keeps the values that occur.
    /// Equalities and strides that all instances of a statement share are not bounds.
    ///
    /// A map can give a statement its levels in pieces. Then the levels of a piece hold for the
    /// equalities, strides and remainders of its instances, such as `i % 3 = 0 or i % 3 = 1`, and
    /// no piece tells the level of a point that has none of these. A test `i % 3 != 2` is not
    /// such a remainder. Two pieces that differ only by a bound count alone, each in the
    /// tiles that it reaches.
    pub fn whole(&self, depth: usize) -> Result<Set> {
        let serial = self.serial();
        serial.check_depth(depth, "a tile")?;
        let domain = self.problem().domain();
        let all = serial.prefixes(domain, depth)?;
        let fragments = self.fragments()?;
        let lattices: Vec<_> = fragments.iter().map(Fragment::lattice).collect::<Result<_>>()?;
        let mut broken = Formula::default();
        for (Fragment { entry, .. }, lattice) in fragments.iter().zip(&lattices) {
            let others = fragments.iter().zip(&lattices);
            let others = others.filter(|(f, its)| f.entry.space == entry.space && *its != lattice);
            let around: Vec<&Entry> = others.map(|(f, _)| &f.entry).chain([entry]).collect();
            let instances = domain.points_in(&entry.space).cloned().unwrap_or_default();
            let instances = instances.and(lattice)?;
            for Range { start, end } in entry.counted(lattice, depth)? {
                let mut before = Formula::default();
                for entry in &around {
                    before.append(entry.values(entry.guard(), start)?);
                }
                let possible = before.and(&entry.values(lattice, end)?)?;
                let missing = without(&possible, &entry.values(&instances, end)?)?;
                broken.append(missing.project((depth..end).map(level))?);
            }
        }
        // The part of each broken tile that `all` does not imply is often one bound.
        let broken = tuples(depth, broken.rename(coordinate))?.gist(&all)?;
        merged(&all.difference(&broken)?, &tuples(depth, Formula::all([]))?)
    }
}

/// The points of `all` outside `present`. One conjunction gives one piece for each test that fails,
/// which can overlap: disjoint pieces would need the other tests too.
fn without(all: &Formula, present: &Formula) -> Result<Formula> {
    let [row] = present.clauses() else { return all.minus(present) };
    if present.has_locals() {
        return all.minus(present);
    }
    let mut outside = Formula::default();
    for test in row {
        outside.append(all.and(&Formula::all([test.clone().negate()]))?);
    }
    Ok(outside)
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
        && !points(&values).has_locals()
        && let Some(hull) = shorter(values.integer_hull())?
        && hull.intersection(all)?.is_subset(&values)?
    {
        return Ok(hull);
    }
    Ok(values)
}
