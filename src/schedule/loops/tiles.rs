//! Sets of values of the first levels.
use super::partial::{Fragment, is_quotient};
use super::{Entry, Level, Schedule};
use crate::algebra::{Side, Space};
use crate::name::Var;
use crate::runtime::Limit;
use crate::solver::Formula;
use crate::{Error, Name, Result, Set, invalid};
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
    /// The coordinates and the quotients without the bounds of the domain. The equalities and
    /// strides that all instances share remain.
    fn lattice(&self) -> Result<Formula> {
        let arity = self.entry.space.arity();
        let guard = self.entry.guard();
        let quotients = guard.names().into_iter().filter(|&x| is_quotient(x, arity));
        let instances = guard.clone().project(quotients)?;
        let instances = BTreeMap::from([(self.entry.space.clone(), instances)]);
        points(&Set::derived(instances, &[]).lattice_hull()?).and(&self.quotients)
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
    /// statement in the tile. A level that does not count keeps the values that occur. Equalities
    /// and strides that all instances of a statement share are not bounds, and neither are the
    /// tests between the pieces of its schedule.
    pub fn whole(&self, depth: usize) -> Result<Set> {
        let serial = self.serial();
        serial.check_depth(depth, "a tile")?;
        let domain = self.problem().domain();
        let all = serial.prefixes(domain, depth)?;
        // The levels of a fragment hold on its own strides, but not beyond them.
        let fragments = self.fragments()?;
        let lattices: Vec<_> = fragments.iter().map(Fragment::lattice).collect::<Result<_>>()?;
        let mut broken = Formula::default();
        for (Fragment { entry, .. }, lattice) in fragments.iter().zip(&lattices) {
            // The fragment, and those of the statement that have the other remainders.
            let same = |other: &Entry, its: &Formula| {
                std::ptr::eq(other, entry) || (other.space == entry.space && its != lattice)
            };
            let around = fragments.iter().zip(&lattices).map(|(other, its)| (&other.entry, its));
            let around: Vec<_> = around.filter(|(other, its)| same(other, its)).collect();
            let instances =
                domain.points_in(&entry.space).cloned().unwrap_or_default().and(lattice)?;
            // The points of the levels from `start` to `end`, which all count, without an instance.
            let missing = |start: usize, end: usize| {
                let mut before = Formula::default();
                for (other, _) in &around {
                    before.append(other.values(other.guard(), start)?);
                }
                let possible = before.and(&entry.values(lattice, end)?)?;
                let missing = without(&possible, &entry.values(&instances, end)?)?;
                missing.project((depth..end).map(level))
            };
            let mut start = depth;
            for k in depth..entry.levels().len() {
                let spans = entry.values(lattice, k + 1)?.spans(level(k), &[])?;
                if spans.iter().any(|span| span.lower.is_empty() || span.upper.is_empty()) {
                    if start < k {
                        broken.append(missing(start, k)?);
                    }
                    start = k + 1;
                }
            }
            if start < entry.levels().len() {
                broken.append(missing(start, entry.levels().len())?);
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
