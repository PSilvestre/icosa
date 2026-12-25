//! The one comparison of two entries, with the queries and checks that use it.
use super::{Entry, Level, TEMPORARIES, Times, above};
use crate::algebra::{
    COALESCE_PAIRS, PairView, Side, Sign, Space, rename, same_coordinates, where_signs, witness,
};
use crate::name::{Assignment, Var};
use crate::runtime::{self, Traversal};
use crate::schedule::{DependenceWitness, Kind, Rule, required};
use crate::solver::{Formula, Test};
use crate::{Affine, Name, Point, Relation, Result, Values, invalid};
use num_integer::Integer;
use num_traits::{One, Signed, Zero};
use std::borrow::Cow;
use std::ops::Range;

/// Why a required pair is not in order.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OrderFailure {
    /// An end has no time.
    MissingClock,
    /// The later instance has the earlier time, or both ends are one instance.
    Reversed,
    /// The times leave the two instances in either order.
    Unordered,
}

/// A required pair and one parameter assignment on which its order fails.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OrderWitness {
    pub before: Point,
    pub after: Point,
    pub parameters: Values,
    pub reason: OrderFailure,
}

/// The part of `points` in every scope. A clause inside a scope is not split.
pub(super) fn clip<'p>(points: &'p Formula, scopes: &[Formula]) -> Result<Cow<'p, Formula>> {
    if scopes.is_empty() {
        return Ok(Cow::Borrowed(points));
    }
    let scopes: Vec<_> = scopes.iter().collect();
    let mut comparisons = COALESCE_PAIRS;
    points.clip(&scopes, &mut comparisons).map(Cow::Owned)
}

/// A point of `found`, also in `pairs` if they are not part of it yet.
fn sample(found: &Formula, pairs: Option<&Formula>) -> Result<Option<Assignment>> {
    pairs.map_or_else(|| found.sample(), |pairs| pairs.intersection_sample(found))
}

/// An entry at one end of a pair.
struct End<'a> {
    entry: &'a Entry,
    side: Side,
    /// The temporaries of the entry start here.
    first: u32,
}

impl End<'_> {
    fn rename(&self, x: Var) -> Var {
        match x {
            Var::Temporary(i) => Var::Temporary(self.first + i),
            _ => Side::Input.index(x).map_or(x, |i| self.side.var(i)),
        }
    }

    fn pins(&self) -> bool {
        self.entry.covered.is_some()
    }

    /// The instances with the temporaries that they pin.
    fn active(&self) -> Formula {
        self.entry.active.rename(|x| self.rename(x))
    }

    /// The value of level `k`. A floor that is not constant is `floor`, defined in `points`.
    fn value(&self, k: usize, floor: Var, points: &mut Cow<'_, Formula>) -> Result<Affine> {
        let level = Level::get(&self.entry.levels, k);
        let value = level.value.rename(|x| self.rename(x));
        if level.divisor.is_one() {
            return Ok(value);
        }
        if let Some(value) = value.value() {
            return Ok(Affine::constant(value.div_floor(&level.divisor)));
        }
        let level = Level { divisor: level.divisor.clone(), ..Level::new(value) };
        *points = Cow::Owned(points.and(&level.constraints(floor))?);
        Ok(Affine::variable(floor))
    }
}

#[derive(Default)]
struct Outcome {
    /// Pairs that differ first on an ordered level, in the direction of the query. The pairs that
    /// run backwards include an instance with itself.
    signed: Formula,
    /// Pairs that differ first on an unordered level, or on none.
    loose: Formula,
}

/// Two entries whose temporaries, and the floors that a comparison adds, have distinct names.
pub(super) struct Ends<'a> {
    source: End<'a>,
    target: End<'a>,
    /// The floors of level `k` are the temporaries `2k` and `2k + 1` from here.
    floors: u32,
}

impl<'a> Ends<'a> {
    fn new(source: &'a Entry, target: &'a Entry, pairs: &Formula) -> Result<Self> {
        let pinned = |entry: &Entry| {
            if entry.covered.is_some() { above(entry.variables()) } else { Ok(0) }
        };
        let width = pinned(source)?.max(pinned(target)?);
        let first = above(pairs.variables())?.max(width);
        let second = first.checked_add(width).ok_or(TEMPORARIES)?;
        let floors = second.checked_add(width).ok_or(TEMPORARIES)?;
        Ok(Self {
            source: End { entry: source, side: Side::Input, first },
            target: End { entry: target, side: Side::Output, first: second },
            floors,
        })
    }

    fn width(&self) -> usize {
        self.source.entry.levels.len().max(self.target.entry.levels.len())
    }

    /// The distance from source to target on level `k`, and whether it gives no order.
    fn gap(&self, k: usize, points: &mut Cow<'_, Formula>) -> Result<(Affine, bool)> {
        let floor = u32::try_from(k)
            .ok()
            .and_then(|k| k.checked_mul(2)?.checked_add(self.floors)?.checked_add(1))
            .ok_or(TEMPORARIES)?;
        let before = self.source.value(k, Var::Temporary(floor - 1), points)?;
        let after = self.target.value(k, Var::Temporary(floor), points)?;
        let unordered = |end: &End<'_>| Level::get(&end.entry.levels, k).unordered;
        Ok((after - before, unordered(&self.source) || unordered(&self.target)))
    }

    /// The instances of each end that can exclude one of `pairs`. The only entry of a statement
    /// excludes none that are `covered`, and other pairs need a proof of that.
    fn scopes(
        &self,
        entries: [&[Entry]; 2],
        pairs: &Formula,
        covered: bool,
    ) -> Result<Vec<Formula>> {
        let mut scopes = Vec::new();
        for (end, group) in [&self.source, &self.target].into_iter().zip(entries) {
            let alone = !end.pins() && group.len() == 1;
            if alone && covered {
                continue;
            }
            let active = end.active();
            if !alone || !pairs.is_subset(&active)? {
                scopes.push(active);
            }
        }
        Ok(scopes)
    }

    /// Where to compare covered `pairs`, and the pairs that the result still has to meet. With
    /// pinned temporaries, the comparison starts from the instances of the ends.
    fn start<'p>(
        &self,
        entries: [&[Entry]; 2],
        pairs: &'p Formula,
    ) -> Result<(Cow<'p, Formula>, Option<&'p Formula>)> {
        let scopes = self.scopes(entries, pairs, true)?;
        if !self.source.pins() && !self.target.pins() {
            return Ok((clip(pairs, &scopes)?, None));
        }
        let all = Formula::all([]);
        let instances = scopes.iter().try_fold(all, |all, scope| all.and(scope))?;
        Ok((Cow::Owned(instances), Some(pairs)))
    }

    /// The points where both ends agree on the first `depth` levels.
    fn tied(&self, mut points: Cow<'_, Formula>, depth: usize) -> Result<Formula> {
        let mut ties = Vec::with_capacity(depth);
        for k in 0..depth {
            ties.push((self.gap(k, &mut points)?.0, Sign::Zero));
        }
        where_signs(&points, ties)
    }

    /// Divide pairs by the first of `depth` levels where they differ. `sign` is the direction
    /// from source to target to keep on ordered levels.
    fn compare(
        &self,
        mut tied: Cow<'_, Formula>,
        depth: usize,
        sign: Option<Sign>,
    ) -> Result<Outcome> {
        let mut outcome = Outcome::default();
        for k in 0..depth {
            if tied.clauses().is_empty() {
                return Ok(outcome);
            }
            let (gap, unordered) = self.gap(k, &mut tied)?;
            let delta = gap.value().cloned().or_else(|| {
                let [row] = tied.clauses() else { return None };
                row.iter().filter(|a| a.1 == Test::Equal).find_map(|a| gap.at_zero_of(&a.0))
            });
            if let Some(delta) = delta {
                if delta.is_zero() {
                    continue;
                }
                let direction = if delta.is_negative() { Sign::Negative } else { Sign::Positive };
                if unordered {
                    outcome.loose.append(tied.into_owned());
                } else if sign == Some(direction) {
                    outcome.signed.append(tied.into_owned());
                }
                return Ok(outcome);
            }
            if unordered {
                outcome.loose.append(where_signs(&tied, [(gap.clone(), Sign::Nonzero)])?);
            } else if let Some(sign) = sign {
                outcome.signed.append(where_signs(&tied, [(gap.clone(), sign)])?);
            }
            tied = Cow::Owned(where_signs(&tied, [(gap, Sign::Zero)])?);
        }
        let space = &self.source.entry.space;
        if sign == Some(Sign::Negative) && *space == self.target.entry.space {
            outcome.signed.append(tied.and(&same_coordinates(space.arity()))?);
        }
        outcome.loose.append(tied.into_owned());
        Ok(outcome)
    }

    /// Whether some instance of `a` and some instance of `b` agree on the first `depth` levels.
    pub(super) fn can_tie(a: &Entry, b: &Entry, depth: usize) -> Result<bool> {
        let ends = Ends::new(a, b, &Formula::default())?;
        let tied = ends.tied(Cow::Owned(Formula::all([])), depth)?;
        if tied.clauses().is_empty() {
            return Ok(false);
        }
        tied.and(&ends.source.active())?.intersects(&ends.target.active())
    }
}

/// Why a required pair is not in order, and one such pair.
type Failure = (OrderFailure, Assignment);

impl Times {
    /// The entries of one statement.
    /// The instances of a statement, over the coordinates of `side`.
    fn instances(&self, space: &Space, side: Side) -> Cow<'_, Formula> {
        let Some((first, rest)) = self.of(space).split_first() else { return Cow::default() };
        let mut union = Cow::Borrowed(first.domain());
        for entry in rest {
            union.to_mut().union(entry.domain());
        }
        if side == Side::Input { union } else { Cow::Owned(rename(&union, Side::Input, side)) }
    }

    /// Whether every given point of a statement is an instance.
    pub(in crate::schedule) fn covers<'a>(
        &self,
        points: impl Iterator<Item = (&'a Space, &'a Formula)>,
    ) -> Result<bool> {
        let mut visits = Traversal::default();
        for (space, points) in points {
            visits.step()?;
            if !points.is_subset(&self.instances(space, Side::Input))? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// A covered pair that differs first in the direction `sign`, or else one without an order.
    fn misordered(&self, pair: PairView<'_>, sign: Option<Sign>) -> Result<Option<Failure>> {
        let mut visits = Traversal::default();
        let mut loose = Vec::new();
        let groups = [self.of(pair.source), self.of(pair.target)];
        for a in groups[0] {
            for b in groups[1] {
                visits.step()?;
                let ends = Ends::new(a, b, pair.points)?;
                let (tied, pairs) = ends.start(groups, pair.points)?;
                let outcome = ends.compare(tied, ends.width(), sign)?;
                if let Some(point) = sample(&outcome.signed, pairs)? {
                    return Ok(Some((OrderFailure::Reversed, point)));
                }
                if !outcome.loose.clauses().is_empty() {
                    loose.push((outcome.loose, pairs));
                }
            }
        }
        for (found, pairs) in loose {
            if let Some(point) = sample(&found, pairs)? {
                return Ok(Some((OrderFailure::Unordered, point)));
            }
        }
        Ok(None)
    }

    /// One point of `pair` that is not in order, or `None` if they all are.
    pub(in crate::schedule) fn failure(&self, pair: PairView<'_>) -> Result<Option<Failure>> {
        for (space, side) in [(pair.source, Side::Input), (pair.target, Side::Output)] {
            let instances = self.instances(space, side);
            if !pair.points.is_subset(&instances)? {
                let outside = pair.points.minus(&instances)?.sample()?;
                let point = outside.ok_or_else(|| invalid("could not reproduce a missing time"))?;
                return Ok(Some((OrderFailure::MissingClock, point)));
            }
        }
        self.misordered(pair, Some(Sign::Negative))
    }

    /// The witness of a failure of `pair`, with a value for every parameter of these times and
    /// of `names`.
    pub(in crate::schedule) fn report(
        &self,
        pair: PairView<'_>,
        failure: Option<Failure>,
        names: &[Name],
    ) -> Option<OrderWitness> {
        let (reason, point) = failure?;
        let (before, after, mut parameters) = witness(pair.source, pair.target, &point);
        for &name in self.parameters.iter().chain(names) {
            parameters.entry(name).or_default();
        }
        Some(OrderWitness { before, after, parameters, reason })
    }

    /// Whether both ends of every pair have times and each pair is in order.
    pub fn guarantees(&self, required: &Relation) -> Result<bool> {
        Ok(runtime::first(required.pair_views(), |pair| self.failure(pair))?.is_none())
    }

    /// One pair that is not in order. The first failing pair of spaces decides.
    pub fn counterexample(&self, required: &Relation) -> Result<Option<OrderWitness>> {
        runtime::first(required.pair_views(), |pair| {
            Ok(self.report(pair, self.failure(pair)?, required.parameters()))
        })
    }

    /// One pair that has no order in either direction. Both ends must have times and differ.
    pub(in crate::schedule) fn incomparable(
        &self,
        pairs: &Relation,
    ) -> Result<Option<OrderWitness>> {
        runtime::first(pairs.pair_views(), |pair| {
            Ok(self.report(pair, self.misordered(pair, None)?, pairs.parameters()))
        })
    }

    /// The pairs in order. With `depth`, only that many levels count, including branches. An
    /// instance without a time is in no pair.
    pub fn ordered(&self, pairs: &Relation, depth: Option<usize>) -> Result<Relation> {
        let mut visits = Traversal::default();
        pairs.select_pairs(&self.parameters, |source, target, points| {
            let mut ordered = Formula::default();
            let groups = [self.of(source), self.of(target)];
            for a in groups[0] {
                for b in groups[1] {
                    visits.step()?;
                    let ends = Ends::new(a, b, points)?;
                    let tied = clip(points, &ends.scopes(groups, points, false)?)?;
                    let depth = depth.unwrap_or(usize::MAX).min(ends.width());
                    let forwards = ends.compare(tied, depth, Some(Sign::Positive))?.signed;
                    let added = |x: &Var| matches!(x, Var::Temporary(i) if *i >= ends.source.first);
                    let added: Vec<_> = forwards.names().into_iter().filter(added).collect();
                    ordered.append(forwards.project(added)?);
                }
            }
            Ok((!ordered.clauses().is_empty()).then_some(ordered))
        })
    }

    /// Check the required rules, whose pairs must lie in the instances of these times. The
    /// first pair out of order is an [`Error::Violation`](crate::Error::Violation).
    pub(in crate::schedule) fn check(&self, rules: &[Rule]) -> Result<()> {
        let violation = runtime::first(rules.iter(), |rule| {
            if rule.kind != Kind::Before {
                return Ok(None);
            }
            runtime::first(rule.pairs().pair_views(), |pair| {
                let found = self.misordered(pair, Some(Sign::Negative))?;
                Ok(found.map(|(reason, point)| {
                    let witness = rule.witness(pair.source, pair.target, &point);
                    witness.violation(reason == OrderFailure::Unordered)
                }))
            })
        })?;
        violation.map_or(Ok(()), Err)
    }

    /// A required pair of two entries below `path` that ties before `depth` and whose distance on
    /// one of `levels` has the sign that is `wanted` there. `wanted` reads whether the level is
    /// unordered.
    fn find_tied(
        &self,
        rules: &[Rule],
        path: &[usize],
        depth: usize,
        levels: Range<usize>,
        wanted: impl Fn(bool) -> Sign,
    ) -> Result<Option<DependenceWitness>> {
        let mut visits = Traversal::default();
        for rule in required(rules) {
            for pair in rule.pairs().pair_views() {
                let groups = [self.of(pair.source), self.of(pair.target)];
                let below = |e: &&Entry| e.path().starts_with(path);
                for a in groups[0].iter().filter(below) {
                    for b in groups[1].iter().filter(below) {
                        visits.step()?;
                        let ends = Ends::new(a, b, pair.points)?;
                        let (points, pairs) = ends.start(groups, pair.points)?;
                        let tied = ends.tied(points, depth)?;
                        if tied.clauses().is_empty() {
                            continue;
                        }
                        for level in levels.clone() {
                            let mut points = Cow::Borrowed(&tied);
                            let (gap, unordered) = ends.gap(level, &mut points)?;
                            let found = where_signs(&points, [(gap, wanted(unordered))])?;
                            if let Some(point) = sample(&found, pairs)? {
                                return Ok(Some(rule.witness(pair.source, pair.target, &point)));
                            }
                        }
                    }
                }
            }
        }
        Ok(None)
    }

    /// Whether every order of `levels` in the entries below `path` satisfies the rules. These
    /// times must satisfy them, so no pair fails on the first level.
    pub(in crate::schedule) fn permutable(
        &self,
        rules: &[Rule],
        path: &[usize],
        levels: Range<usize>,
    ) -> Result<bool> {
        let wrong = |unordered| if unordered { Sign::Nonzero } else { Sign::Negative };
        let later = levels.start + 1..levels.end;
        Ok(self.find_tied(rules, path, levels.start, later, wrong)?.is_none())
    }

    /// A required pair of two entries below `path` that ties before `level` and advances on it.
    pub(in crate::schedule) fn carried(
        &self,
        rules: &[Rule],
        path: &[usize],
        level: usize,
    ) -> Result<Option<DependenceWitness>> {
        self.find_tied(rules, path, level, level..level + 1, |_| Sign::Positive)
    }
}
