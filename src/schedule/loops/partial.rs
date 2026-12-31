//! The checked schedule: times of a problem, with notes on groups of their levels.
//! A group is the run of levels after the last branch of a path, up to the next
//! branch or the tail.
mod band;
mod edit;
mod transform;

pub(in crate::schedule) use band::{Fragment, functions, is_quotient};
pub use edit::{Edit, Rewrite};

use super::{Entry, Level, Times, check_levels};
use crate::algebra::Space;
use crate::schedule::{CheckedPlan, Clock, DependenceWitness, Plan, Problem, explain, inside};
use crate::solver::Formula;
use crate::{Affine, Error, Int, Name, Point, Relation, Result, Set, Values, invalid};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::ops::Range;

/// Names and claims for groups of levels, and the order of ties in one execution.
#[derive(Clone, Debug, Default, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Notes {
    /// Each statement once. It breaks ties in one execution. Empty means domain order.
    pub order: Vec<Name>,
    pub bands: Vec<Band>,
    pub marks: Vec<Mark>,
    pub anchors: Vec<Anchor>,
}

/// Consecutive levels of the group at `path`.
///
/// A flag that is set on input is a claim, and [`Schedule::new`] proves it. A [`Schedule`]
/// stores no flags: [`Schedule::bands`] proves the best ones.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Band {
    pub path: Vec<usize>,
    pub levels: Range<usize>,
    /// Every order of these levels satisfies the rules.
    #[serde(default, skip_serializing)]
    pub permutable: bool,
    /// Per level: no required pair that ties on the levels before it advances on it.
    #[serde(default, skip_serializing)]
    pub coincident: Vec<bool>,
}

impl Band {
    fn new(path: Vec<usize>, levels: Range<usize>) -> Self {
        Self { path, levels, ..Self::default() }
    }
}

/// A name for the levels from `depth` on in the group at `path`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Mark {
    pub path: Vec<usize>,
    pub depth: usize,
    pub name: String,
    /// Whether it moves with the level at `depth`. Otherwise it stays in front of the group if it
    /// starts there.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub moves: bool,
}

/// The levels before `depth` may not move for the instances of `prefix`.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Anchor {
    pub path: Vec<usize>,
    pub depth: usize,
    /// Requests to a code generator. With any, the groups at and above `path` reject edits.
    pub options: Vec<String>,
    /// Each instance with its first `depth` levels.
    pub prefix: Relation,
}

impl Entry {
    /// The group below the first `depth` branches.
    fn group(&self, depth: usize) -> Range<usize> {
        let start = depth.checked_sub(1).map_or(0, |last| self.branches[last] + 1);
        start..self.branches.get(depth).copied().unwrap_or(self.tail)
    }

    fn is_vacant(&self) -> bool {
        self.active.clauses().is_empty()
    }

    /// An entry without instances on the path of `shape`, with zeros for its other levels.
    fn vacant(space: &Space, shape: Option<&Self>) -> Self {
        let (levels, branches, tail) = shape.map_or_else(Default::default, |shape| {
            let mut levels = vec![Level::constant(0); shape.levels.len()];
            shape.branches.iter().for_each(|&at| levels[at] = shape.levels[at].clone());
            (levels, shape.branches.clone(), shape.tail)
        });
        let (space, active) = (space.clone(), Formula::default());
        Self { space, active, covered: None, levels, branches, tail }
    }

    /// Whether the coordinates follow the first level of the tail.
    fn is_spelled(&self) -> bool {
        let tail = self.levels.iter().skip(self.tail + 1).take(self.space.arity());
        tail.cloned().eq((0..self.space.arity()).map(Level::coordinate))
    }

    /// The positions of the unordered levels.
    pub(in crate::schedule) fn unordered(&self) -> Vec<usize> {
        let levels = self.levels.iter().enumerate();
        levels.filter(|(_, level)| level.unordered).map(|(at, _)| at).collect()
    }

    /// Replace pinned temporaries by levels that read only the coordinates, where they exist.
    fn explicit(&mut self) -> Result<()> {
        if self.covered.is_some() {
            let (branches, tail) = (self.branches.clone(), self.tail);
            *self = Self::from_map(&self.map()?, &self.unordered(), branches, tail)?;
        }
        Ok(())
    }
}

/// The levels that all `entries` below `path` have in its group.
fn group<'e>(entries: impl IntoIterator<Item = &'e Entry>, path: &[usize]) -> Result<Range<usize>> {
    let below = entries.into_iter().filter(|entry| entry.path().starts_with(path));
    let mut groups = below.map(|entry| entry.group(path.len()));
    let first = groups.next().ok_or_else(|| invalid("unknown schedule path"))?;
    groups.try_fold(first, |all, group| {
        if group.start != all.start {
            return Err(invalid("a group needs one first level"));
        }
        Ok(all.start..all.end.min(group.end))
    })
}

impl Times {
    /// The entries that have instances.
    pub(in crate::schedule) fn occupied(&self) -> impl Iterator<Item = &Entry> {
        self.entries().filter(|entry| !entry.is_vacant())
    }

    /// The start of all tails, if it is one position with constants that tell statements apart.
    fn ranked_tail(&self) -> Option<usize> {
        let tail = self.occupied().next()?.tail;
        let mut statements = BTreeMap::new();
        let ranked = self.occupied().all(|entry| {
            let rank = entry.levels.get(tail).and_then(Level::affine).and_then(Affine::value);
            let known = rank.map(|rank| *statements.entry(rank).or_insert(&entry.space));
            entry.tail == tail && known == Some(&entry.space)
        });
        ranked.then_some(tail)
    }

    /// Whether the levels have no tail and leave no two instances tied.
    fn is_total(&self, domain: &Set) -> Result<bool> {
        let plain = self.occupied().all(|entry| entry.tail == entry.levels.len());
        Ok(plain && self.width() > 0 && self.map(domain)?.is_injective()?)
    }

    /// Check that these are times for exactly the instances of `domain`. A statement without
    /// instances keeps or gets an entry.
    fn cover(&mut self, domain: &Set) -> Result<()> {
        let instances: Set = self.entries().map(Entry::active).collect();
        if !instances.is_equal(domain)? {
            return Err(invalid("expected a time for exactly the instances of the domain"));
        }
        let shape = self.entries().next().cloned();
        self.entries.retain(|e| domain.points_in(&e.space).is_some());
        let missing =
            domain.spaces().filter(|s| self.of(s).is_empty()).cloned().collect::<Vec<_>>();
        self.entries.extend(missing.iter().map(|space| Entry::vacant(space, shape.as_ref())));
        self.entries.sort_by(|a, b| a.space.cmp(&b.space));
        Ok(())
    }
}

/// Levels for every instance of a problem, proved against its rules.
///
/// ```
/// use icosa::{Edit, Problem, Solver};
/// let problem: Problem = "domain = { A[i] : 0 <= i < 4 }
///     next = { A[i] -> A[i+1] }".parse()?;
/// let schedule = problem.solve(&Solver::default())?;
/// let tiled = schedule.edit(&[Edit::Tile { path: vec![], sizes: vec![2] }])?;
/// assert!(tiled.guarantees(&"{ A[0] -> A[3] }".parse()?)?);
/// # Ok::<(), icosa::Error>(())
/// ```
#[derive(Clone, Debug, PartialEq)]
pub struct Schedule {
    problem: Problem,
    times: Times,
    notes: Notes,
    clock: Option<Clock>,
    /// The levels have no tail and leave no two instances tied. This is proved.
    total: bool,
}

impl Problem {
    /// Check the clock symbolically for every parameter valuation.
    pub fn check_clock(&self, clock: Clock) -> Result<Schedule> {
        let order: Vec<_> = clock.order.iter().map(|&(name, _)| name).collect();
        let times = clock.times(self, &self.ranks(&order)?)?;
        let bands = vec![Band::new(Vec::new(), 0..1)];
        let notes = Notes { order, bands, ..Notes::default() };
        let schedule = Schedule::checked(self.clone(), times, notes, false)?;
        Ok(Schedule { clock: Some(clock), ..schedule })
    }
}

impl Schedule {
    /// Check that the entries partition the domain and that every required rule, anchor and
    /// claim of a band holds. A required pair out of order is an [`Error::Violation`]. A band
    /// without instances below its path goes.
    pub fn new(problem: Problem, mut times: Times, notes: Notes) -> Result<Self> {
        times.entries.iter_mut().try_for_each(Entry::explicit)?;
        times.cover(problem.domain())?;
        let total = times.is_total(problem.domain())?;
        Self::checked(problem, times, notes, total)
    }

    /// Like [`Self::new`] for times that partition the domain by construction. `total` says that
    /// they have no tail and leave no two instances tied.
    pub(in crate::schedule) fn checked(
        problem: Problem,
        times: Times,
        mut notes: Notes,
        total: bool,
    ) -> Result<Self> {
        if times.entries().any(|entry| entry.branches.len() > 128) {
            return Err(Error::Unsupported("schedule nesting exceeds 128 branches"));
        }
        if !notes.order.is_empty() {
            problem.ranks(&notes.order)?;
        }
        if notes.marks.iter().any(|mark| mark.name.is_empty()) {
            return Err(invalid("empty schedule mark"));
        }
        times.check(problem.rules())?;
        let claims = std::mem::take(&mut notes.bands);
        let mut schedule = Self { problem, times, notes, clock: None, total };
        for anchor in &schedule.notes.anchors {
            if !anchor.prefix.is_subset(&schedule.prefix(anchor.depth)?)? {
                return Err(invalid("the levels before an anchor moved"));
            }
        }
        for claim in claims {
            let below = |entry: &Entry| entry.path().starts_with(&claim.path);
            if schedule.times.occupied().any(below) {
                schedule.prove(&claim)?;
                schedule.notes.bands.push(Band::new(claim.path, claim.levels));
            } else if !claim.path.is_empty() && !schedule.times.entries().any(below) {
                return Err(invalid("unknown schedule path"));
            }
        }
        Ok(schedule)
    }

    fn prove(&self, band: &Band) -> Result<()> {
        let Band { path, levels, permutable, coincident } = band;
        let group = group(self.times.occupied(), path)?;
        if levels.is_empty() || levels.start < group.start || group.end < levels.end {
            return Err(invalid("a band needs levels of one group"));
        }
        if *permutable && !self.permutable(band)? {
            return Err(invalid("a band contains levels that cannot be exchanged"));
        }
        if !coincident.is_empty() && coincident.len() != levels.len() {
            return Err(invalid("a band needs one coincident flag for each level"));
        }
        for (level, _) in levels.clone().zip(coincident).filter(|(_, claimed)| **claimed) {
            if self.times.carried(self.problem.rules(), path, level)?.is_some() {
                return Err(invalid("a coincident level of a band carries a required pair"));
            }
        }
        Ok(())
    }

    /// Check an injective map from every instance to one anonymous tuple. Coordinates compare
    /// in lexicographic order and form one band. A coordinate can be any function of the
    /// instance, but only affine and floor levels become loops.
    pub fn from_map(problem: Problem, map: &Relation) -> Result<Self> {
        let width = map.pair_views().next().map_or(0, |pair| pair.target.arity());
        let anonymous = Space::tuple(Name::ANONYMOUS, width)?;
        if map.pair_views().any(|pair| width == 0 || *pair.target != anonymous) {
            return Err(invalid("expected one nonempty anonymous timestamp tuple"));
        }
        if !map.is_injective()? {
            return Err(invalid("expected a unique timestamp for every instance"));
        }
        let parts = map.by_space().filter(|(.., part)| part.piece_count() > 0);
        let entries = parts.map(|(.., part)| Entry::from_map(&part, &[], Vec::new(), width));
        let times = Times::new(entries.collect::<Result<Vec<_>>>()?)?;
        let mut times = times.declare(map.parameters());
        times.cover(problem.domain())?;
        let total = times.width() > 0;
        let bands = vec![Band::new(Vec::new(), 0..width)];
        Self::checked(problem, times, Notes { bands, ..Notes::default() }, total)
    }

    pub fn problem(&self) -> &Problem {
        &self.problem
    }

    pub fn times(&self) -> &Times {
        &self.times
    }

    pub fn notes(&self) -> &Notes {
        &self.notes
    }

    /// The shared clock that these times come from. `None` for other times and after an edit.
    pub fn clock(&self) -> Option<Clock> {
        self.clock.clone()
    }

    /// Check the required rules of another problem on the same domain.
    pub fn check(&self, problem: &Problem) -> Result<()> {
        if !self.problem.domain().is_equal(problem.domain())? {
            return Err(invalid("schedule does not cover the problem domain"));
        }
        self.times.check(problem.rules())
    }

    /// Whether every pair runs in order in each execution that these times allow. A pair
    /// outside the domain is [`Error::Invalid`].
    pub fn guarantees(&self, pairs: &Relation) -> Result<bool> {
        let pairs = inside(self.problem.domain(), pairs, "order query outside domain")?;
        self.times.guarantees(&pairs)
    }

    /// The strict partial order with all transitive pairs. With `depth`, only the first levels
    /// count, including branches. Use [`Self::serial`] first for the order of one execution.
    pub fn order(&self, depth: Option<usize>) -> Result<Relation> {
        if depth.is_some_and(|depth| depth > self.times.width()) {
            return Err(invalid("missing schedule level"));
        }
        let domain = self.problem.domain();
        self.times.ordered(&domain.product(domain)?, depth)
    }

    /// The injective map from each instance to its levels in [`Self::serial`].
    pub fn map(&self) -> Result<Relation> {
        self.serial().times.map(self.problem.domain())
    }

    /// Each instance with its first `depth` levels.
    fn prefix(&self, depth: usize) -> Result<Relation> {
        if depth > self.times.width() {
            return Err(invalid("missing schedule level"));
        }
        self.times.prefix(self.problem.domain(), depth)
    }

    /// One execution that these times allow. Every level stays and is ordered, and no branch
    /// is left. Levels at the end break the remaining ties by [`Notes::order`], then by
    /// coordinates.
    #[must_use]
    pub fn serial(&self) -> Self {
        let Self { problem, mut times, mut notes, total, .. } = self.clone();
        if times.entries().any(|entry| !entry.branches.is_empty()) {
            notes.bands.clear();
            notes.marks.clear();
        }
        let (width, rank) = (times.width(), times.ranked_tail());
        let untied = total || rank.is_some() && times.occupied().all(Entry::is_spelled);
        let order: BTreeMap<_, _> = notes.order.iter().copied().zip(0..).collect();
        let ranks = if order.is_empty() { &problem.0.ids } else { &order };
        for entry in &mut times.entries {
            entry.branches.clear();
            entry.levels.iter_mut().for_each(|level| level.unordered = false);
            entry.levels.resize(width, Level::constant(0));
            entry.tail = rank.unwrap_or(width);
            if entry.is_vacant() {
                entry.levels.fill(Level::constant(0));
            } else if !untied {
                if rank.is_none() {
                    entry.levels.push(Level::constant(ranks[&entry.space.name()]));
                }
                entry.levels.extend((0..entry.space.arity()).map(Level::coordinate));
            }
        }
        let width = times.width();
        for entry in &mut times.entries {
            entry.levels.resize(width, Level::constant(0));
        }
        Self { problem, times, notes, clock: None, total }
    }

    fn permutable(&self, Band { path, levels, .. }: &Band) -> Result<bool> {
        let rules = self.problem.rules();
        Ok(levels.len() < 2 || self.times.permutable(rules, path, levels.clone())?)
    }

    /// Change the levels of each statement in [`Self::serial`] and check the result against the
    /// required rules. All statements need the same number of levels, and statements that can tie
    /// before a level agree whether it is unordered.
    ///
    /// The result has no tail, one band over all levels, and no marks or anchors. So levels that
    /// an [`Anchor`] fixes can move, unlike in [`Self::edit`].
    ///
    /// ```
    /// use icosa::{Problem, Solver};
    /// let problem: Problem = "domain = { A[i,j] : 0 <= i,j < 4 }".parse()?;
    /// let schedule = problem.solve(&Solver::default())?;
    /// let swapped = schedule.relevel(|_, levels| levels.swap(0, 1))?;
    /// assert!(swapped.guarantees(&"{ A[1,0] -> A[0,1] }".parse()?)?);
    /// # Ok::<(), icosa::Error>(())
    /// ```
    pub fn relevel(&self, change: impl Fn(&Space, &mut Vec<Level>)) -> Result<Self> {
        let Self { problem, mut times, notes, .. } = self.serial();
        for entry in &mut times.entries {
            change(&entry.space, &mut entry.levels);
            check_levels(&entry.space, &entry.levels, entry.covered.is_some())?;
            entry.tail = entry.levels.len();
        }
        let width = times.width();
        if times.entries().any(|entry| entry.levels.len() != width) {
            return Err(invalid("statements need the same number of levels"));
        }
        times.check_kinds()?;
        let bands = vec![Band::new(Vec::new(), 0..width)];
        let notes = Notes { order: notes.order, bands, ..Notes::default() };
        let schedule = Self::checked(problem, times, notes, false)?;
        let total = schedule.times.is_total(schedule.problem.domain())?;
        Ok(Self { total, ..schedule })
    }

    /// Every band with the strongest flags that hold.
    pub fn bands(&self) -> Result<Vec<Band>> {
        let rules = self.problem.rules();
        let prove = |band: &Band| {
            let carried = |level| self.times.carried(rules, &band.path, level);
            let coincident = band.levels.clone().map(|level| Ok(carried(level)?.is_none()));
            let coincident = coincident.collect::<Result<_>>()?;
            Ok(Band { permutable: self.permutable(band)?, coincident, ..band.clone() })
        };
        self.notes.bands.iter().map(prove).collect()
    }

    /// Whether no required pair that ties on the levels before `level` advances on it.
    pub fn is_parallel(&self, level: usize) -> Result<bool> {
        let carried = self.carried_dependence(level)?;
        if let Some(witness) = &carried {
            explain::record_carried(level, || witness.clone());
        }
        Ok(carried.is_none())
    }

    /// One required pair that ties on the levels before `level` and advances on it.
    /// `None` exactly when [`Self::is_parallel`] holds. A level of a tail is [`Error::Invalid`].
    pub fn carried_dependence(&self, level: usize) -> Result<Option<DependenceWitness>> {
        if self.times.entries().all(|entry| level >= entry.tail) {
            return Err(invalid("missing schedule level"));
        }
        self.times.carried(self.problem.rules(), &[], level)
    }

    /// The instances whose first level lies in an anonymous one-dimensional set. Without a
    /// level before the tail, all instances run at time zero.
    pub fn instances_at(&self, times: &Set) -> Result<Set> {
        let key = Space::tuple(Name::ANONYMOUS, 1)?;
        if times.spaces().any(|space| *space != key) {
            return Err(invalid("expected an anonymous one-dimensional time set"));
        }
        let mut untied = self.times.clone();
        for entry in &mut untied.entries {
            entry.levels.truncate(entry.tail);
        }
        untied.prefix(self.problem.domain(), 1)?.restrict_range(times)?.domain()
    }

    /// Materialize just the selected outer times, in the order of [`Self::serial`].
    pub fn plan_at(&self, times: &Set, parameters: &Values, limit: usize) -> Result<Plan> {
        self.plan(self.instances_at(times)?.points(parameters, limit)?, parameters)
    }

    /// Materialize all instances and check the concrete execution again.
    pub fn instantiate(&self, parameters: &Values, limit: usize) -> Result<CheckedPlan> {
        let points = self.problem.domain().points(parameters, limit)?;
        self.problem.check_plan(self.plan(points, parameters)?, parameters, limit)
    }

    fn plan(&self, points: Vec<Point>, parameters: &Values) -> Result<Plan> {
        let serial = self.serial();
        // The first coordinate of a key is its step. A tail has no steps.
        let stepless = serial.times.entries().all(|entry| entry.tail == 0);
        let mut keyed = Vec::with_capacity(points.len());
        for point in points {
            let mut entries = serial.times.of(&point.space).iter();
            let time = entries.find_map(|entry| entry.at(&point, parameters).transpose());
            let mut time = time.ok_or_else(|| invalid(format!("no time for {point}")))??;
            if stepless {
                time.insert(0, Int::ZERO);
            }
            keyed.push((time, 0, point));
        }
        Ok(Plan::timed(keyed))
    }
}
