//! Every instance has one list of levels. The first level where two lists differ orders
//! their instances, or leaves them unordered.
mod clock;
mod emit;
mod order;
mod partial;
mod program;
mod shape;
mod tiles;
use crate::algebra::{EndpointPair, Side, Space, aligned, bind, coordinates};
use crate::name::{Assignment, Var};
use crate::runtime::Traversal;
use crate::solver::{Atom, Formula, check_size};
use crate::{Affine, Error, Int, Name, Point, Relation, Result, Set, Values, invalid};
pub use clock::Clock;
pub(super) use clock::dot;
pub use emit::rust;
use num_integer::Integer;
use num_traits::{One, ToPrimitive};
pub use partial::{Anchor, Band, Edit, Mark, Notes, Rewrite, Schedule};
pub use program::{Callbacks, Indices, Kernel, LoopIndex, LoopNode, LoopRange, outline};
pub use shape::{Form, Loops, Need, Shape};
use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::slice;

/// The value `floor(value / divisor)` of an instance. Instances with different values stay
/// unordered if `unordered` is set.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Level {
    /// Reads the coordinates of the statement and parameters.
    pub value: Affine,
    /// Positive.
    pub divisor: Int,
    pub unordered: bool,
}

impl Level {
    pub(in crate::schedule) fn constant(value: impl Into<Int>) -> Self {
        Self::new(Affine::constant(value))
    }

    pub(in crate::schedule) fn coordinate(axis: usize) -> Self {
        Self::new(Affine::variable(Side::Input.var(axis)))
    }

    /// An ordered level without a division.
    pub(in crate::schedule) fn new(value: Affine) -> Self {
        Self { value, divisor: Int::ONE, unordered: false }
    }

    /// An absent level is an ordered zero.
    fn get(levels: &[Self], index: usize) -> &Self {
        static ZERO: std::sync::LazyLock<Level> =
            std::sync::LazyLock::new(|| Level::new(Affine::default()));
        levels.get(index).unwrap_or(&ZERO)
    }

    /// The value as an affine form, if the level divides by one.
    pub(in crate::schedule) fn affine(&self) -> Option<&Affine> {
        self.divisor.is_one().then_some(&self.value)
    }

    /// The child that a branch level selects.
    fn child(&self) -> Option<usize> {
        self.affine()?.value()?.to_usize()
    }

    /// Define `target` as the value of this level.
    fn constraints(&self, target: Var) -> Formula {
        let r = self.value.clone() - Affine::variable(target) * self.divisor.clone();
        if self.divisor.is_one() {
            return Formula::all([Atom::eq(r)]);
        }
        Formula::all(Atom::remainder_bounds(r, self.divisor.clone()))
    }

    /// This level with the value of `definition` in place of `x`. `None` if the result is not
    /// one floor of an affine form.
    fn substitute(&self, x: Var, definition: &Self) -> Option<Self> {
        let Some((a, rest)) = self.value.split_term(x) else { return Some(self.clone()) };
        let Self { value, divisor, .. } = definition;
        if divisor.is_one() {
            return Some(Self { value: rest + value.clone() * a, ..self.clone() });
        }
        // An integer moves into a floor, and the divisors of nested floors multiply.
        let numerator = if a.is_one() {
            value.clone()
        } else if a == -Int::ONE {
            Affine::constant(divisor.clone() - 1) - value.clone()
        } else {
            return None;
        };
        Some(Self {
            value: rest * divisor.clone() + numerator,
            divisor: self.divisor.clone() * divisor,
            unordered: self.unordered,
        })
    }
}

/// Check that `levels` read only parameters, the coordinates of `space` and, if `pinned`,
/// temporaries that the active points define.
fn check_levels(space: &Space, levels: &[Level], pinned: bool) -> Result<()> {
    let known = |x| match x {
        Var::Input(i) => usize::from(i) < space.arity(),
        Var::Parameter(_) => true,
        Var::Temporary(_) => pinned,
        Var::Output(_) | Var::Local(_) => false,
    };
    if !levels.iter().flat_map(|level| level.value.variables()).all(known) {
        return Err(invalid("a level reads only the coordinates of its statement"));
    }
    if levels.iter().any(|level| level.divisor < Int::ONE) {
        return Err(invalid("a level needs a positive divisor"));
    }
    Ok(())
}

const TEMPORARIES: Error = Error::Unsupported("schedule needs too many temporaries");

/// The first index above every temporary of `vars`.
fn above(vars: impl Iterator<Item = Var>) -> Result<u32> {
    let last = vars.filter_map(|x| if let Var::Temporary(i) = x { Some(i) } else { None }).max();
    last.map_or(Ok(0), |i| i.checked_add(1).ok_or(TEMPORARIES))
}

/// Whether a clause without existentials and temporaries holds at `values`.
fn holds(row: &[Atom], values: &Assignment) -> Result<bool> {
    for Atom(form, test) in row {
        if !test.holds(&form.evaluate_at(values)?) {
            return Ok(false);
        }
    }
    Ok(true)
}

/// One occurrence of a statement: some of its instances and their levels.
///
/// Only an entry from a map can have temporaries. Its guard gives each of them at most one
/// value per instance.
#[derive(Clone, Debug, PartialEq)]
pub struct Entry {
    space: Space,
    /// Can pin temporaries that the levels read.
    active: Formula,
    /// The instances, if `active` has temporaries.
    covered: Option<Formula>,
    levels: Vec<Level>,
    /// Ascending positions of nonnegative constants before the tail. Their values spell the
    /// path.
    branches: Vec<usize>,
    /// Position of the first level that only breaks ties.
    tail: usize,
}

impl Entry {
    /// The points of `space` in `active`, with their levels. Every level from `tail` on only
    /// breaks ties. `branches` lists the positions of constants that select a child.
    ///
    /// [`Error::Invalid`] if a level reads anything but the coordinates of `space` and
    /// parameters, if a divisor is not positive, or if a position does not fit.
    pub fn new(
        space: Space,
        active: &Set,
        levels: Vec<Level>,
        branches: Vec<usize>,
        tail: usize,
    ) -> Result<Self> {
        if space == Space::PARAMETERS {
            return Err(invalid("a parameter context has no instances"));
        }
        check_levels(&space, &levels, false)?;
        let active = active.points_in(&space).cloned().unwrap_or_default();
        Self { space, active, covered: None, levels, branches, tail }.positioned()
    }

    /// The times of `map`, one level per output. An output without one unit definition for the
    /// whole map becomes a temporary. [`Error::Invalid`] if an instance has several times.
    pub(in crate::schedule) fn pinned(space: Space, map: &Formula, arity: usize) -> Result<Self> {
        check_size(arity, arity)?;
        let clock = EndpointPair::single_valued(map, arity)?
            .ok_or_else(|| invalid("multiple times for a scheduled instance"))?;
        let (guard, values) = clock.expressions();
        let mut read = values.iter().flat_map(Affine::variables);
        let pins = read.any(|x| matches!(x, Var::Temporary(_)));
        Ok(Self {
            space,
            active: guard.clone(),
            covered: pins.then(|| clock.source().clone()),
            levels: values.iter().cloned().map(Level::new).collect(),
            branches: Vec::new(),
            tail: arity,
        })
    }

    /// Check that the branches ascend before the tail and that each selects a child.
    fn positioned(self) -> Result<Self> {
        let valid = self.tail <= self.levels.len()
            && self.branches.is_sorted_by(|a, b| a < b)
            && self.branches.last().is_none_or(|&last| last < self.tail)
            && self.branches.iter().all(|&at| self.levels[at].child().is_some());
        if valid { Ok(self) } else { Err(invalid("a branch or tail position does not fit")) }
    }

    pub fn space(&self) -> &Space {
        &self.space
    }

    /// The instances of this occurrence.
    pub fn active(&self) -> Set {
        Set::derived(BTreeMap::from([(self.space.clone(), self.domain().clone())]), &[])
    }

    pub fn levels(&self) -> &[Level] {
        &self.levels
    }

    /// The ascending positions of the branch levels.
    pub fn branches(&self) -> &[usize] {
        &self.branches
    }

    /// The position of the first level that only breaks ties.
    pub fn tail(&self) -> usize {
        self.tail
    }

    /// The child that each branch selects, from the root.
    pub fn path(&self) -> Vec<usize> {
        self.branches.iter().filter_map(|&at| self.levels[at].child()).collect()
    }

    /// The instances with the temporaries that they pin.
    pub(in crate::schedule) fn guard(&self) -> &Formula {
        &self.active
    }

    /// The instances over the input coordinates.
    pub(in crate::schedule) fn domain(&self) -> &Formula {
        self.covered.as_ref().unwrap_or(&self.active)
    }

    fn variables(&self) -> impl Iterator<Item = Var> {
        self.active.variables().chain(self.levels.iter().flat_map(|level| level.value.variables()))
    }

    /// The map to the values of the first `depth` levels. An absent level is zero.
    pub fn prefix(&self, depth: usize) -> Result<Relation> {
        let target = Space::tuple(Name::ANONYMOUS, depth)?;
        let mut times = self.active.clone();
        for k in 0..depth {
            let value = Level::get(&self.levels, k).constraints(Side::Output.var(k));
            times = times.and(&value)?;
        }
        if self.covered.is_some() {
            let pinned = times.names().into_iter().filter(|x| matches!(x, Var::Temporary(_)));
            times = times.project(pinned)?;
        }
        Ok(Relation::derived(BTreeMap::from([((self.space.clone(), target), times)]), &[]))
    }

    /// The map to the values of all levels. Pinned temporaries become existentials.
    pub fn map(&self) -> Result<Relation> {
        self.prefix(self.levels.len())
    }

    /// The values of the levels at `point`, or `None` if it is not an instance of this entry.
    pub(in crate::schedule) fn at(
        &self,
        point: &Point,
        parameters: &Values,
    ) -> Result<Option<Vec<Int>>> {
        if point.space != self.space || point.coordinates.len() != self.space.arity() {
            return Ok(None);
        }
        let mut values: Assignment =
            parameters.iter().map(|(&name, v)| (Var::Parameter(name), v.clone())).collect();
        let axes = Side::Input.vars(point.coordinates.len());
        values.extend(axes.zip(point.coordinates.iter().cloned()));
        if self.active.variables().any(|x| matches!(x, Var::Local(_) | Var::Temporary(_))) {
            let fixed = Formula::all(coordinates(point, Side::Input));
            let Some(found) = bind(&self.active, parameters)?.and(&fixed)?.sample()? else {
                return Ok(None);
            };
            values.extend(found.into_iter().filter(|(x, _)| matches!(x, Var::Temporary(_))));
        } else {
            let mut inside = false;
            for row in self.active.clauses() {
                inside = inside || holds(row, &values)?;
            }
            if !inside {
                return Ok(None);
            }
        }
        let value = |level: &Level| Ok(level.value.evaluate_at(&values)?.div_floor(&level.divisor));
        self.levels.iter().map(value).collect::<Result<_>>().map(Some)
    }

    /// This occurrence without the instances outside `points`, a set over the input coordinates.
    pub(super) fn restrict(self, points: &Formula) -> Result<Self> {
        let clip = |all: &Formula| order::clip(all, slice::from_ref(points)).map(Cow::into_owned);
        let (active, covered) = (clip(&self.active)?, self.covered.as_ref().map(clip).transpose()?);
        Ok(Self { active, covered, ..self })
    }

    /// Put `levels` before position `at`, which is at most the tail. Later branches and the
    /// tail move with their levels.
    pub(in crate::schedule) fn insert(
        &mut self,
        at: usize,
        levels: impl IntoIterator<Item = Level>,
    ) {
        let width = self.levels.len();
        self.levels.splice(at..at, levels);
        let added = self.levels.len() - width;
        for branch in self.branches.iter_mut().filter(|branch| **branch >= at) {
            *branch += added;
        }
        self.tail += added;
    }

    /// Select `child` after the first `depth` levels that are not branches, inside the
    /// branches that follow them.
    fn branch(&mut self, depth: usize, child: usize, unordered: bool) -> Result<()> {
        let mut free = (0..=self.tail).filter(|at| self.branches.binary_search(at).is_err());
        let at = free.nth(depth).ok_or_else(|| invalid("missing schedule prefix"))?;
        self.insert(at, [Level { unordered, ..Level::new(Affine::constant(child)) }]);
        let index = self.branches.partition_point(|&branch| branch < at);
        self.branches.insert(index, at);
        Ok(())
    }

    /// Whether level `at` leaves its differences unordered, and whether it is a branch.
    fn kind(&self, at: usize) -> (bool, bool) {
        (Level::get(&self.levels, at).unordered, self.branches.binary_search(&at).is_ok())
    }

    /// The first level whose kind differs. An absent level is an ordered zero that fits both
    /// before and in a tail.
    fn conflict(&self, other: &Self) -> Option<usize> {
        let (n, m) = (self.levels.len(), other.levels.len());
        (0..n.max(m)).find(|&at| {
            self.kind(at) != other.kind(at)
                || at < n.min(m) && (self.tail <= at) != (other.tail <= at)
        })
    }
}

/// A strict partial order on instances. The first level where two instances differ orders
/// them, unless it is unordered.
///
/// Each instance has one list of levels. Two entries that can tie on all earlier levels agree
/// on the kind of the next one: both or neither are unordered, a branch or in the tail. So the
/// order is transitive. For `a < b < c`, take the first level where one of the two pairs
/// differs. No pair of the three differs earlier, and `a < c` there.
#[derive(Clone, Debug, PartialEq)]
pub struct Times {
    entries: Vec<Entry>,
    parameters: Vec<Name>,
}

/// Separate groups of statements after `depth` coordinates of the clock. Instances of
/// different children that tie there run child by child, or in any order if `unordered` is set.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Fork {
    pub depth: usize,
    pub unordered: bool,
    pub children: Vec<Vec<Name>>,
}

impl Times {
    /// One entry per statement, for all its instances. `levels` also returns where the tail starts.
    pub(in crate::schedule) fn whole(
        domain: &Set,
        levels: impl Fn(usize, &Space) -> (Vec<Level>, usize),
    ) -> Result<Self> {
        Self::new(domain.space_views().enumerate().map(|(i, (space, points))| {
            let (levels, tail) = levels(i, space);
            let (space, active) = (space.clone(), points.clone());
            Entry { space, active, covered: None, levels, branches: Vec::new(), tail }
        }))
    }

    /// Each instance with its first `depth` levels.
    fn prefix(&self, domain: &Set, depth: usize) -> Result<Relation> {
        let parts = self.entries().map(|entry| entry.prefix(depth));
        let mut prefix: Relation = parts.collect::<Result<_>>()?;
        prefix.include_parameters(domain.parameters());
        prefix.include_parameters(&self.parameters);
        Ok(prefix)
    }

    /// The map from each instance to all its levels, with the spaces and parameters of `domain`.
    /// Instances that these times leave unordered can share a value.
    pub fn map(&self, domain: &Set) -> Result<Relation> {
        self.prefix(domain, self.width())
    }

    fn width(&self) -> usize {
        self.entries().map(|entry| entry.levels.len()).max().unwrap_or_default()
    }

    /// [`Error::Invalid`] if an instance is in two entries, or if two entries that can tie
    /// disagree on the kind of their next level.
    pub fn new(entries: impl IntoIterator<Item = Entry>) -> Result<Self> {
        let mut entries: Vec<_> = entries.into_iter().collect();
        entries.sort_by(|a, b| a.space.cmp(&b.space));
        let variables = entries.iter().flat_map(Entry::variables);
        let parameters: BTreeSet<_> = variables
            .filter_map(|x| match x {
                Var::Parameter(name) => Some(name),
                _ => None,
            })
            .collect();
        Self { entries, parameters: parameters.into_iter().collect() }.checked()
    }

    /// Insert one level per fork. Forks at one depth nest in list order, the first outermost.
    ///
    /// Each name selects one space. [`Error::Invalid`](crate::Error::Invalid) if a statement
    /// that no child names can tie with the children at `depth`.
    pub fn forked(mut self, forks: &[Fork]) -> Result<Self> {
        let mut spaces = HashMap::with_capacity(self.entries.len());
        for group in self.groups() {
            *spaces.entry(group[0].space.name()).or_insert(0usize) += 1;
        }
        let mut visits = Traversal::default();
        for Fork { depth, unordered, children } in forks {
            if children.len() < 2 || children.iter().any(Vec::is_empty) {
                return Err(invalid("a fork needs at least two nonempty children"));
            }
            let mut selected = HashMap::with_capacity(spaces.len());
            for (child, names) in children.iter().enumerate() {
                for &name in names {
                    visits.step()?;
                    if spaces.get(&name) != Some(&1) {
                        return Err(invalid(format!("a fork needs exactly one space of {name}")));
                    }
                    if selected.insert(name, child).is_some() {
                        return Err(invalid(format!("a fork names {name} twice")));
                    }
                }
            }
            visits.add(self.entries.len())?;
            for entry in &mut self.entries {
                if let Some(&child) = selected.get(&entry.space.name()) {
                    entry.branch(*depth, child, *unordered)?;
                }
            }
        }
        self.checked()
    }

    pub(in crate::schedule) fn groups(&self) -> impl Iterator<Item = &[Entry]> {
        self.entries.chunk_by(|a, b| a.space == b.space)
    }

    fn of(&self, space: &Space) -> &[Entry] {
        let start = self.entries.partition_point(|e| &e.space < space);
        let rest = &self.entries[start..];
        &rest[..rest.partition_point(|e| &e.space == space)]
    }

    fn checked(self) -> Result<Self> {
        self.check_instances()?;
        self.check_kinds()?;
        Ok(self)
    }

    /// Each instance is in one entry.
    fn check_instances(&self) -> Result<()> {
        let mut visits = Traversal::default();
        for entries in self.groups() {
            for (i, a) in entries.iter().enumerate() {
                for b in &entries[..i] {
                    visits.step()?;
                    if a.domain().intersects(b.domain())? {
                        let name = a.space.name();
                        return Err(invalid(format!("an instance of {name} is in two entries")));
                    }
                }
            }
        }
        Ok(())
    }

    /// Entries that can tie agree on the kind of their next level.
    fn check_kinds(&self) -> Result<()> {
        let mut forms = BTreeMap::<_, Vec<_>>::new();
        for entry in self.entries() {
            let unordered: smallvec::SmallVec<[bool; 8]> =
                entry.levels.iter().map(|level| level.unordered).collect();
            forms.entry((unordered, &entry.branches, entry.tail)).or_default().push(entry);
        }
        let mut visits = Traversal::default();
        for (i, entries) in forms.values().enumerate() {
            for others in forms.values().take(i) {
                visits.step()?;
                let Some(depth) = entries[0].conflict(others[0]) else { continue };
                for a in entries {
                    for b in others {
                        visits.step()?;
                        if order::Ends::can_tie(a, b, depth)? {
                            let (a, b) = (a.space.name(), b.space.name());
                            return Err(invalid(format!(
                                "{a} and {b} can tie before level {depth}, whose kind differs"
                            )));
                        }
                    }
                }
            }
        }
        Ok(())
    }

    /// Every entry, by statement.
    pub fn entries(&self) -> impl Iterator<Item = &Entry> {
        self.entries.iter()
    }

    /// The parameters that an entry reads or that are declared.
    pub(in crate::schedule) fn parameters(&self) -> &[Name] {
        &self.parameters
    }

    /// Declare parameters that no entry has to read.
    pub(in crate::schedule) fn declare(mut self, names: &[Name]) -> Self {
        self.parameters = aligned(&self.parameters, names);
        self
    }
}
