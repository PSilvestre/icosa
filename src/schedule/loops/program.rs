//! How the levels of a schedule become loops.
mod finish;
mod regions;
mod simplify;
mod text;
mod width;

pub use crate::algebra::Index as LoopIndex;
use crate::algebra::{Condition, Floor, Side};
use crate::name::Var;
use crate::schedule::{Level, Schedule};
use crate::solver::{Atom, Formula, Test};
use crate::{Affine, Error, Int, Name, Result, Values};
use num_integer::Integer;
use num_traits::One;
use simplify::Context;
use std::collections::{BTreeMap, BTreeSet};
pub(super) use text::grouped;

/// Whether the outermost varying scan may become several loops.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Split {
    /// Cut the scan where the set of active statements changes, and share equal work.
    Ordered,
    /// Keep one loop per level, for a caller that can stop the loop at run time.
    Whole,
}

/// The values `x` with `max(ceil(lower)) <= x <= min(floor(upper))` and `x = phase (mod step)`,
/// if every condition of `guard` holds. No bound list is empty and the step is positive.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LoopRange {
    pub guard: Vec<Condition>,
    /// Read as ceilings.
    pub lower: Vec<Floor>,
    pub upper: Vec<Floor>,
    pub phase: Affine,
    pub step: Int,
}

/// A step of a loop program. [`LoopIndex::terms`] reads the variables of its forms. Each one is
/// a parameter or has a binding in an enclosing `Let` or `Scan`.
///
/// It prints as pseudocode:
/// ```
/// use icosa::{Problem, Solver, Values, schedule::Split};
/// let problem: Problem = "domain = [N] -> { A[i] : 0 <= i < N }
///     next = { A[i] -> A[i+1] }".parse()?;
/// let schedule = problem.solve(&Solver::default())?;
/// let nodes = schedule.lower(&Values::new(), Split::Ordered)?;
/// assert_eq!(nodes[0].to_string(), "for x0 in [0, $N - 1]:\n    emit A[x0]");
/// # Ok::<(), icosa::Error>(())
/// ```
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LoopNode {
    /// Bind `index` to `floor(value)` in `body`.
    Let { index: LoopIndex, value: Floor, body: Vec<LoopNode> },
    /// Run `body` once if one of the conjunctions holds. No conjunction is empty.
    If { any: Vec<Vec<Condition>>, body: Vec<LoopNode> },
    /// Visit the union of `ranges` in increasing order, each value once.
    Scan {
        index: LoopIndex,
        /// The position in the levels of [`Schedule::serial`]. After the last level the scan
        /// looks for the coordinates of one instance.
        level: usize,
        /// No required pair runs from one value to another. Only [`Schedule::mark_parallel`]
        /// proves and sets this.
        parallel: bool,
        ranges: Vec<LoopRange>,
        body: Vec<LoopNode>,
    },
    /// Call the statement with coordinates `0..arity`.
    Call { name: Name, arity: usize },
}

fn atom(condition: &Condition) -> Atom {
    Atom(condition.form.clone(), condition.test.clone())
}

fn condition(Atom(form, test): Atom) -> Condition {
    Condition { form, test }
}

fn whole(numerator: Affine) -> Floor {
    Floor { numerator, divisor: Int::one() }
}

impl LoopRange {
    fn new(
        lower: Vec<(Affine, Int)>,
        upper: Vec<(Affine, Int)>,
        (phase, step): (Affine, Int),
        guard: Vec<Atom>,
    ) -> Result<Self> {
        if lower.is_empty() || upper.is_empty() {
            return Err(Error::Unbounded);
        }
        // The body tests a congruence with a step that no generated integer holds.
        let fits = i128::try_from(&step).is_ok();
        let (phase, step) = if fits { (phase, step) } else { (Affine::default(), Int::one()) };
        let floors = |bounds: Vec<(Affine, Int)>| {
            bounds.into_iter().map(|(numerator, divisor)| Floor { numerator, divisor }).collect()
        };
        let guard = guard.into_iter().map(condition).collect();
        Ok(Self { guard, lower: floors(lower), upper: floors(upper), phase, step })
    }

    /// The tests that `x` is in the range: one clause, or none if they contradict each other.
    fn tests(&self, x: &Affine) -> Formula {
        let below = |b: &Floor| b.numerator.clone() - x.clone() * b.divisor.clone();
        let lower = self.lower.iter().map(|b| Atom::ge(-below(b)));
        let upper = self.upper.iter().map(|b| Atom::ge(below(b)));
        let stride = (!self.step.is_one()).then(|| {
            Atom(x.clone() - self.phase.clone(), Test::Divisible(self.step.clone(), true))
        });
        Formula::all(self.guard.iter().map(atom).chain(lower).chain(upper).chain(stride))
    }
}

/// The value of an index whose ranges all hold the same single point with divisor one.
fn point<'r>(mut ranges: impl Iterator<Item = &'r LoopRange> + Clone) -> Option<&'r Affine> {
    let all = ranges.clone();
    let shared = |b: &&Floor| {
        b.divisor.is_one() && all.clone().all(|r| r.lower.contains(b) && r.upper.contains(b))
    };
    let points: Vec<&Affine> =
        ranges.next()?.lower.iter().filter(shared).map(|b| &b.numerator).collect();
    // Statements that read the same enclosing index bind equal values and can share them.
    let outer = |f: &&&Affine| f.variables().any(|x| Side::Temporary.index(x).is_some());
    points.iter().find(outer).or(points.first()).copied()
}

/// The instances of one statement that run at a node.
#[derive(Clone)]
struct Part {
    name: Name,
    arity: usize,
    /// The instances, as tests of the coordinates and the enclosing indices.
    guard: Formula,
    /// Every level, also those that enclosing nodes bind. Together they order all instances.
    levels: Vec<Level>,
    /// The coordinates that no enclosing node binds, in order. Quotients of the levels come last.
    free: Vec<Var>,
}

impl Part {
    /// Whether the enclosing nodes give the level one value.
    fn is_fixed(&self, depth: usize) -> bool {
        self.levels
            .get(depth)
            .is_some_and(|level| level.value.variables().all(|x| !self.free.contains(&x)))
    }

    /// The free coordinate that equals the level. After the last level, the next free one.
    fn coordinate(&self, depth: usize) -> Option<Var> {
        let Some(level) = self.levels.get(depth) else { return self.free.first().copied() };
        let equal = |x: &Var| {
            Side::Input.index(*x) < Some(self.arity)
                && level.divisor.is_one()
                && level.value == Affine::variable(*x)
        };
        self.free.iter().copied().find(equal)
    }

    /// Whether a coordinate has no binding yet.
    fn is_open(&self) -> bool {
        self.free.iter().any(|&x| Side::Input.index(x) < Some(self.arity))
    }

    /// Bind `x`, the value of level `depth` or a coordinate. The coordinates determine the
    /// quotients, so after the last one only those that later levels read stay free.
    fn bind(&mut self, x: Var, depth: usize) -> Result<()> {
        self.free.retain(|&y| y != x);
        if !self.is_open() {
            let later =
                self.levels.iter().skip(depth + 1).flat_map(|level| level.value.variables());
            let later: BTreeSet<_> = later.collect();
            let (read, unread): (_, Vec<_>) =
                std::mem::take(&mut self.free).into_iter().partition(|x| later.contains(x));
            self.free = read;
            self.guard = std::mem::take(&mut self.guard).project(unread)?;
        }
        Ok(())
    }

    /// Ranges of `x` that cover its values at the enclosing indices. The call tests the rest.
    fn ranges(&self, x: Var) -> Result<Vec<LoopRange>> {
        let outer = |x: Var| Side::Temporary.index(x).is_some();
        let spans = self.guard.envelope(x, &self.free, outer)?.into_iter();
        spans.map(|s| LoopRange::new(s.lower, s.upper, s.residue, s.rest)).collect()
    }

    fn call(&self, context: &Context) -> Result<Vec<LoopNode>> {
        let guard = self.guard.clone().project(self.free.iter().copied())?;
        let pieces = guard.explicit_pieces(&[], self.arity)?.into_iter();
        let any = pieces.map(|p| (p.floors().to_vec(), Formula::all(p.guards().iter().map(atom))));
        context.guarded(any, LoopNode::Call { name: self.name, arity: self.arity })
    }
}

/// Join the parts of one statement whose levels are equal from `depth` on.
fn joined(parts: Vec<Part>, depth: usize) -> Vec<Part> {
    let mut out: Vec<Part> = Vec::with_capacity(parts.len());
    for part in parts {
        let key = |p: &Part| (p.name, p.arity);
        let levels = part.levels.get(depth..);
        let same = |p: &&mut Part| key(p) == key(&part) && p.levels.get(depth..) == levels;
        match out.iter_mut().find(same) {
            Some(twin) => twin.guard.append(part.guard),
            None => out.push(part),
        }
    }
    out
}

/// The groups of parts that run one after another at `depth`. `None` if a level varies, and
/// for one part after its last level.
fn groups(parts: &[Part], depth: usize) -> Option<Vec<Vec<Part>>> {
    // No two instances agree on all levels, so at most one of several parts runs there.
    if parts.len() > 1 && parts.iter().all(|part| part.levels.len() <= depth) {
        return Some(parts.iter().map(|part| vec![part.clone()]).collect());
    }
    let mut groups = BTreeMap::<Int, Vec<Part>>::new();
    for part in parts {
        let level = part.levels.get(depth)?;
        let value = level.value.value()?.div_floor(&level.divisor);
        groups.entry(value).or_default().push(part.clone());
    }
    Some(groups.into_values().collect())
}

/// The nodes that run `parts` in the order of their levels from `depth` on.
fn lower(parts: Vec<Part>, depth: usize, context: &Context, split: Split) -> Result<Vec<LoopNode>> {
    let parts = joined(parts, depth);
    if let [part] = parts.as_slice() {
        if !part.is_open() {
            return part.call(context);
        }
        if part.is_fixed(depth) {
            return lower(parts, depth + 1, context, split);
        }
    }
    let Some(groups) = groups(&parts, depth) else { return scan(parts, depth, context, split) };
    let mut nodes = Vec::new();
    for group in groups {
        nodes.extend(lower(group, depth + 1, context, split)?);
    }
    Ok(nodes)
}

/// Bind the next index and run the later levels inside.
fn scan(
    mut parts: Vec<Part>,
    depth: usize,
    context: &Context,
    split: Split,
) -> Result<Vec<LoopNode>> {
    let mut equal = parts.iter().map(|part| part.coordinate(depth));
    let coordinate = equal.next().flatten().filter(|&x| equal.all(|y| y == Some(x)));
    let x = coordinate.unwrap_or_else(|| Side::Temporary.var(depth));
    let mut ranges = Vec::new();
    for (i, part) in parts.iter_mut().enumerate() {
        if coordinate.is_none() {
            part.guard = part.guard.and(&part.levels[depth].constraints(x))?;
        }
        part.bind(x, depth)?;
        ranges.extend(part.ranges(x)?.into_iter().map(|range| (i, range)));
    }
    let value = point(ranges.iter().map(|(_, range)| range)).cloned();
    if let Some(value) = &value
        && !parts.iter().any(Part::is_open)
    {
        // The call tests what the last binding leaves open.
        let body = lower(parts, depth + 1, &context.within(x, &[], Some(value))?, split)?;
        let (index, value) = (LoopIndex::of(x), whole(value.clone()));
        let node = (!body.is_empty()).then(|| LoopNode::Let { index, value, body });
        return Ok(node.into_iter().collect());
    }
    let (cells, split) = match split {
        Split::Ordered if value.is_none() => (regions::cut(ranges, parts.len()), Split::Whole),
        _ => (vec![ranges], split),
    };
    let mut loops: Vec<Loop> = Vec::new();
    for cell in cells {
        let next = inside(&parts, cell, x, depth, context, split)?;
        let extended = loops.last_mut().is_some_and(|last| last.join(&next));
        if !next.body.is_empty() && !extended {
            loops.push(next);
        }
    }
    let mut nodes = Vec::new();
    for Loop { ranges, body } in loops {
        nodes.extend(bind(x, depth, ranges, body, context)?);
    }
    Ok(nodes)
}

/// The nodes `body` for each value of an index in `ranges`. Without a node, nothing runs.
#[derive(Default)]
struct Loop {
    ranges: Vec<LoopRange>,
    body: Vec<LoopNode>,
}

/// Run the later levels of the parts that own a range of `cell`.
fn inside(
    parts: &[Part],
    cell: Vec<(usize, LoopRange)>,
    x: Var,
    depth: usize,
    context: &Context,
    split: Split,
) -> Result<Loop> {
    let active = cell.chunk_by(|a, b| a.0 == b.0).map(|own| parts[own[0].0].clone()).collect();
    let ranges = context.distinct(x, cell.into_iter().map(|(_, range)| range))?;
    if ranges.is_empty() {
        return Ok(Loop::default());
    }
    let context = context.within(x, &ranges, point(ranges.iter()))?;
    let body = lower(active, depth + 1, &context, split)?;
    Ok(Loop { ranges, body })
}

/// The nodes that run `body` for each value of `x` in `ranges`.
fn bind(
    x: Var,
    level: usize,
    ranges: Vec<LoopRange>,
    body: Vec<LoopNode>,
    context: &Context,
) -> Result<Vec<LoopNode>> {
    let index = LoopIndex::of(x);
    let Some(value) = point(ranges.iter()).cloned() else {
        return Ok(vec![LoopNode::Scan { index, level, parallel: false, ranges, body }]);
    };
    let any: Vec<_> = ranges.iter().map(|range| (vec![], range.tests(&value))).collect();
    context.guarded(any, LoopNode::Let { index, value: whole(value), body })
}

impl LoopNode {
    /// Take over the body of the next node if both nodes bind or test the same.
    fn absorb(&mut self, next: &mut Self) -> bool {
        match (self, next) {
            (
                Self::Let { index, value, body },
                Self::Let { index: other, value: same, body: more },
            ) if index == other && value == same => body.append(more),
            (Self::If { any, body }, Self::If { any: same, body: more }) if any == same => {
                body.append(more);
            }
            _ => return false,
        }
        true
    }
}

/// Merge neighbours that bind the same value or test the same conditions. The order of the calls
/// stays.
fn share(nodes: &mut Vec<LoopNode>) {
    for mut node in std::mem::take(nodes) {
        let absorbed = nodes.last_mut().is_some_and(|last| last.absorb(&mut node));
        if !absorbed {
            nodes.push(node);
        }
    }
    for node in nodes {
        match node {
            LoopNode::Let { body, .. }
            | LoopNode::If { body, .. }
            | LoopNode::Scan { body, .. } => share(body),
            LoopNode::Call { .. } => {}
        }
    }
}

impl Schedule {
    /// Nested loops that call each instance once, in the order of [`Self::map`]. A parameter in
    /// `known` is replaced by its value.
    ///
    /// [`Error::Unbounded`] if a loop has no first or no last value.
    pub fn lower(&self, known: &Values, split: Split) -> Result<Vec<LoopNode>> {
        let bound = |x: Var| match x {
            Var::Parameter(name) if known.contains_key(&name) => {
                Affine::constant(known[&name].clone())
            }
            _ => Affine::variable(x),
        };
        let mut parts = Vec::new();
        for entry in self.pieces()? {
            let guard = entry.guard().replace(bound);
            if !guard.feasible()? {
                continue;
            }
            let level = |l: &Level| Level { value: l.value.replace(&bound), ..l.clone() };
            let levels = entry.levels().iter().map(level).collect();
            let (name, arity) = (entry.space().name(), entry.space().arity());
            let quotients =
                guard.names().into_iter().filter(|&x| Side::Input.index(x) >= Some(arity));
            let free = Side::Input.vars(arity).chain(quotients).collect();
            parts.push(Part { name, arity, guard, levels, free });
        }
        let context = Context::default();
        let mut nodes = lower(parts, 0, &context, split)?;
        context.tighten(&mut nodes)?;
        let mut nodes = finish::substituted(nodes, &BTreeMap::new());
        if split == Split::Ordered {
            share(&mut nodes);
        }
        Ok(nodes)
    }

    /// Prove for each scan whether its level carries a required pair, and set `parallel` where
    /// it carries none. The nodes must come from [`Self::lower`].
    pub fn mark_parallel(&self, nodes: &mut [LoopNode]) -> Result<()> {
        fn mark(
            nodes: &mut [LoopNode],
            proof: &mut impl FnMut(usize) -> Result<bool>,
        ) -> Result<()> {
            for node in nodes {
                match node {
                    LoopNode::Scan { level, parallel, body, .. } => {
                        *parallel = proof(*level)?;
                        mark(body, proof)?;
                    }
                    LoopNode::Let { body, .. } | LoopNode::If { body, .. } => mark(body, proof)?,
                    LoopNode::Call { .. } => {}
                }
            }
            Ok(())
        }
        let serial = self.serial();
        let mut proved = BTreeMap::new();
        mark(nodes, &mut |level: usize| {
            if let Some(&parallel) = proved.get(&level) {
                return Ok(parallel);
            }
            let parallel = serial.times().carried(self.problem().rules(), &[], level)?.is_none();
            proved.insert(level, parallel);
            Ok(parallel)
        })
    }
}
