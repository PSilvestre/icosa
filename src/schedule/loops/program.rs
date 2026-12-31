//! How the levels of a schedule become loops.
//!
//! - `parts` splits the schedule into statements with a guard and levels.
//! - `request` holds the regions, forms, needs and index values of a shape.
//! - `generate` turns the levels into nodes, from the outermost to the innermost. It uses `cuts`
//!   for cells, `copies` for unrolled loops, `index` for index values and `proof` for needs.
//! - `context` answers what the enclosing nodes prove. `guards` and `ranges` use it to leave out
//!   tests and bounds.
//! - `finish` makes the nodes shorter.
//! - `outline`, `text` and `width` read finished nodes.
//!
//! The guard of a statement reads these variables:
//!
//! | Variable | Meaning |
//! |---|---|
//! | `Input` below the arity | A coordinate of the statement |
//! | `Input` from the arity on | A quotient that the guard defines, such as `floor(x0 / 4)` |
//! | `Temporary` below the width of the schedule | The index of this level, if it is no coordinate |
//! | `Temporary` from the width on | A number of blocks, or a quotient with a name |
//! | `Output` | A quotient inside one node |
mod context;
mod copies;
mod cuts;
mod finish;
mod forms;
mod generate;
mod guards;
mod index;
mod outline;
mod parts;
mod proof;
mod ranges;
mod request;
mod text;
mod width;

pub use crate::algebra::Index as LoopIndex;
use crate::algebra::{Condition, Floor, Side};
use crate::name::Var;
use crate::schedule::{Schedule, Shape};
use crate::solver::{Atom, Formula, Test, known};
use crate::{Affine, Error, Int, Name, Result, Set, invalid};
use context::Context;
pub(super) use forms::outer;
use num_traits::One;
pub use outline::{Kernel, outline};
use request::Plan;
use std::collections::BTreeMap;
pub(super) use text::grouped;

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
/// use icosa::{Problem, Set, Solver, schedule::Shape};
/// let problem: Problem = "domain = [N] -> { A[i] : 0 <= i < N }
///     next = { A[i] -> A[i+1] }".parse()?;
/// let schedule = problem.solve(&Solver::default())?;
/// let nodes = schedule.lower(&Set::universe(), &Shape::default())?;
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
        /// The number of iterations of every run, where [`Need::Fixed`](super::Need::Fixed)
        /// proved it.
        count: Option<u64>,
        ranges: Vec<LoopRange>,
        body: Vec<LoopNode>,
    },
    /// The parameters satisfy one of the conjunctions, or the calls in `body` can be wrong. No
    /// call comes before it.
    Assume { any: Vec<Vec<Condition>>, body: Vec<LoopNode> },
    /// A name for `body`, which has an instance in every run.
    Mark { name: Name, level: usize, indices: Vec<Indices>, body: Vec<LoopNode> },
    /// Call the statement with coordinates `0..arity`.
    Call { name: Name, arity: usize, indices: Vec<Indices> },
    /// Run kernel number `kernel` of [`outline`](super::outline) with the values of `arguments`.
    Launch { kernel: usize, arguments: Vec<LoopIndex>, indices: Vec<Indices> },
}

/// The values of one [`Shape::index`]. The first case whose conditions all hold gives them. The
/// last case has no condition.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Indices {
    pub name: Name,
    pub cases: Vec<(Vec<Condition>, Vec<Affine>)>,
}

/// What a printed program tells its caller. A program always has the callback for calls.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Callbacks {
    /// Some statement runs outside the kernels.
    pub calls: bool,
    /// Kernels run, and have a callback of their own.
    pub launches: bool,
    /// Each callback also gets the index values.
    pub values: bool,
}

fn atom(condition: &Condition) -> Atom {
    Atom(condition.form.clone(), condition.test.clone())
}

/// All conditions together.
fn all(tests: &[Condition]) -> Formula {
    Formula::all(tests.iter().map(atom))
}

/// One of the conjunctions.
fn either(any: &[Vec<Condition>]) -> Formula {
    let mut either = Formula::default();
    for tests in any {
        either.append(all(tests));
    }
    either
}

/// The tests that `x` is in one of the ranges.
fn union(ranges: &[LoopRange], x: Var) -> Formula {
    let mut union = Formula::default();
    for range in ranges {
        union.append(range.tests(&Affine::variable(x)));
    }
    union
}

fn condition(Atom(form, test): Atom) -> Condition {
    Condition { form, test }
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

    /// Divide each bound by the common divisor of its terms.
    fn reduce(&mut self) {
        for (bounds, up) in [(&mut self.lower, true), (&mut self.upper, false)] {
            for bound in bounds {
                *bound = bound.clone().reduced(up);
            }
        }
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

    /// The same for a variable.
    fn tests_of(&self, x: Var) -> Formula {
        self.tests(&Affine::variable(x))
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

impl LoopNode {
    /// The nodes inside. A call and a launch have none.
    pub fn body(&self) -> &[Self] {
        match self {
            Self::Let { body, .. }
            | Self::If { body, .. }
            | Self::Scan { body, .. }
            | Self::Assume { body, .. }
            | Self::Mark { body, .. } => body,
            Self::Call { .. } | Self::Launch { .. } => &[],
        }
    }

    /// Every node of `nodes`, each before the nodes inside it.
    pub fn walk(nodes: &[Self]) -> impl Iterator<Item = &Self> {
        let mut open: Vec<_> = nodes.iter().rev().collect();
        std::iter::from_fn(move || {
            let node = open.pop()?;
            open.extend(node.body().iter().rev());
            Some(node)
        })
    }

    /// The callbacks that a printed form of `nodes` needs.
    pub fn callbacks(nodes: &[Self]) -> Callbacks {
        let mut callbacks = Callbacks::default();
        for node in Self::walk(nodes) {
            let (used, indices) = match node {
                Self::Call { indices, .. } => (&mut callbacks.calls, indices),
                Self::Launch { indices, .. } => (&mut callbacks.launches, indices),
                _ => continue,
            };
            *used = true;
            callbacks.values |= !indices.is_empty();
        }
        callbacks
    }

    /// The outermost [`Self::Assume`] of a program with nothing inside, and the nodes that it
    /// covers. So a printer can check the facts before any call.
    pub fn context(nodes: &[Self]) -> (Vec<Self>, &[Self]) {
        Self::assumed(nodes).map_or((vec![], nodes), |(context, rest)| (vec![context], rest))
    }

    fn assumed(nodes: &[Self]) -> Option<(Self, &[Self])> {
        match nodes {
            [Self::Assume { any, body }] => {
                Some((Self::Assume { any: any.clone(), body: vec![] }, body))
            }
            [Self::Let { index, value, body }] => {
                let (inner, rest) = Self::assumed(body)?;
                let (index, value) = (*index, value.clone());
                Some((Self::Let { index, value, body: vec![inner] }, rest))
            }
            _ => None,
        }
    }

    fn body_mut(&mut self) -> Option<&mut Vec<Self>> {
        match self {
            Self::Let { body, .. }
            | Self::If { body, .. }
            | Self::Scan { body, .. }
            | Self::Assume { body, .. }
            | Self::Mark { body, .. } => Some(body),
            Self::Call { .. } | Self::Launch { .. } => None,
        }
    }
}

/// The points of a set of parameters.
fn facts(context: &Set) -> Result<Formula> {
    let mut facts = Formula::default();
    for space in context.spaces() {
        if space.arity() > 0 {
            return Err(invalid("a context constrains only parameters"));
        }
        facts.append(context.points_in(space).cloned().unwrap_or_default());
    }
    if !facts.feasible()? {
        return Err(invalid("no parameters satisfy the context"));
    }
    Ok(facts)
}

impl Schedule {
    /// Nested loops that call each instance once, in the order of [`Self::map`], for the
    /// parameters in `context`. A parameter with one value there is replaced by it, and an
    /// [`LoopNode::Assume`] states the other facts.
    ///
    /// [`Error::Unbounded`] if a loop has no first or no last value. [`Error::Invalid`] if a
    /// request of `shape` selects no loop or does not hold. A request for the loops within a
    /// region without instances in the context always holds.
    pub fn lower(&self, context: &Set, shape: &Shape) -> Result<Vec<LoopNode>> {
        let facts = facts(context)?;
        let mut fixed = facts.values();
        fixed.retain(|x, value| matches!(x, Var::Parameter(_)) && value.value().is_some());
        let facts = facts.replace(known(&fixed));
        let parts = self.parts(&fixed, &facts)?;
        let context = Context::given(&facts);
        let domain = self.problem().domain();
        let given = (&fixed, &facts);
        let plan = Plan::new(shape, domain, given, |set| self.cut(set), |set| self.region(set))?;
        let nodes = generate::lower(&parts, plan, &context)?;
        Context::default().assuming(&facts, finish::shorter(nodes, &context)?)
    }

    /// Prove for each scan whether its level carries a required pair, and set `parallel` where
    /// it carries none. The nodes must come from [`Self::lower`].
    pub fn mark_parallel(&self, nodes: &mut [LoopNode]) -> Result<()> {
        fn mark(
            nodes: &mut [LoopNode],
            proof: &mut impl FnMut(usize) -> Result<bool>,
        ) -> Result<()> {
            for node in nodes {
                if let LoopNode::Scan { level, parallel, .. } = node {
                    *parallel = proof(*level)?;
                }
                if let Some(body) = node.body_mut() {
                    mark(body, proof)?;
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
