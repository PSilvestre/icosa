//! Named constraints, checked schedules, finite plans and loop generation.
//!
//! - [`Problem::solve`] returns a checked [`Schedule`] of a [`Solver`].
//! - For an external schedule, use [`Schedule::from_map`] with timestamps,
//!   [`Schedule::new`] with levels or [`Problem::check_order`] with a strict partial order.
//! - [`Schedule::edit`] splits, tiles and interchanges levels. [`Schedule::lower`] returns
//!   loops and [`Schedule::rust`] prints them.
//! - To investigate a stall, use [`Problem::analyze_cycle`] to look for an
//!   instance cycle. [`Case`] saves a solve for replay in Rust, Python or the CLI.
//!
//! - [`memory`] assigns reusable slots to a finite plan.
//! - [`retention`] measures live storage under a supplied clock and layout.
//! - [`execution`] compares shared clocks over a bounded parameter context.
mod dependence;
pub use dependence::{conditional, reduction};
mod diagnostics;
pub use diagnostics::{ClockChange, Conflict, ConflictKind, CycleAnalysis, CycleProof};
pub mod execution;
pub mod explain;
mod goals;
pub use goals::{Goals, tie_break_line};
mod loops;
pub mod memory;
pub use execution::{objectives, timeline};
pub use loops::{
    Anchor, Band, Clock, Edit, Entry, Fork, Level, LoopIndex, LoopNode, LoopRange, Mark, Notes,
    OrderFailure, OrderWitness, Rewrite, Schedule, Split, Times, Transformation, rust,
};
mod pluto;
mod prepared;
pub use prepared::{
    Donation, DonationCheck, Reuse, ReuseCheck, StorageAnalysis, last_reader_orders,
};
pub mod retention;
mod search;
mod solve;
pub use solve::{Case, Solver};
mod trace;

use crate::algebra::{Scope, Space, witness};
use crate::{Error, Flow, Name, Point, Relation, Result, Set, Values, invalid};
pub use pluto::{Fusion, Hyperplane, Pluto};
pub use search::{SharedCache, SharedOptions};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;
pub use trace::{CheckedPlan, Observation, Plan, Step};

#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Kind {
    Before,
    Align,
    Near,
}

#[derive(Clone, Debug, PartialEq, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Rule {
    name: Name,
    kind: Kind,
    pairs: Arc<Relation>,
}

impl Rule {
    /// The required order named `dependencies`.
    pub fn dependencies(pairs: Relation) -> Self {
        Self::before("dependencies", pairs)
    }

    pub fn before(name: impl Into<Name>, pairs: Relation) -> Self {
        Self { name: name.into(), kind: Kind::Before, pairs: Arc::new(pairs) }
    }

    pub fn align(name: impl Into<Name>, pairs: Relation) -> Self {
        Self { name: name.into(), kind: Kind::Align, pairs: Arc::new(pairs) }
    }

    pub fn near(name: impl Into<Name>, pairs: Relation) -> Self {
        Self { name: name.into(), kind: Kind::Near, pairs: Arc::new(pairs) }
    }

    fn known_endpoints(&self, known: impl Fn(&Space) -> bool) -> bool {
        self.pairs.pair_views().all(|pair| known(pair.source) && known(pair.target))
    }

    pub fn name(&self) -> Name {
        self.name
    }
    pub fn kind(&self) -> Kind {
        self.kind
    }
    pub fn pairs(&self) -> &Relation {
        &self.pairs
    }

    /// One pair allowance spans all selected rules at this binding.
    fn take_pairs(&self, params: &Values, remaining: &mut usize) -> Result<Vec<(Point, Point)>> {
        let pairs = self.pairs.pairs(params, *remaining)?;
        *remaining -= pairs.len();
        Ok(pairs)
    }

    // A sampled piece may leave parameters used in sibling spaces free.
    fn witness(&self, a: &Space, b: &Space, values: &crate::name::Assignment) -> DependenceWitness {
        let (before, after, mut parameters) = witness(a, b, values);
        for &name in self.pairs.parameters() {
            parameters.entry(name).or_default();
        }
        DependenceWitness::new(self.name, (before, after, parameters))
    }
}

/// One required pair, with enough information to replay it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DependenceWitness {
    pub rule: Name,
    pub before: Point,
    pub after: Point,
    pub parameters: Values,
    /// For exhaustion, a clock satisfying the other core rules but failing this pair.
    /// Concrete cycles and carried dependences have no candidate clock.
    pub clock: Option<Clock>,
}

impl DependenceWitness {
    /// A required pair from `before` to `after`, without a candidate clock.
    fn new(rule: Name, (before, after, parameters): (Point, Point, Values)) -> Self {
        Self { rule, before, after, parameters, clock: None }
    }

    /// The error of a schedule that reverses this pair, or leaves it unordered.
    fn violation(self, unordered: bool) -> Error {
        let Self { rule, before, after, parameters, .. } = self;
        let (before, after) = (Box::new(before), Box::new(after));
        Error::Violation { rule, before, after, parameters, unordered }
    }
}

/// Clip `rules` to `domain`. Their names must differ from each other and from the `known` rules.
fn scoped(
    domain: &Set,
    known: &[Rule],
    rules: impl IntoIterator<Item = Rule>,
) -> Result<Vec<Rule>> {
    let mut rules = rules.into_iter().peekable();
    if rules.peek().is_none() {
        return Ok(Vec::new());
    }
    let mut seen: BTreeSet<Name> = known.iter().map(Rule::name).collect();
    let scope = Scope::new(domain)?;
    let clip = |mut rule: Rule| {
        if rule.name == Name::ANONYMOUS || !seen.insert(rule.name) {
            return Err(invalid(format!("empty or duplicate rule '{}'", rule.name)));
        }
        if !rule.known_endpoints(|space| scope.contains_space(space)) {
            return Err(invalid(format!("unknown endpoint in {}", rule.name)));
        }
        rule.pairs = Arc::new(scope.restrict(&rule.pairs)?);
        Ok(rule)
    };
    rules.map(clip).collect()
}

/// The rules that every schedule must satisfy.
fn required(rules: &[Rule]) -> impl Iterator<Item = &Rule> {
    rules.iter().filter(|rule| rule.kind == Kind::Before)
}

/// Conjoin the domain to pairs that must already lie in it.
fn inside(domain: &Set, pairs: &Relation, otherwise: &str) -> Result<Relation> {
    let scoped = pairs.restrict(domain, domain)?;
    if !pairs.is_subset(&scoped)? {
        return Err(invalid(otherwise));
    }
    Ok(scoped)
}

/// A declared domain and named rules restricted to that domain. A clone shares them.
///
/// ```
/// use icosa::{Problem, Schedule, Solver};
/// let problem: Problem = "domain = { A[i] : 0 <= i < 4 }
///     next = { A[i] -> A[i+1] }".parse()?;
/// let times = problem.solve(&Solver::default())?.map()?;
/// assert!(Schedule::from_map(problem, &times)?.guarantees(&"{ A[0] -> A[3] }".parse()?)?);
/// # Ok::<(), icosa::Error>(())
/// ```
#[derive(Clone, Debug, PartialEq, serde::Serialize)]
#[serde(into = "solve::ProblemFile")]
pub struct Problem(Arc<Parts>);

#[derive(Clone, Debug, PartialEq)]
struct Parts {
    domain: Set,
    rules: Vec<Rule>,
    // Positions follow space order, which can differ from name order for wrapped tuples.
    ids: BTreeMap<Name, usize>,
}

impl Problem {
    /// One required order, with each pair from the earlier instance to the later one.
    pub fn from_dependencies(domain: Set, dependencies: Relation) -> Result<Self> {
        Self::new(domain, [Rule::dependencies(dependencies)])
    }

    /// Intersect both ends of each rule with the declared domain. A rule on another space is
    /// an error.
    pub fn new(domain: Set, rules: impl IntoIterator<Item = Rule>) -> Result<Self> {
        Self::for_domain(domain)?.with_rules(rules)
    }

    fn for_domain(domain: Set) -> Result<Self> {
        let mut ids = BTreeMap::new();
        for (i, space) in domain.spaces().enumerate() {
            if ids.insert(space.name(), i).is_some() {
                return Err(invalid(format!("ambiguous arity for {}", space.name())));
            }
        }
        Ok(Self(Arc::new(Parts { domain, rules: Vec::new(), ids })))
    }

    fn with_rules(mut self, rules: impl IntoIterator<Item = Rule>) -> Result<Self> {
        let rules = scoped(self.domain(), self.rules(), rules)?;
        if !rules.is_empty() {
            Arc::make_mut(&mut self.0).rules.extend(rules);
        }
        Ok(self)
    }

    pub fn domain(&self) -> &Set {
        &self.0.domain
    }

    fn has_statement(&self, name: Name) -> bool {
        self.0.ids.contains_key(&name)
    }

    /// Inverse of a statement permutation, indexed by domain position.
    fn ranks(&self, order: &[Name]) -> Result<Vec<usize>> {
        let mut ranks = vec![usize::MAX; self.0.ids.len()];
        for (rank, name) in order.iter().enumerate() {
            if let Some(&id) = self.0.ids.get(name) {
                ranks[id] = rank;
            }
        }
        if ranks.len() != order.len() || ranks.contains(&usize::MAX) {
            return Err(invalid("an order needs each statement exactly once"));
        }
        Ok(ranks)
    }

    /// Export one scoped channel for comparison with union-based schedulers.
    /// The individual reasons remain available through `rules`.
    pub fn channel(&self, kind: Kind) -> Relation {
        Relation::union_all(self.rules().iter().filter(|rule| rule.kind == kind).map(Rule::pairs))
    }

    pub fn rules(&self) -> &[Rule] {
        &self.0.rules
    }
}

// Kahn's algorithm. On failure, follow remaining predecessors to a concrete cycle.
fn order<T: Ord + Clone>(
    nodes: impl IntoIterator<Item = T>,
    edges: &[(T, T)],
) -> std::result::Result<Vec<T>, Vec<T>> {
    let mut incoming: BTreeMap<_, usize> = nodes.into_iter().map(|p| (p, 0)).collect();
    let mut outgoing = BTreeMap::new();
    for (a, b) in edges {
        outgoing.entry(a).or_insert_with(Vec::new).push(b);
        *incoming.get_mut(b).unwrap() += 1;
    }
    let mut ready: BTreeSet<_> =
        incoming.iter().filter(|(_, n)| **n == 0).map(|(p, _)| p.clone()).collect();
    let mut result = Vec::new();
    while let Some(p) = ready.pop_first() {
        for q in outgoing.get(&p).into_iter().flatten() {
            let degree = incoming.get_mut(*q).unwrap();
            *degree -= 1;
            if *degree == 0 {
                ready.insert((*q).clone());
            }
        }
        result.push(p);
    }
    let Some((mut p, _)) = incoming.iter().find(|(_, n)| **n > 0) else { return Ok(result) };
    let mut path = Vec::new();
    loop {
        if let Some(i) = path.iter().position(|x| x == p) {
            path.push(p.clone());
            path[i..].reverse();
            return Err(path.split_off(i));
        }
        path.push(p.clone());
        p = &edges.iter().find(|(a, b)| b == p && incoming[a] > 0).unwrap().0;
    }
}

impl Problem {
    /// Check causality of a supplied strict partial order on this domain.
    /// Supply all transitive pairs. Each original hard rule must hold even
    /// between otherwise unordered events. A missing pair returns a named
    /// [`Error::Violation`] with `unordered` distinguishing a tie from reversal.
    ///
    /// Causality alone permits an infinite stream ahead of a waiting event.
    /// Check progress separately, holding each parameter valuation fixed.
    ///
    /// ```
    /// use icosa::{Problem, Relation};
    /// let problem: Problem = "domain = { Work[i] : i >= 0; Done[] }
    ///     publish = { Work[0] -> Done[] }".parse()?;
    /// let order: Relation = "{ Work[i] -> Work[j] : 0 <= i < j;
    ///                          Work[i] -> Done[] : i >= 0 }".parse()?;
    /// problem.check_order(&order)?;
    /// let blocked = order.reverse().infinite_fibers()?;
    /// assert!(blocked.is_equal(&"{ Done[] }".parse()?)?);
    /// # Ok::<(), icosa::Error>(())
    /// ```
    pub fn check_order(&self, order: &Relation) -> Result<()> {
        inside(self.domain(), order, "order outside domain")?;
        order.check_strict_order()?;
        for rule in required(self.rules()) {
            if rule.pairs.is_subset(order)? {
                continue;
            }
            let reversed = rule.pairs.intersection(&order.reverse())?.sample()?;
            let missing = reversed.is_none();
            let pair = match reversed {
                Some(pair) => pair,
                None => rule.pairs.difference(order)?.sample()?.unwrap(),
            };
            let unordered = missing && pair.0 != pair.1;
            return Err(DependenceWitness::new(rule.name, pair).violation(unordered));
        }
        Ok(())
    }

    /// Check the clock symbolically for every parameter valuation.
    pub fn check_clock(&self, clock: Clock) -> Result<Schedule> {
        Schedule::from_clock(self, clock)
    }

    /// Solve with [`Solver::Shared`] and a reusable working set of exact distance ranges.
    pub fn shared_clock_cached(
        &self,
        options: &SharedOptions,
        cache: &mut SharedCache,
    ) -> Result<Schedule> {
        explain::search(Some("shared"), || {
            Ok(self.best_shared(options, &self.shared_goals(options)?, Some(cache))?.0)
        })
    }

    // Use all original scoped orders for validation, including edges between
    // components. A failed affine search is never a proof of a conflict.
    fn strict_ranking(&self, budget: usize) -> Result<bool> {
        let options = Pluto { budget, fusion: Fusion::Separate, ..Pluto::default() };
        let ranked =
            explain::search(None, || pluto::synthesize(self, &options, pluto::Rows::Pluto));
        match ranked {
            Ok(_) => Ok(true),
            Err(error) if ranking_gave_up(&error) => Ok(false),
            Err(error) => Err(error),
        }
    }
}

// A ranking search that stops inside the affine family or on its own `budget`
// decides nothing, and the caller can try another proof. Every other limit
// still fails the call. This covers the request allowance, simplex pivots,
// integer branches, the solver workspace and Presburger expansion.
fn ranking_gave_up(error: &Error) -> bool {
    use crate::LimitReason as Reason;
    const CAPS: &[Reason] = &[
        Reason::AffineRows,
        Reason::AffineRankBranches,
        Reason::ComponentDirections,
        Reason::ComponentRecursion,
    ];
    matches!(error, Error::Stalled | Error::Exhausted | Error::Unsupported(_))
        || error.hit_cap(CAPS)
}

impl Problem {
    fn admits(&self, options: &SharedOptions, clock: &Clock) -> bool {
        let names: Vec<_> = clock.order.iter().map(|&(name, _)| name).collect();
        self.ranks(&names).is_ok()
            && options.coefficients.contains(&clock.coefficients)
            && clock.order.iter().all(|(_, x)| (0..=i64::from(options.max_offset)).contains(x))
    }

    /// Optimize the edited problem. Among equal scores, prefer the old clock
    /// if still admissible. Explicit tie priorities apply to the retained
    /// offsets. Both the old and returned clocks use the current hard rules.
    ///
    /// This is an opt-in secondary objective. It does not minimize a distance
    /// between different clocks when a change is necessary. The search
    /// budget bounds optimization. A request also bounds the comparison.
    pub fn reschedule(
        &self,
        options: &SharedOptions,
        previous: &Clock,
    ) -> Result<(Schedule, ClockChange)> {
        let goals = self.shared_goals(options)?;
        let (selected, score) = self.best_shared(options, &goals, None)?;
        if selected.clock().as_ref() == Some(previous) {
            return Ok((selected, ClockChange::Retained));
        }
        if !self.admits(options, previous) {
            return Ok((selected, ClockChange::OutsideFamily));
        }
        let old = match self.check_clock(previous.clone()) {
            Ok(schedule) => schedule,
            Err(Error::Violation { rule, before, after, parameters, .. }) => {
                let edge = DependenceWitness::new(rule, (*before, *after, parameters));
                let edge = DependenceWitness { clock: Some(previous.clone()), ..edge };
                return Ok((selected, ClockChange::Violation(Box::new(edge))));
            }
            Err(error) => return Err(error),
        };
        let offsets: BTreeMap<_, _> = previous.order.iter().copied().collect();
        let offsets: Vec<_> = self.domain().spaces().map(|s| offsets[&s.name()]).collect();
        let (previous_score, retied) = self.rescore(options, &goals, previous, &offsets)?;
        if let Some(why) = ClockChange::improvement(previous_score, &score)? {
            return Ok((selected, why));
        }
        if let Some(clock) = retied {
            return Ok((self.check_clock(clock)?, ClockChange::TieOrder));
        }
        Ok((old, ClockChange::Retained))
    }
}

/// Access events mapped to storage locations. Give aliases the same coordinates.
/// By default an event is a statement instance and reads precede its modifications.
///
/// For explicit access sites supply both `sites` and `phases`. Events then carry
/// the site names, e.g. `Load[i] -> A[i]` with `Load[i] -> S[i]` and
/// `Load[i] -> [1]`. Phases compare lexicographically inside each instance.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Accesses {
    pub reads: Relation,
    pub must_writes: Relation,
    pub may_writes: Relation,
    pub kills: Relation,
    /// Locations defined at program entry.
    pub entry: Set,
    /// Locations observed after all events.
    pub exit: Set,
    /// Each named event mapped to its owning statement instance.
    pub sites: Relation,
    /// Each named event mapped to its phase inside that instance.
    pub phases: Relation,
}

/// Original access facts. Event identities survive in the flow and boundary
/// results. Scheduling requirements refer to distinct statement instances.
#[derive(Clone, Debug, PartialEq)]
pub struct Dependences {
    domain: Set,
    accesses: Accesses,
    flow: Flow,
    /// Read after write, write after read and write after write.
    rules: [Rule; 3],
    live_out: Relation,
    killed_exit: Set,
    missing_entry: Set,
    ambiguous: Relation,
    visited_pairs: usize,
}
