//! Search affine outer clocks. Check the result against the original pairs.
mod cache;
mod change;
mod enumerate;
use super::loops::{Clock, dot};
use super::{Goals, Kind, Problem, Schedule, SoftGoal, Times, explain, goals};
use crate::algebra::{Side, Sign, Space, lex_not_after, where_signs};
use crate::solver::{Formula, Network};
use crate::{Affine, Cap, Error, Int, Name, Result, invalid};
use cache::Projections;
pub use cache::SharedCache;
pub use change::ClockChange;
use num_traits::Zero;
use std::collections::BTreeMap;

fn gap(coefficients: &[i64], a: &Space, b: &Space) -> Affine {
    dot(coefficients, Side::Output, b.arity()) - dot(coefficients, Side::Input, a.arity())
}

/// Search settings. Each preference contributes its weight once per missed alignment or per
/// tick of worst-case distance.
#[derive(Clone, Debug, PartialEq, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SharedOptions {
    pub coefficients: Vec<Vec<i64>>,
    pub max_offset: u32,
    pub budget: usize,
    pub goals: Goals,
    /// The name, priority and weight of soft rules, in place of their default ones. The lowest
    /// priority wins, and a zero weight disables the rule. Tiers in `goals` exclude weights.
    pub weights: Vec<(Name, u32, u32)>,
}

impl Default for SharedOptions {
    fn default() -> Self {
        Self {
            coefficients: vec![vec![1]],
            max_offset: 4,
            budget: 100_000,
            goals: Goals::new(),
            weights: Vec::new(),
        }
    }
}

// offset[target] >= offset[source] + distance
#[derive(PartialEq, Eq, PartialOrd, Ord)]
struct Edge(usize, usize, Int);

#[derive(Clone, PartialOrd, Ord, PartialEq, Eq)]
pub(super) enum Cost {
    Finite(Int),
    Infinite,
}
pub(super) type Score = BTreeMap<u32, (Int, Cost)>;

struct Preference {
    kind: Kind,
    priority: u32,
    weight: u32,
    edges: Vec<Edge>,
    unbounded: bool,
}

impl Preference {
    /// The worst distance when `shift` moves each edge. An alignment costs one for any miss, and
    /// a rule without a finite bound always costs one.
    fn cost(&self, shift: impl Fn(usize, usize) -> i64) -> Int {
        if self.unbounded {
            return Int::ONE;
        }
        let distances = self.edges.iter().map(|Edge(a, b, d)| d + shift(*a, *b));
        let worst = distances.fold(Int::ZERO, Int::max);
        if self.kind == Kind::Align { Int::from(!worst.is_zero()) } else { worst }
    }

    /// The least and greatest cost over offsets from zero through `max`.
    fn range(&self, max: u32) -> (Int, Int) {
        let span = |a: usize, b: usize| if a == b { 0 } else { i64::from(max) };
        (self.cost(|a, b| -span(a, b)), self.cost(span))
    }

    fn constrain(&self, limit: &Int, graph: &mut Graph) {
        if self.unbounded || (self.kind == Kind::Align && !limit.is_zero()) {
            return;
        }
        for Edge(a, b, d) in &self.edges {
            graph.add(*a, *b, &(d - limit));
        }
    }

    fn charge(&self, score: &mut Score, cost: &Int, affine: bool) {
        let (dropped, total) =
            score.entry(self.priority).or_insert_with(|| (Int::ZERO, Cost::Finite(Int::zero())));
        if self.unbounded && self.kind == Kind::Near {
            if affine {
                *dropped += self.weight;
            } else {
                *total = Cost::Infinite;
            }
        } else if let Cost::Finite(sum) = total {
            *sum += cost * self.weight;
        }
    }
}

// Arithmetic outside the offset box is saturated only after comparison
// against its full width. One step beyond the box proves infeasibility.
pub(super) struct Graph {
    network: Network,
    max: i64,
}

impl Graph {
    pub(super) fn new(count: usize, max: u32) -> Self {
        Self { network: Network::new(count), max: max.into() }
    }

    pub(super) fn add(&mut self, a: usize, b: usize, d: &Int) {
        if *d > Int::from(-self.max) {
            let weight = i64::try_from(d).unwrap_or(i64::MAX);
            self.network.add(a, b, weight.min(self.max + 1));
        }
    }

    /// The statements of one positive cycle, when the offsets are infeasible.
    pub(super) fn cycle(&self) -> Option<Vec<usize>> {
        self.network.positive_cycle()
    }

    pub(super) fn solve(&self) -> Result<Option<Vec<i64>>> {
        crate::runtime::charge(crate::Work::Feasibility, 1)?;
        let Some(values) = self.network.solve() else { return Ok(None) };
        Ok(values.into_iter().map(|x| i64::try_from(x).ok().filter(|&v| v <= self.max)).collect())
    }
}

pub(super) struct Search {
    affine: bool,
    hard: Vec<Edge>,
    preferences: Vec<Preference>,
    max: u32,
}

impl Search {
    pub(super) fn new(max: u32) -> Self {
        Self { affine: true, hard: Vec::new(), preferences: Vec::new(), max }
    }
    pub(super) fn require(&mut self, a: usize, b: usize, d: Int) {
        self.hard.push(Edge(a, b, d));
    }

    // One ceiling per rule across all statement pairs.
    pub(super) fn prefer(
        &mut self,
        kind: Kind,
        (priority, weight): (u32, u32),
        distances: impl IntoIterator<Item = (usize, usize, crate::solver::Bounds)>,
    ) {
        let mut pref = Preference { kind, priority, weight, edges: vec![], unbounded: false };
        for (a, b, bounds) in distances {
            if let (Some(lo), Some(hi)) = (bounds.min, bounds.max) {
                pref.edges.extend([Edge(a, b, -lo), Edge(b, a, hi)]);
            } else {
                pref.unbounded = true;
            }
        }
        // Both orientations already contribute both signs. A mirrored
        // copy inside a rule must not introduce another branch or weight.
        pref.edges.sort_unstable();
        pref.edges.dedup();
        self.preferences.push(pref);
    }

    pub(super) fn fit(
        mut self,
        count: usize,
        budget: &mut usize,
    ) -> Result<Option<(Score, Vec<i64>)>> {
        let mut best = None;
        self.optimize(count, budget, &mut best, |_, offsets| Some(offsets))?;
        Ok(best)
    }

    fn feasible(
        &self,
        graph: &mut Graph,
        limits: &[Int],
        budget: &mut usize,
    ) -> Result<Option<Vec<i64>>> {
        *budget = budget.checked_sub(1).ok_or(Error::cap(Cap::ClockFeasibilityChecks))?;
        graph.network.clear();
        for Edge(a, b, d) in &self.hard {
            graph.add(*a, *b, d);
        }
        for (p, limit) in self.preferences.iter().zip(limits) {
            p.constrain(limit, graph);
        }
        graph.solve()
    }

    fn realized(&self, offsets: &[i64]) -> Vec<Int> {
        self.preferences.iter().map(|p| p.cost(|a, b| offsets[a] - offsets[b])).collect()
    }

    fn score(&self, limits: &[Int]) -> Score {
        let mut score = Score::new();
        for (p, limit) in self.preferences.iter().zip(limits) {
            p.charge(&mut score, limit, self.affine);
        }
        score
    }

    // A tight hard cycle must tie in every feasible assignment.
    fn order(
        &self,
        names: &[Name],
        offsets: &[i64],
        priority: &[usize],
    ) -> Option<Vec<(Name, i64)>> {
        let tight = self
            .hard
            .iter()
            .filter(|Edge(a, b, d)| a != b && *d == Int::from(offsets[*b] - offsets[*a]));
        let ties: Vec<_> = tight.map(|Edge(a, b, _)| (*a, *b)).collect();
        let ranks = goals::ranks(offsets.len(), &ties, priority)?;
        Some(ranks.into_iter().map(|i| (names[i], offsets[i])).collect())
    }

    /// Replace `best` by a cheaper clock with this slope, if any.
    fn improve(
        &mut self,
        best: &mut Option<(Score, Clock)>,
        slope: &[i64],
        names: &[Name],
        priority: &[usize],
        budget: &mut usize,
    ) -> Result<()> {
        self.optimize(names.len(), budget, best, |search, offsets| {
            let order = search.order(names, &offsets, priority)?;
            Some(Clock { coefficients: slope.to_vec(), order })
        })
    }

    /// The score of a checked clock, and the clock with ties in the requested order if that
    /// differs. Compare symbolic tick costs: a count of occupied steps can hide arbitrary
    /// gaps between consecutive events of an instantiated schedule.
    fn rescore(
        &self,
        clock: &Clock,
        offsets: &[i64],
        names: &[Name],
        priority: &[usize],
    ) -> (Score, Option<Clock>) {
        let score = self.score(&self.realized(offsets));
        if priority.is_empty() {
            return (score, None);
        }
        let order = self.order(names, offsets, priority).expect("a checked clock orders its ties");
        let retied = Clock { coefficients: clock.coefficients.clone(), order };
        (score, (retied.order != clock.order).then_some(retied))
    }

    // Feasibility is monotone in the vector of per-rule cost ceilings.
    // A feasible lower corner is optimal throughout its box. An infeasible
    // upper corner discards the whole box. Split only unresolved costs.
    fn optimize<T>(
        &mut self,
        count: usize,
        budget: &mut usize,
        best: &mut Option<(Score, T)>,
        build: impl Fn(&Self, Vec<i64>) -> Option<T>,
    ) -> Result<()> {
        // Split equally weighted rules by their constraints, independently
        // of input order and the direction in which proximity was written.
        let key = |p: &Preference| {
            (p.priority, std::cmp::Reverse(p.weight), p.kind == Kind::Near, p.unbounded)
        };
        self.preferences.sort_by(|a, b| key(a).cmp(&key(b)).then_with(|| a.edges.cmp(&b.edges)));
        let ranges =
            self.preferences.iter().map(|p| p.range(self.max)).unzip::<_, _, Vec<_>, Vec<_>>();
        // Only edge weights and active preferences change between probes.
        let mut graph = Graph::new(count, self.max);
        let mut pending = vec![ranges];
        while let Some((mut lo, mut hi)) = pending.pop() {
            let score = self.score(&lo);
            if best.as_ref().is_some_and(|(s, _)| *s <= score) {
                continue;
            }
            let mut witness = self.feasible(&mut graph, &lo, budget)?;
            if witness.is_none() && lo != hi {
                witness = self.feasible(&mut graph, &hi, budget)?;
            }
            let Some(offsets) = witness else { continue };
            let actual = self.realized(&offsets);
            let candidate = self.score(&actual);
            if best.as_ref().is_none_or(|(s, _)| candidate < *s) {
                let Some(solution) = build(self, offsets) else { return Ok(()) };
                *best = Some((candidate, solution));
            }
            // Split a ceiling that the witness exceeds. It exceeds none at a feasible lower corner.
            let Some(i) = lo.iter().zip(&actual).position(|(l, x)| l < x) else { continue };
            let mid = (&lo[i] + &actual[i]) >> 1usize;
            let start = lo.clone();
            lo[i] = &mid + 1;
            pending.push((lo, hi.clone()));
            hi[i] = mid;
            pending.push((start, hi));
        }
        Ok(())
    }
}

impl Problem {
    /// Visit every legal clock of a finite family with its times, both checked against the
    /// original rules. The slopes come in the order of `family`. The least offset is zero,
    /// since a common shift changes no order. Soft goals do not select clocks.
    ///
    /// Each order of the statements at each offset takes one unit of `family.budget`.
    /// [`Error::Limit`] when it runs out. An error of `visit` ends the walk.
    ///
    /// ```
    /// use icosa::{Problem, schedule::SharedOptions};
    ///
    /// let problem: Problem = "domain={A[i]; B[i]}\nread={A[i]->B[i]}".parse()?;
    /// let family = SharedOptions { max_offset: 1, ..SharedOptions::default() };
    /// let mut clocks = Vec::new();
    /// problem.shared_clocks(&family, |clock, _| {
    ///     clocks.push(clock.order.clone());
    ///     Ok(())
    /// })?;
    /// let clock = |b| vec![("A".into(), 0), ("B".into(), b)];
    /// assert!(clocks.contains(&clock(0)) && clocks.contains(&clock(1)));
    /// # Ok::<(), icosa::Error>(())
    /// ```
    pub fn shared_clocks(
        &self,
        family: &SharedOptions,
        mut visit: impl FnMut(&Clock, &Times) -> Result<()>,
    ) -> Result<()> {
        let mut required = self.shared_goals(family)?;
        required.objectives.retain(|(kind, ..)| *kind == Kind::Before);
        let names = self.clock_names();
        let ids = goals::ranks(names.len(), &[], &required.priority).unwrap();
        let mut budget = family.budget;
        for slope in &family.coefficients {
            let Some(search) =
                self.constraints(slope, family, &required, &mut Projections::default())?
            else {
                continue;
            };
            search.visit(slope, &names, &ids, &mut budget, |clock, ranks| {
                let times = clock.times(self, ranks)?;
                times.check(self.rules())?;
                visit(&clock, &times)
            })?;
        }
        Ok(())
    }

    /// The preferences that a search of `family` scores, with their priorities and weights.
    /// [`Error::Invalid`] if a goal does not fit the rules.
    ///
    /// ```
    /// use icosa::{Problem, schedule::SharedOptions};
    /// let problem: Problem = "domain={A[]; B[]}\nflow={A[]->B[]}\nnear={A[]~B[]}".parse()?;
    /// let weights = vec![("near".into(), 1, 3)];
    /// let family = SharedOptions { weights, ..SharedOptions::default() };
    /// let goals = problem.soft_goals(&family)?;
    /// assert_eq!(goals.len(), 1);
    /// assert_eq!((goals[0].priority, goals[0].weight), (1, 3));
    /// # Ok::<(), icosa::Error>(())
    /// ```
    pub fn soft_goals(&self, family: &SharedOptions) -> Result<Vec<SoftGoal>> {
        let scored = self.shared_goals(family)?.objectives.into_iter();
        let soft = scored.filter(|(kind, ..)| *kind != Kind::Before);
        let goal = |(kind, rule, (priority, weight))| SoftGoal { rule, kind, priority, weight };
        Ok(soft.map(goal).collect())
    }

    pub(super) fn shared_goals(&self, strategy: &SharedOptions) -> Result<goals::Resolved> {
        if strategy.goals.explicit() && !strategy.weights.is_empty() {
            return Err(invalid("choose either goal tiers or weights"));
        }
        strategy.goals.resolve(self.domain(), self.rules())?.reweigh(&strategy.weights)
    }

    /// Optimize worst-case tick gaps over a finite family of shared clocks.
    /// [`Error::Exhausted`] rules out only this family. A limit leaves the result undecided.
    pub(super) fn shared(&self, options: &SharedOptions) -> Result<Schedule> {
        Ok(self.best_shared(options, &self.shared_goals(options)?, None)?.0)
    }

    /// Solve with [`Solver::Shared`](super::Solver::Shared) and a reusable working set of
    /// exact distance ranges.
    pub fn shared_clock_cached(
        &self,
        options: &SharedOptions,
        cache: &mut SharedCache,
    ) -> Result<Schedule> {
        explain::search(Some("shared"), || {
            Ok(self.best_shared(options, &self.shared_goals(options)?, Some(cache))?.0)
        })
    }

    /// The checked optimum with its score. A failure leaves the cache as it is.
    fn best_shared(
        &self,
        options: &SharedOptions,
        goals: &goals::Resolved,
        cache: Option<&mut SharedCache>,
    ) -> Result<(Schedule, Score)> {
        let (clock, next, score) = self.search(options, goals, cache.as_deref())?;
        let schedule = self.check_clock(clock)?;
        if let Some(cache) = cache {
            *cache = next;
        }
        Ok((schedule, score))
    }

    fn clock_names(&self) -> Vec<Name> {
        self.domain().spaces().map(Space::name).collect()
    }

    fn constraints(
        &self,
        slope: &[i64],
        strategy: &SharedOptions,
        goals: &goals::Resolved,
        projections: &mut Projections<'_>,
    ) -> Result<Option<Search>> {
        let mut search = Search { affine: false, ..Search::new(strategy.max_offset) };
        for &(kind, ref rule, cost) in &goals.objectives {
            let mut soft = vec![];
            for distance in projections.ranges(&rule.search_pairs(), slope)? {
                let (a, b, pairs, bounds, delta) = distance;
                let Some(bounds) = bounds else { continue };
                let (i, j) = (self.0.ids[&a.name()], self.0.ids[&b.name()]);
                if kind == Kind::Before {
                    let Some(min) = bounds.min else { return Ok(None) };
                    if i == j
                        && min.is_zero()
                        && where_signs(pairs, [(delta, Sign::Zero)])?
                            .and(&lex_not_after(a.arity()))?
                            .sample()?
                            .is_some()
                    {
                        return Ok(None);
                    }
                    search.require(i, j, -min);
                } else {
                    soft.push((i, j, bounds));
                }
            }
            if kind != Kind::Before {
                search.prefer(kind, cost, soft);
            }
        }
        Ok(Some(search))
    }

    fn search(
        &self,
        strategy: &SharedOptions,
        goals: &goals::Resolved,
        previous: Option<&SharedCache>,
    ) -> Result<(Clock, SharedCache, Score)> {
        let mut projections = Projections { previous, ..Projections::default() };
        let names = self.clock_names();
        let mut budget = strategy.budget;
        let mut best = None;
        for slope in &strategy.coefficients {
            if let Some(mut search) = self.constraints(slope, strategy, goals, &mut projections)? {
                search.improve(&mut best, slope, &names, &goals.priority, &mut budget)?;
            }
            let free = |(_, total): &(Int, Cost)| *total == Cost::Finite(Int::ZERO);
            if best.as_ref().is_some_and(|(score, _)| score.values().all(free)) {
                break;
            }
        }
        best.map(|(score, clock)| (clock, projections.next, score)).ok_or(Error::Exhausted)
    }

    fn rescore(
        &self,
        strategy: &SharedOptions,
        goals: &goals::Resolved,
        clock: &Clock,
        offsets: &[i64],
    ) -> Result<(Score, Option<Clock>)> {
        let search = self
            .constraints(&clock.coefficients, strategy, goals, &mut Projections::default())?
            .expect("a checked clock satisfies its order constraints");
        Ok(search.rescore(clock, offsets, &self.clock_names(), &goals.priority))
    }
}
