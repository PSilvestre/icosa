//! Seeded reachability through guarded reads, from reader to source.
mod boxed;

use crate::algebra::{
    COALESCE_PAIRS, Closure, Pieces, Relation, Scope, Set, Side, Space, Union, aligned,
    outputs_from, rename,
};
use crate::runtime::{self, Traversal};
use crate::solver::{Formula, components, optional_proof};
use crate::{Name, Result, Work, invalid};
use std::collections::{BTreeMap, BTreeSet};

/// A prepared graph of logical reads over declared tuple spaces.
///
/// Each edge points from a reader instance to a point it needs. Keep the
/// graph for repeated queries with different seeds.
///
/// ```
/// use icosa::algebra::Demand;
/// let domain = "{ Y[i] : 0<=i<8; X[i] : 0<=i<8 }".parse()?;
/// let reads = "{ Y[i] -> X[i]; X[i] -> X[i-1] }".parse()?;
/// let graph = Demand::new(&domain, &reads)?;
/// let needed = graph.solve(&"{ Y[3] }".parse()?, 10_000)?;
/// assert!(needed.is_exact());
/// assert!(needed.points().is_equal(&"{ Y[3]; X[i] : 0<=i<=3 }".parse()?)?);
/// # Ok::<(), icosa::Error>(())
/// ```
#[derive(Debug)]
pub struct Demand {
    scope: Scope,
    groups: Vec<Component>,
    parameters: Vec<Name>,
}

/// A closed set containing all demanded points. Inspect precision before
/// using membership as proof that a particular point is required.
#[derive(Debug)]
pub struct DemandResult {
    scope: Scope,
    points: Set,
    uncertain: BTreeMap<Space, DemandStatus>,
}

/// Precision of a demand answer on one space.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum DemandStatus {
    /// Exactly the required points, with at least one point.
    Exact,
    /// No seed can reach this space.
    Empty,
    /// The answer includes contributions from a conservative reader.
    Cover,
    /// The local search ran out of budget and retained the entire declaration.
    Unknown,
}

#[derive(Default, Debug)]
struct Component {
    spaces: Vec<Space>,
    internal: Relation,
    outgoing: Relation,
}

impl Demand {
    /// Clip both endpoints to their declared domains. Reject unknown spaces.
    pub fn new(declared: &Set, reads: &Relation) -> Result<Self> {
        Self::from_scope(&Scope::new(declared)?, reads)
    }

    /// Reuse prepared endpoint guards across graphs. Each graph keeps its own parameters.
    pub fn from_scope(scope: &Scope, reads: &Relation) -> Result<Self> {
        Self::prepare(scope.clone(), scope.scoped_reads(reads)?)
    }

    fn prepare(scope: Scope, mut reads: Relation) -> Result<Self> {
        runtime::check()?;
        Traversal::default().add(scope.spaces().len() + reads.0.len())?;
        let ids: BTreeMap<_, _> = scope.spaces().enumerate().map(|(i, s)| (s, i)).collect();
        reads.0.retain(|_, f| !f.clauses().is_empty());
        let edges = reads.0.keys().map(|(a, b)| (ids[a], ids[b]));
        let order = components(ids.len(), edges);
        let owner = |s: &Space| order[ids[s]];
        let mut groups = Vec::new();
        groups.resize_with(order.iter().max().map_or(0, |i| i + 1), Component::default);
        for s in scope.spaces() {
            groups[owner(s)].spaces.push(s.clone());
        }
        for ((a, b), f) in reads.0 {
            let component = &mut groups[owner(&a)];
            let edges = if owner(&a) == owner(&b) {
                &mut component.internal
            } else {
                &mut component.outgoing
            };
            if edges.0.is_empty() {
                edges.1.clone_from(&reads.1);
            }
            edges.0.insert((a, b), f);
        }
        Ok(Self { scope, groups, parameters: reads.1 })
    }

    /// The induced subgraph. Paths cannot pass through omitted spaces.
    /// Supply the points read at its boundary as seeds.
    pub fn within(&self, retain: impl Fn(&Space) -> bool) -> Result<Self> {
        let scope = self.scope.selected(retain)?;
        let mut reads = Union(Pieces::new(), self.parameters.clone());
        let mut visits = Traversal::default();
        for group in &self.groups {
            for edges in [&group.internal, &group.outgoing] {
                for ((a, b), f) in &edges.0 {
                    visits.step()?;
                    if scope.contains_space(a) && scope.contains_space(b) {
                        reads.0.insert((a.clone(), b.clone()), f.clone());
                    }
                }
            }
        }
        Self::prepare(scope, reads)
    }

    /// Propagate seeds inside the declarations, including the seeds themselves.
    /// Each active cyclic component receives its own work allowance and the
    /// same limit on pieces and comparisons per frontier update. On local
    /// exhaustion retain its declaration and continue to its sources.
    /// An enclosing [`crate::Request`] limits the entire query.
    pub fn solve(&self, seeds: &Set, budget: usize) -> Result<DemandResult> {
        runtime::check()?;
        let mut points = self.scope.intersect(seeds)?;
        points.1 = aligned(&points.1, &self.parameters);
        let mut result =
            DemandResult { scope: self.scope.clone(), points, uncertain: BTreeMap::new() };
        let mut visits = Traversal::default();
        for group in &self.groups {
            visits.add(group.spaces.len())?;
            group.propagate(&mut result, budget)?;
        }
        Ok(result)
    }
}

impl Component {
    fn propagate(&self, result: &mut DemandResult, budget: usize) -> Result<()> {
        let mut local = result.points.with_pieces(Pieces::new());
        for space in &self.spaces {
            if let Some(points) = result.points.0.remove(space) {
                local.0.insert(space.clone(), points.canonical());
            }
        }
        if local.0.is_empty() {
            return Ok(());
        }
        let uncertain = self.close(&mut local, result, budget)?;
        let arrivals = self.outgoing.image(&local)?;
        result.points.0.extend(local.0);
        for (space, points) in arrivals.0 {
            if uncertain {
                if points.sample()?.is_none() {
                    continue;
                }
                result.uncertain.insert(space.clone(), DemandStatus::Cover);
            }
            result.points.0.entry(space).or_default().append(points);
        }
        Ok(())
    }

    fn close(&self, local: &mut Set, result: &mut DemandResult, budget: usize) -> Result<bool> {
        let uncertain = self.spaces.iter().any(|s| result.uncertain.contains_key(s));
        if self.internal.0.is_empty() || local.is_empty()? {
            return Ok(uncertain);
        }
        let solved = runtime::with_budget(budget, || self.saturate(local, budget))?;
        if solved != Some(true) {
            for s in &self.spaces {
                local.0.insert(s.clone(), result.scope.declared(s).clone());
                result.uncertain.insert(s.clone(), DemandStatus::Unknown);
            }
            return Ok(true);
        }
        if uncertain {
            for s in &self.spaces {
                result.uncertain.insert(s.clone(), DemandStatus::Cover);
            }
        }
        Ok(uncertain)
    }

    // A return path is useful whenever its space receives new points.
    // Always propagate ordinary edges too, including across nested loops.
    fn saturate(&self, known: &mut Set, budget: usize) -> Result<bool> {
        let allowance = budget / 2;
        let mut shortcuts =
            runtime::with_budget(allowance, || optional_proof(self.shortcuts(known, allowance)))?
                .flatten();
        let mut frontier = known.clone();
        loop {
            runtime::charge(Work::Region, 1)?;
            if let Some(paths) = &shortcuts {
                let extra = paths.image(&frontier).and_then(|points| {
                    if points.0.is_empty() {
                        return Ok(Some(points));
                    }
                    known.try_extend(&points, allowance)
                });
                if let Some(skipped) = optional_proof(extra)? {
                    for (space, points) in skipped.0 {
                        frontier.0.entry(space).or_default().append(points);
                    }
                } else {
                    shortcuts = None;
                }
            }
            let arrived = self.internal.image(&frontier)?;
            let Some(mut delta) = known.try_extend(&arrived, budget)? else { return Ok(false) };
            delta.0.retain(|_, points| !points.clauses().is_empty());
            if delta.0.is_empty() {
                return Ok(true);
            }
            frontier = delta;
        }
    }

    fn shortcuts(&self, seeds: &Set, budget: usize) -> Result<Option<Relation>> {
        if self.spaces.len() == 1 {
            return Closure::try_exact(&self.internal, budget);
        }
        let Some(pivot) = seeds.spaces().next() else { return Ok(None) };
        let Some(loops) = Closure::returns(&self.internal, pivot, budget)? else { return Ok(None) };
        if loops.0.len() <= 1 {
            return Closure::try_exact(&loops, budget);
        }
        let mut paths = loops.with_pieces(Pieces::new());
        for (pair, steps) in loops.simplify()?.0 {
            for row in steps.clauses() {
                if let Some(jump) = super::convex::straight(row, pair.0.arity()) {
                    paths.0.entry(pair.clone()).or_default().union(&jump);
                }
            }
        }
        Ok((!paths.0.is_empty()).then_some(paths))
    }
}

impl DemandResult {
    /// A subset of the declarations containing every reachable point.
    pub fn points(&self) -> &Set {
        &self.points
    }

    /// Whether all components finished without widening.
    pub fn is_exact(&self) -> bool {
        self.uncertain.is_empty()
    }

    /// Precision on one declared tuple space.
    pub fn status(&self, space: &Space) -> Result<DemandStatus> {
        if !self.scope.contains_space(space) {
            return Err(invalid("undeclared demand space"));
        }
        if let Some(points) = self.points.0.get(space)
            && points.sample()?.is_some()
        {
            return Ok(self.uncertain.get(space).copied().unwrap_or(DemandStatus::Exact));
        }
        Ok(DemandStatus::Empty)
    }

    /// Restore a source's full declaration if a physical read can escape
    /// its candidate. Recheck the reads of every restored source in turn.
    /// Candidates must contain the demand and stay within the declarations.
    /// Physical reads are interpreted within the original declarations.
    pub fn validate(&self, candidates: &Set, physical: &Relation) -> Result<Set> {
        if !self.points.is_subset(candidates)? || !self.scope.covers(candidates)? {
            return Err(invalid("candidates must cover demand within declared domains"));
        }
        let reads = self.scope.scoped_reads(physical)?;
        let mut kept = candidates.clone();
        kept.1 = aligned(&kept.1, &aligned(&self.points.1, &reads.1));
        let mut pending: BTreeSet<_> = reads.0.keys().map(|(reader, _)| reader).collect();
        let empty = Formula::default();
        let mut visits = Traversal::default();
        while let Some(reader) = pending.pop_first() {
            for (source, pairs) in outputs_from(&reads.0, reader) {
                visits.step()?;
                let full = self.scope.declared(source);
                let allowed = kept.0.get(source).unwrap_or(&empty);
                if allowed == full {
                    continue;
                }
                let active = kept.0.get(reader).unwrap_or(&empty);
                let guard = rename(allowed, Side::Input, Side::Output);
                let mut budget = COALESCE_PAIRS;
                let used = pairs.clip(&[active], &mut budget)?;
                if !reads_inside(&used, reader, &guard)? {
                    kept.0.insert(source.clone(), full.clone());
                    pending.insert(source);
                }
            }
        }
        Ok(kept)
    }
}

// Eliminate the reader before splitting a union of quantified guards.
// Either representation can answer the same containment question.
fn reads_inside(used: &Formula, reader: &Space, guard: &Formula) -> Result<bool> {
    if guard.clauses().len() > 1
        && used.variables().chain(guard.variables()).any(crate::name::Var::is_local)
        && let Some(inside) = optional_proof(
            used.clone()
                .project(Side::Input.vars(reader.arity()))
                .and_then(|range| range.is_subset(guard))
                .map(Some),
        )?
    {
        return Ok(inside);
    }
    used.is_subset(guard)
}
