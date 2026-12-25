//! Recover a closed walk from strict edges and replay it against named rules.
use super::{DependenceWitness, Problem};
use crate::algebra::{Pair, Side, Walk, WalkSearch, bind, coordinates};
use crate::runtime::{self, Traversal};
use crate::schedule::{explain, pluto, required};
use crate::solver::{Atom, Formula};
use crate::{
    AffineOptions, Closure, Error, Fusion, Kind, Name, Point, Relation, Result, Rule, Set, Values,
    invalid,
};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

/// The first walks tried in every component, in edges.
const SHORT_WALK: usize = 4;

/// A statement graph can be cyclic even when its instances are ordered.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CycleAnalysis {
    /// A concrete contradiction at one complete parameter binding.
    Cycle(CycleProof),
    /// No strict instance cycle at any binding extending the supplied values.
    /// This does not imply the existence of an affine schedule.
    Acyclic,
    /// Neither a checked witness nor a proof of absence within the search budget.
    Inconclusive,
}

impl CycleAnalysis {
    /// Diagnostic work allowance used by replay and Python.
    pub const DEFAULT_BUDGET: usize = 65_536;
}

/// A simple instance cycle. Each edge is necessary in the reduced problem.
/// Other cycles or rule names can prove the same conflict in the original.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CycleProof(Vec<DependenceWitness>);

impl CycleProof {
    /// Nonempty, in traversal order, all at the same parameter binding.
    pub fn witnesses(&self) -> &[DependenceWitness] {
        &self.0
    }

    /// Only the cycle's concrete instances and named strict edges.
    /// Each point is a source exactly once. No parameters remain.
    pub fn problem(&self) -> Result<Problem> {
        let mut domain = BTreeMap::<_, Formula>::new();
        let mut rules = BTreeMap::<_, BTreeMap<_, Formula>>::new();
        let mut visits = Traversal::default();
        for edge in self.witnesses() {
            let (a, b) = (&edge.before, &edge.after);
            visits.add(1 + a.coordinates.len() + b.coordinates.len())?;
            let point = coordinates(a, Side::Input).collect();
            domain.entry(a.space.clone()).or_default().push_clause(point);
            let (key, pair) = concrete(a, b);
            let pairs = rules.entry(edge.rule).or_default();
            pairs.entry(key).or_default().push_clause(pair);
        }
        let rules = rules
            .into_iter()
            .map(|(name, pairs)| Rule::before(name, Relation::derived(pairs, &[])));
        Problem::new(Set::derived(domain, &[]), rules)
    }
}

/// The spaces and coordinates of one concrete edge.
fn concrete(before: &Point, after: &Point) -> (Pair, Vec<Atom>) {
    let atoms = coordinates(before, Side::Input).chain(coordinates(after, Side::Output));
    ((before.space.clone(), after.space.clone()), atoms.collect())
}

impl Problem {
    /// Seek a strict cycle at any binding consistent with `fixed`.
    ///
    /// The local work budget covers all proof attempts and bounds expansion.
    /// Exhaustion returns [`CycleAnalysis::Inconclusive`]. So does an affine
    /// ranking that stalls or spends its own share of the budget. An enclosing
    /// [`crate::Request`] still charges this work and propagates interruptions.
    /// A fixed solver cap inside the ranking, such as simplex pivots, integer
    /// branches or the solver workspace, returns [`crate::Error::Limit`].
    /// Use [`Self::diagnose_cycle`] for exhaustive finite enumeration at a
    /// complete binding and minimization by rule name.
    pub fn analyze_cycle(&self, fixed: &Values, budget: usize) -> Result<CycleAnalysis> {
        let result = runtime::with_budget(budget, || self.analyze(fixed, budget))?;
        Ok(result.unwrap_or(CycleAnalysis::Inconclusive))
    }

    fn analyze(&self, fixed: &Values, budget: usize) -> Result<CycleAnalysis> {
        let mut names = BTreeSet::from_iter(self.domain().parameters().iter().copied());
        let mut visits = Traversal::default();
        for rule in self.rules() {
            visits.step()?;
            names.extend(rule.pairs().parameters());
        }
        if let Some(name) = fixed.keys().find(|k| !names.contains(k)) {
            return Err(invalid(format!("unknown parameter {name}")));
        }
        let strict = self.strict_at(fixed)?;
        match strict.prove(budget)? {
            Walk::Cycle(points, mut params) => {
                params.extend(fixed.clone());
                for name in names {
                    params.entry(name).or_default();
                }
                self.check_cycle(&points, &params).map(CycleAnalysis::Cycle)
            }
            Walk::Acyclic => Ok(CycleAnalysis::Acyclic),
            Walk::Inconclusive => Ok(CycleAnalysis::Inconclusive),
        }
    }

    fn strict_at(&self, fixed: &Values) -> Result<Self> {
        let mut orders = self.orders(|_| true);
        if !fixed.is_empty() {
            let parts = Arc::make_mut(&mut orders.0);
            parts.domain = parts.domain.bind(fixed)?;
            for rule in &mut parts.rules {
                rule.pairs = Arc::new(rule.pairs.bind(fixed)?);
            }
        }
        Ok(orders)
    }

    fn prove(&self, budget: usize) -> Result<Walk> {
        let Some(blocks) = Closure::cycle_components(self.channel(Kind::Before), budget)? else {
            return Ok(Walk::Inconclusive);
        };
        let mut pending = Vec::new();
        // Search all components for short contradictions before spending
        // the allowance on a ranking or deeper paths in any one component.
        for block in &blocks {
            let mut search = WalkSearch::new(block, budget)?;
            match search.advance(SHORT_WALK)? {
                found @ Walk::Cycle(..) => return Ok(found),
                Walk::Inconclusive => pending.push((block, search)),
                Walk::Acyclic => (),
            }
        }
        if pending.is_empty() || self.strict_ranking(budget)? {
            return Ok(Walk::Acyclic);
        }
        let mut result = Walk::Acyclic;
        for (block, mut search) in pending {
            match search.advance(usize::MAX)? {
                found @ Walk::Cycle(..) => return Ok(found),
                Walk::Inconclusive if Closure::try_has_cycle(block, budget)? != Some(false) => {
                    result = Walk::Inconclusive;
                }
                _ => (),
            }
        }
        Ok(result)
    }

    // Use all original scoped orders for validation, including edges between
    // components. A failed affine search is never a proof of a conflict.
    fn strict_ranking(&self, budget: usize) -> Result<bool> {
        let options =
            AffineOptions { budget, fusion: Fusion::Separate, ..AffineOptions::default() };
        let ranked =
            explain::search(None, || pluto::synthesize(self, &options, pluto::Rows::Pluto));
        match ranked {
            Ok(_) => Ok(true),
            Err(error) if ranking_gave_up(&error) => Ok(false),
            Err(error) => Err(error),
        }
    }

    fn check_cycle(&self, points: &[Point], params: &Values) -> Result<CycleProof> {
        let mut visits = Traversal::default();
        let edges = points.iter().zip(points.iter().cycle().skip(1));
        let witnesses = edges.map(|(before, after)| {
            let rule = self.original_edge(before, after, params, &mut visits)?;
            Ok(DependenceWitness::new(rule, (before.clone(), after.clone(), params.clone())))
        });
        witnesses.collect::<Result<_>>().map(CycleProof)
    }

    fn original_edge(
        &self,
        before: &Point,
        after: &Point,
        params: &Values,
        visits: &mut Traversal,
    ) -> Result<Name> {
        let (key, pair) = concrete(before, after);
        let pair = Formula::all(pair);
        for rule in required(self.rules()) {
            visits.step()?;
            if let Some(pairs) = rule.pairs().points_in(&key)
                && bind(pairs, params)?.intersects(&pair)?
            {
                return Ok(rule.name());
            }
        }
        Err(Error::Internal("a cycle uses an edge of no required order"))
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
