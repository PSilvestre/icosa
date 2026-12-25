//! Resolve names once, before any schedule fast path or decomposition.
use super::{Kind, Rule, scoped};
use crate::algebra::{PairView, swap};
use crate::{Name, Relation, Result, Set, invalid};
use serde::{Deserialize, Serialize};
use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};

/// Lexicographic tiers of named soft rules. Costs add within a tier.
/// An empty plan keeps the scheduler's defaults. An explicit plan scores
/// only the listed preferences, and has to list the goals of [`Self::near`]
/// and [`Self::align`]. Every required order still applies.
///
/// ```
/// use icosa::{Goals, Problem, Solver, schedule::AffineOptions};
/// let p: Problem = "domain={A[i]:0<=i<=3;B[0]}
///     order={A[i]->A[i+1]}
///     early={A[0]~B[0]}
///     late={A[3]~B[0]}".parse()?;
/// let goals = Goals::new().tier([("early", 3), ("late", 1)]);
/// let schedule = p.solve(&Solver::Pluto(AffineOptions { goals, ..Default::default() }))?;
/// # Ok::<(), icosa::Error>(())
/// ```
#[derive(Clone, Debug, Default, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Goals {
    tiers: Vec<Tier>,
    ties: Vec<Name>,
    preferences: Vec<Rule>,
}

/// Named rules with their weights, and how each one is scored.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
enum Tier {
    /// A soft rule, as its kind says.
    Named(Vec<(Name, u32)>),
    /// A required order, by its worst distance.
    Lifetime(Vec<(Name, u32)>),
    /// A required order, by whether its distance is zero.
    Parallel(Vec<(Name, u32)>),
}

fn named(rules: impl IntoIterator<Item = (impl Into<Name>, u32)>) -> Vec<(Name, u32)> {
    rules.into_iter().map(|(name, weight)| (name.into(), weight)).collect()
}

/// One preference of a search, as [`Problem::soft_goals`](super::Problem::soft_goals) resolves it.
#[derive(Clone, Debug, PartialEq)]
pub struct SoftGoal {
    pub rule: Rule,
    /// [`Kind::Near`] scores the worst distance and [`Kind::Align`] any miss. It differs from
    /// the kind of the rule for a required order in [`Goals::lifetime`] or [`Goals::parallel`].
    pub kind: Kind,
    /// The lowest one wins.
    pub priority: u32,
    /// Positive.
    pub weight: u32,
}

pub(super) type Objective = (Kind, Rule, (u32, u32));

pub(super) struct Resolved {
    pub(super) objectives: Vec<Objective>,
    pub(super) priority: Vec<usize>,
}

impl Resolved {
    /// Give each named soft rule its priority and weight. A zero weight drops the rule.
    pub(super) fn reweigh(mut self, weights: &[(Name, u32, u32)]) -> Result<Self> {
        let mut costs = BTreeMap::new();
        for &(name, priority, weight) in weights {
            if costs.insert(name, (priority, weight)).is_some() {
                return Err(invalid(format!("duplicate weight for {name}")));
            }
        }
        for (kind, rule, cost) in &mut self.objectives {
            if *kind != Kind::Before
                && let Some(weighed) = costs.remove(&rule.name)
            {
                *cost = weighed;
            }
        }
        if let Some(name) = costs.keys().next() {
            return Err(invalid(format!("no soft rule {name} for a weight")));
        }
        self.objectives.retain(|(.., (_, weight))| *weight > 0);
        Ok(self)
    }
}

impl Rule {
    // A near rule measures absolute gaps. Use one link per unordered
    // space pair so a mirrored copy cannot change a decomposition cutoff.
    // Retain the original orientation in observations and witnesses.
    pub(super) fn search_pairs(&self) -> Cow<'_, Relation> {
        if self.kind == Kind::Near {
            ordered_spaces(&self.pairs)
        } else {
            Cow::Borrowed(&self.pairs)
        }
    }
}

/// Orient each pair by space, retaining the orientation within a single space.
fn ordered_spaces(pairs: &Relation) -> Cow<'_, Relation> {
    let (forward, turned): (Vec<_>, Vec<_>) =
        pairs.pair_views().partition(|pair| pair.source <= pair.target);
    if turned.is_empty() {
        return Cow::Borrowed(pairs);
    }
    let turned = turned.into_iter().map(|PairView { source, target, points }| {
        ((target.clone(), source.clone()), points.rename(swap))
    });
    let mut pieces: BTreeMap<_, _> = turned.collect();
    for PairView { source, target, points } in forward {
        let guard = pieces.entry((source.clone(), target.clone())).or_default();
        guard.union(points);
        guard.absorb();
    }
    Cow::Owned(Relation::derived(pieces, pairs.parameters()))
}

impl Goals {
    pub fn new() -> Self {
        Self::default()
    }

    /// Prefer short gaps on these pairs for this solve. The goal name is `near`, and a plan
    /// with tiers has to list it.
    #[must_use]
    pub fn near(mut self, pairs: Relation) -> Self {
        self.preferences.push(Rule::near("near", pairs));
        self
    }

    /// Prefer equal steps on these pairs for this solve. The goal name is `align`, and a plan
    /// with tiers has to list it.
    #[must_use]
    pub fn align(mut self, pairs: Relation) -> Self {
        self.preferences.push(Rule::align("align", pairs));
        self
    }

    /// Add a lower-priority tier. Names must be unique across all tiers
    /// and weights must be positive. The solver validates against its problem.
    #[must_use]
    pub fn tier(mut self, rules: impl IntoIterator<Item = (impl Into<Name>, u32)>) -> Self {
        self.tiers.push(Tier::Named(named(rules)));
        self
    }

    /// Prefer zero distance on each named required edge set. A miss
    /// costs its weight once. Dependencies still have to hold.
    #[must_use]
    pub fn parallel(mut self, rules: impl IntoIterator<Item = (impl Into<Name>, u32)>) -> Self {
        self.tiers.push(Tier::Parallel(named(rules)));
        self
    }

    /// Minimize the worst producer-to-release distance for each named
    /// required relation. The caller identifies the release events.
    #[must_use]
    pub fn lifetime(mut self, rules: impl IntoIterator<Item = (impl Into<Name>, u32)>) -> Self {
        self.tiers.push(Tier::Lifetime(named(rules)));
        self
    }

    /// Prefer listed statements in order when several are ready at a tie.
    #[must_use]
    pub fn tie_break(mut self, names: impl IntoIterator<Item = impl Into<Name>>) -> Self {
        self.ties = names.into_iter().map(Into::into).collect();
        self
    }

    /// The statements of [`Self::tie_break`].
    pub fn ties(&self) -> &[Name] {
        &self.ties
    }

    fn tie_order(&self, domain: &Set) -> Result<Vec<usize>> {
        if self.ties.is_empty() {
            return Ok(vec![]);
        }
        let mut positions = BTreeMap::new();
        for (i, &name) in self.ties.iter().enumerate() {
            if positions.insert(name, i).is_some() {
                return Err(invalid(format!("duplicate statement {name}")));
            }
        }
        let result =
            domain.spaces().map(|s| positions.remove(&s.name()).unwrap_or(usize::MAX)).collect();
        if let Some(name) = positions.keys().next() {
            return Err(invalid(format!("unknown statement {name}")));
        }
        Ok(result)
    }

    pub(super) fn explicit(&self) -> bool {
        !self.tiers.is_empty()
    }

    /// The rules of [`Self::near`] and [`Self::align`], which a file could replace by others.
    pub(super) fn temporary(&self) -> Result<&[Rule]> {
        let own = |rule: &Rule| match rule.kind {
            Kind::Near => rule.name == Name::text("near"),
            Kind::Align => rule.name == Name::text("align"),
            Kind::Before => false,
        };
        let valid = self.preferences.iter().all(own);
        valid.then_some(&*self.preferences).ok_or_else(|| invalid("invalid temporary goal"))
    }

    /// Check every name against the rules and the domain.
    pub(super) fn resolve(&self, domain: &Set, rules: &[Rule]) -> Result<Resolved> {
        if self.preferences.iter().any(|rule| rule.kind == Kind::Before) {
            return Err(invalid("a preference cannot be a required order"));
        }
        let mut weights = BTreeMap::new();
        for (i, tier) in self.tiers.iter().enumerate() {
            let priority = u32::try_from(i).map_err(|_| invalid("too many tiers"))?;
            let (derived, names) = match tier {
                Tier::Named(names) => (None, names),
                Tier::Lifetime(names) => (Some(Kind::Near), names),
                Tier::Parallel(names) => (Some(Kind::Align), names),
            };
            if names.is_empty() {
                return Err(invalid("empty goal tier"));
            }
            for &(name, weight) in names {
                if weight == 0 || weights.insert(name, (derived, (priority, weight))).is_some() {
                    return Err(invalid(format!("zero weight or duplicate goal {name}")));
                }
            }
        }
        let unlisted = |rule: &&Rule| self.explicit() && !weights.contains_key(&rule.name);
        if let Some(rule) = self.preferences.iter().find(unlisted) {
            return Err(invalid(format!("no tier lists the goal {}", rule.name)));
        }
        let extra = scoped(domain, rules, self.preferences.iter().cloned())?;
        let mut result = Vec::with_capacity(rules.len() + extra.len());
        for r in rules.iter().chain(&extra) {
            let hard = r.kind == Kind::Before;
            if hard {
                result.push((Kind::Before, r.clone(), (0, 1)));
            }
            if let Some((derived, cost)) = weights.remove(&r.name) {
                if hard != derived.is_some() {
                    return Err(invalid(format!("wrong rule kind for goal {}", r.name)));
                }
                result.push((derived.unwrap_or(r.kind), r.clone(), cost));
            } else if !hard && !self.explicit() {
                let priority = u32::from(r.kind == Kind::Near);
                result.push((r.kind, r.clone(), (priority, 1)));
            }
        }
        if let Some(name) = weights.keys().next() {
            return Err(invalid(format!("unknown preference {name}")));
        }
        Ok(Resolved { objectives: result, priority: self.tie_order(domain)? })
    }
}

pub(super) fn ranks(
    count: usize,
    ties: &[(usize, usize)],
    priority: &[usize],
) -> Option<Vec<usize>> {
    let key = |i: usize| (priority.get(i).copied().unwrap_or_default(), i);
    let edges: Vec<_> = ties.iter().map(|&(a, b)| (key(a), key(b))).collect();
    order((0..count).map(key), &edges).ok().map(|v| v.into_iter().map(|(_, i)| i).collect())
}

// Kahn's algorithm. On failure, follow remaining predecessors to a concrete cycle.
pub(super) fn order<T: Ord + Clone>(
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
