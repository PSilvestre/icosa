//! Changes to the instance set need a second program with its own effects.
//! Both the old rules and the new obligations survive subsequent edits.
use super::{Anchor, Level, Schedule, Times, functions};
use crate::algebra::{PairView, Side};
use crate::schedule::{Kind, Problem, Rule, required};
use crate::solver::Formula;
use crate::{Affine, Error, Name, Relation, Result, Set, invalid};
use std::collections::{BTreeMap, BTreeSet};

const NOT_AFFINE: Error = Error::Unsupported("contraction is not an affine function");

/// `contraction` with the identity for each statement of `domain` that it omits.
fn completed(domain: &Set, target: &Set, contraction: &Relation) -> Result<Relation> {
    let contraction = contraction.simplify()?;
    let mut named = BTreeSet::new();
    for PairView { source: a, target: b, points } in contraction.pair_views() {
        if points.clauses().is_empty() {
            continue;
        }
        if domain.points_in(a).is_none() || target.points_in(b).is_none() {
            let (a, b) = (a.name(), b.name());
            return Err(invalid(format!("unknown contraction pair {a} -> {b}")));
        }
        named.insert(a.clone());
    }
    let identity = domain.identity()?;
    let omitted = identity
        .by_space()
        .filter(|(a, ..)| !named.contains(*a) && target.points_in(a).is_some())
        .map(|(.., part)| part);
    let complete: Relation = omitted.chain([contraction]).collect();
    if let Some((point, _)) = domain.difference(&complete.preimage(target)?)?.sample()? {
        return Err(invalid(format!("{point} has no image in the schedule")));
    }
    Ok(complete)
}

impl Schedule {
    pub(in crate::schedule) fn with_obligations(self, obligations: &Problem) -> Result<Self> {
        self.retain(None, vec![], obligations, |pairs| Ok(pairs.clone()))
    }

    /// The schedule of `problem` whose instances run when their images under `contraction` do.
    ///
    /// Each part of `contraction` must be an integer affine function from one statement of
    /// `problem` to one statement of this schedule. Its pieces can overlap when they agree on
    /// the function. It must send every instance into the domain of this schedule. Statements
    /// it omits map by identity to the statement with the same name. `order` lists every
    /// statement of `problem` once and ranks them in the tail.
    pub fn pullback(
        &self,
        problem: Problem,
        contraction: &Relation,
        order: &[Name],
    ) -> Result<Self> {
        if self.has_effects() {
            return Err(Error::Unsupported("use expansion to pull back checked effects"));
        }
        let ranks = problem.ranks(order)?;
        let contraction = completed(problem.domain(), self.problem.domain(), contraction)?;
        let rank = self.times.ranked_tail();
        let mut placed = BTreeSet::new();
        let mut entries = Vec::new();
        for PairView { source, target, points: graph } in contraction.pair_views() {
            let Some(points) = problem.domain().points_in(source) else { continue };
            if graph.clauses().is_empty() {
                continue;
            }
            let levels = functions(graph, target.arity())?.into_iter();
            let map: Option<Vec<_>> = levels.map(|level| level?.affine().cloned()).collect();
            let map = map.filter(|_| placed.insert(source)).ok_or(NOT_AFFINE)?;
            let image = |x| match Side::Input.index(x) {
                Some(i) => map[i].clone(),
                None => Affine::variable(x),
            };
            let sources = self.times.of(target);
            for entry in sources {
                let mut entry = entry.clone();
                entry.space = source.clone();
                for level in &mut entry.levels {
                    level.value = level.value.replace(&image);
                }
                if let Some(level) = rank.and_then(|rank| entry.levels.get_mut(rank)) {
                    *level = Level::constant(ranks[problem.0.ids[&source.name()]]);
                }
                // Every image is an instance, so a single entry adds no condition.
                let single = sources.len() == 1 && entry.covered.is_none();
                entry.active = if single { Formula::all([]) } else { entry.active.replace(image) };
                entry.covered = entry.covered.map(|covered| covered.replace(image));
                let entry = entry.restrict(points)?;
                if entry.domain().feasible()? {
                    entries.push(entry);
                }
            }
        }
        let mut notes = self.notes.clone();
        notes.order = order.to_vec();
        // A group that no instance maps to is gone.
        notes.bands.retain(|band| entries.iter().any(|e| e.path().starts_with(&band.path)));
        for anchor in &mut notes.anchors {
            anchor.prefix = contraction.then(&anchor.prefix)?;
        }
        let times = Times::new(entries)?.declare(self.times.parameters());
        Self::new(problem, times, notes)
    }

    /// Check a finite expansion. Every original must have an occurrence.
    /// Only read-only instances may have more than one.
    pub(in crate::schedule) fn expand(
        &self,
        candidate: Self,
        contraction: &Relation,
        original: &Problem,
        expanded: &Problem,
    ) -> Result<Self> {
        let reverse = contraction.reverse();
        if !contraction.is_single_valued()?
            || !contraction.domain()?.is_equal(candidate.problem.domain())?
            || !contraction.range()?.is_equal(self.problem.domain())?
            || !reverse.infinite_fibers()?.is_empty()?
        {
            return Err(invalid("expected a total finite contraction onto the original domain"));
        }
        let mut anchors = Vec::new();
        for anchor in &self.notes.anchors {
            anchors.push(Anchor { prefix: contraction.then(&anchor.prefix)?, ..anchor.clone() });
        }
        let pullback = |pairs: &Relation| contraction.then(pairs)?.then(&reverse);
        candidate.retain(Some((self, original)), anchors, expanded, pullback)
    }

    /// Insert new instances at a prescribed prefix. The placement relation
    /// maps prefix tuples to new instances. At depth zero the sole prefix is
    /// the root, including for an empty original domain.
    pub(in crate::schedule) fn extend(
        &self,
        candidate: Self,
        placement: &Relation,
        depth: usize,
        original: &Problem,
        extended: &Problem,
    ) -> Result<Self> {
        let (domain, target) = (self.problem.domain(), candidate.problem.domain());
        if !domain.is_subset(target)? {
            return Err(invalid("extension removes original instances"));
        }
        let added = target.difference(domain)?;
        let prefix = self.prefix(depth)?;
        if !placement.range()?.is_equal(&added)?
            || !placement.is_injective()?
            || (depth > 0 && !placement.domain()?.is_subset(&prefix.range()?)?)
        {
            return Err(invalid("expected one active prefix for each inserted instance"));
        }

        let effects = extended.channel(Kind::Before);
        let obligations = effects.union(&candidate.problem.channel(Kind::Before));
        if !added.is_subset(&obligations.domain()?.union(&obligations.range()?))? {
            return Err(invalid("inserted instance lacks a required order"));
        }
        let mut anchors = self.notes.anchors.clone();
        let prefix = prefix.union(&placement.reverse());
        anchors.push(Anchor { path: Vec::new(), depth, options: Vec::new(), prefix });
        candidate.retain(Some((self, original)), anchors, extended, |pairs| Ok(pairs.clone()))
    }

    /// Check these times against their own rules, those of `next`, and the pulled back rules
    /// of `old` and `original`.
    fn retain(
        mut self,
        previous: Option<(&Self, &Problem)>,
        anchors: Vec<Anchor>,
        next: &Problem,
        pullback: impl Fn(&Relation) -> Result<Relation>,
    ) -> Result<Self> {
        if let Some((old, _)) = previous {
            for mark in &old.notes.marks {
                let levels = super::group(self.times.entries(), &mark.path)?;
                let expected = pullback(&old.filter(&mark.path)?.identity()?)?.domain()?;
                if !(levels.start..=levels.end).contains(&mark.depth)
                    || !self.filter(&mark.path)?.is_equal(&expected)?
                {
                    return Err(Error::Unsupported("cannot preserve the scope of a schedule mark"));
                }
                if !self.notes.marks.contains(mark) {
                    self.notes.marks.push(mark.clone());
                }
            }
        }
        let Self { problem, times, mut notes, total, .. } = self;
        if !problem.domain().is_equal(next.domain())? {
            return Err(invalid("transformed effects do not cover the candidate"));
        }
        let mut orders = BTreeMap::<Name, Vec<Relation>>::new();
        for rule in required(problem.rules()).chain(required(next.rules())) {
            orders.entry(rule.name()).or_default().push(rule.pairs().clone());
        }
        if let Some((old, original)) = previous {
            for rule in required(old.problem.rules()).chain(required(original.rules())) {
                orders.entry(rule.name()).or_default().push(pullback(rule.pairs())?);
            }
        }
        let orders = orders.into_iter();
        let orders = orders.map(|(name, pairs)| Rule::before(name, pairs.into_iter().collect()));
        let soft = problem.rules().iter().filter(|rule| rule.kind() != Kind::Before).cloned();
        let problem = Problem::new(problem.domain().clone(), orders.chain(soft))?;
        notes.anchors.extend(anchors);
        Self::checked(problem, times, notes, total)
    }
}
