//! Freeze the order of conflicting effects before searching for a new schedule.
pub mod conditional;
pub mod reduction;
mod sites;

use super::{
    DependenceWitness, Entry, Problem, Reuse, ReuseCheck, Rewrite, Rule, Schedule, Times, inside,
};
use crate::algebra::ConflictOrder;
use crate::schedule::problem::bound;
use crate::{Error, Flow, Relation, Result, Set, Space, invalid};
use sites::Sites;
use std::sync::Arc;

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

impl Accesses {
    /// Analyze the program that runs its domain at the original `times`. They must cover
    /// exactly the domain. Instances that they leave unordered stay unordered.
    pub fn analyze(&self, domain: &Set, times: &Times) -> Result<Dependences> {
        let covered: Set = times.entries().map(Entry::active).collect();
        if !covered.is_equal(domain)? {
            return Err(invalid("times must cover exactly the program domain"));
        }
        self.compare(domain, |pairs| times.ordered(pairs, None))
    }

    /// Analyze an externally supplied strict order including its transitive pairs.
    pub fn analyze_order(&self, domain: &Set, order: &Relation) -> Result<Dependences> {
        inside(domain, order, "order outside program domain")?;
        order.check_strict_order()?;
        self.compare(domain, |pairs| pairs.intersection(order))
    }

    /// Only conflicting accesses reach `ordered`, which keeps the pairs in execution order.
    fn compare(
        &self,
        domain: &Set,
        ordered: impl FnOnce(&Relation) -> Result<Relation>,
    ) -> Result<Dependences> {
        domain.check_finite_events()?;
        let definite = self.must_writes.union(&self.kills);
        let all = definite.union(&self.may_writes);
        let events = self.reads.domain()?.union(&all.domain()?);
        let sites = Sites::new(&self.sites, &self.phases, domain, &events)?;
        let order = ConflictOrder::new(&all, &self.reads, |pairs| sites.earlier(pairs, ordered))?;
        let flow = order.resolve(&self.reads, &self.must_writes, &self.may_writes, &self.kills)?;
        let raw = sites.external(flow.read_after_write()?)?;
        // A definite in-place mutation already protects the read through
        // output dependences. The next mutation after it need not be adjacent.
        let next =
            |access: &Relation| sites.external(order.next_mutations(access, &definite, &all)?);
        let war = next(&self.reads.difference(&definite)?)?;
        let waw = next(&all)?;

        // A possible exit definition survives unless a later, mandatory
        // effect touches the very same location. An untouched exit needs input.
        let observed = definite.restrict_range(&self.exit)?;
        let shadowed = order.shadowed(&observed)?;
        let live_out = self
            .must_writes
            .union(&self.may_writes)
            .restrict_range(&self.exit)?
            .difference(&shadowed)?;
        let killed_exit = self.kills.restrict_range(&self.exit)?.difference(&shadowed)?.range()?;
        let untouched = self.exit.difference(&observed.range()?)?;
        let missing_entry = flow.incoming.range()?.union(&untouched).difference(&self.entry)?;

        // Sites proved both endpoints lie in the domain. Preserve declared
        // parameters and diagnose unknown spaces even for empty pieces.
        let rules = [("RAW", raw), ("WAR", war), ("WAW", waw)].map(|(name, mut pairs)| {
            pairs.include_parameters(domain.parameters());
            Rule::before(name, pairs)
        });
        Ok(Dependences {
            domain: domain.clone(),
            accesses: self.clone(),
            flow,
            rules,
            live_out,
            killed_exit,
            missing_entry,
            ambiguous: order.ambiguous,
            visited_pairs: order.visited_pairs,
        })
    }
}

impl Dependences {
    pub fn flow(&self) -> &Flow {
        &self.flow
    }

    /// Possible last writes before reads.
    pub fn raw(&self) -> &Relation {
        self.rules[0].pairs()
    }

    /// Reads before possible next writes or kills.
    pub fn war(&self) -> &Relation {
        self.rules[1].pairs()
    }

    /// Mutations before possible next mutations of the same location.
    pub fn waw(&self) -> &Relation {
        self.rules[2].pairs()
    }

    /// Reads that may require incoming values, as event -> location.
    pub fn live_in(&self) -> &Relation {
        &self.flow.incoming
    }

    /// Writes that may reach observable exit locations, as event -> location.
    pub fn live_out(&self) -> &Relation {
        &self.live_out
    }

    /// Conflicting event pairs with no guaranteed order, in both directions.
    pub fn ambiguous(&self) -> &Relation {
        &self.ambiguous
    }

    /// Number of nonempty event space pairs submitted for comparison.
    pub fn visited_pairs(&self) -> usize {
        self.visited_pairs
    }

    /// Freeze all three kinds of dependence, including the output chains
    /// that determine observable exit values.
    pub fn problem(&self) -> Result<Problem> {
        self.problem_with([])
    }

    /// Add caller rules or preferences to the frozen requirements.
    pub fn problem_with(&self, rules: impl IntoIterator<Item = Rule>) -> Result<Problem> {
        self.check_sources()?;
        let mut problem = Problem::for_domain(self.domain.clone())?;
        let known = |space: &Space| self.domain.points_in(space).is_some();
        self.rules.iter().try_for_each(|rule| rule.check_endpoints(known))?;
        Arc::make_mut(&mut problem.0).rules = self.rules.to_vec();
        problem.with_rules(rules)
    }

    fn check_sources(&self) -> Result<()> {
        if let Some(pair) = self.ambiguous.sample()? {
            let rule = "unordered accesses".into();
            return Err(DependenceWitness::sampled(rule, &self.ambiguous, pair).violation(true));
        }
        if let Some((read, cell, params)) = self.flow.killed.sample()? {
            let params = bound(params, self.flow.killed.parameters());
            return Err(invalid(format!("{read} may read killed {cell} at {params:?}")));
        }
        if let Some((cell, params)) = self.killed_exit.sample()? {
            let params = bound(params, self.killed_exit.parameters());
            return Err(invalid(format!("exit may observe killed {cell} at {params:?}")));
        }
        if let Some((cell, params)) = self.missing_entry.sample()? {
            let params = bound(params, self.missing_entry.parameters());
            return Err(invalid(format!("missing entry value for {cell} at {params:?}")));
        }
        Ok(())
    }

    /// Check every execution that the schedule permits, not only its serial one.
    pub fn check(&self, schedule: &Schedule) -> Result<()> {
        self.checked_problem(schedule)?;
        Ok(())
    }

    fn checked_problem(&self, schedule: &Schedule) -> Result<Problem> {
        let problem = self.problem()?;
        schedule.check(&problem)?;
        Ok(problem)
    }

    /// Check a proposed serial execution and storage layout together. A layout
    /// describes writes by instance, with one value per writing instance.
    pub fn check_layout(&self, map: &Relation, layout: &Reuse<'_>) -> Result<ReuseCheck> {
        let schedule = Schedule::from_map(self.problem()?, map)?;
        let order = schedule.times();
        let a = self.direct()?;
        if !a.may_writes.is_empty()?
            || !a.kills.is_empty()?
            || !a.must_writes.is_single_valued()?
            || !layout.writes.is_equal(&a.must_writes.domain()?)?
            || !layout.reads.is_equal(&self.raw().reverse())?
        {
            return Err(invalid("layout must cover every definition and use"));
        }
        if !layout.cells.range()?.intersection(&a.entry)?.is_empty()? {
            return Err(invalid("layout overlaps incoming storage"));
        }
        // A visible value must survive even if it has no in-program readers.
        let visible = self.live_out().domain()?;
        let aliases = layout.cells.restrict_domain(&visible)?.then(&layout.cells.reverse())?;
        let others = aliases.difference(&visible.identity()?)?;
        if !order.guarantees(&others.reverse())? {
            return Err(invalid("layout can overwrite a live output"));
        }
        let result = order.check_reuse(layout)?;
        for (_, release) in layout.cleanups {
            if !release.restrict_range(&visible)?.is_empty()? {
                return Err(invalid("cannot release observable outputs"));
            }
            let after = release.reverse();
            if !order.guarantees(&after)? || !order.guarantees(&layout.reads.then(&after)?)? {
                return Err(invalid("release must follow the write and all its reads"));
            }
        }
        Ok(result)
    }

    /// Permit independent live ranges to exchange order on the original
    /// storage. Compare the actual reaching definitions with the frozen ones.
    /// Caller-supplied hard edges remain mandatory.
    pub fn check_reordering(&self, schedule: &Schedule, required: &Problem) -> Result<()> {
        self.check_sources()?;
        schedule.check(required)?;
        if !required.domain().is_equal(&self.domain)? {
            return Err(invalid("reordering changed program domain"));
        }
        if !self.accesses.may_writes.is_empty()? {
            return self.check(schedule);
        }
        let times = schedule.times();
        let after = self.accesses.compare(&self.domain, |pairs| times.ordered(pairs, None))?;
        after.check_sources()?;
        if !self.flow().must.is_equal(&after.flow().must)?
            || !self.live_in().is_equal(after.live_in())?
            || !self.live_out().is_equal(after.live_out())?
        {
            return Err(invalid("reordering changes a read or output"));
        }
        Ok(())
    }

    fn direct(&self) -> Result<&Accesses> {
        if !self.accesses.sites.is_empty()? {
            return Err(Error::Unsupported("expected direct instance accesses"));
        }
        Ok(&self.accesses)
    }

    /// Repeat only pure reads. Preserve all original dependencies and anchors.
    pub fn expand(
        &self,
        old: &Schedule,
        candidate: Schedule,
        contraction: &Relation,
        expanded: &Self,
    ) -> Result<Schedule> {
        old.check_effects(self)?;
        let original = self.checked_problem(old)?;
        let a = self.direct()?;
        let mutations = Relation::union_all([&a.must_writes, &a.may_writes, &a.kills]).domain()?;
        if !contraction.restrict_range(&mutations)?.is_injective()? {
            return Err(invalid("expansion duplicates a write or kill"));
        }
        a.check_expansion(expanded.direct()?, contraction)?;
        candidate.check_effects(expanded)?;
        let bound = old.has_effects() || candidate.has_effects();
        let result = old.expand(candidate, contraction, &original, &expanded.problem()?)?;
        Ok(if bound { result.record_effects(expanded) } else { result })
    }

    /// Insert new effects at a fixed prefix, retaining original reads and outputs.
    pub fn extend(
        &self,
        old: &Schedule,
        candidate: Schedule,
        placement: &Relation,
        depth: usize,
        extended: &Self,
    ) -> Result<Schedule> {
        old.check_effects(self)?;
        let original = self.checked_problem(old)?;
        self.check_extension(extended)?;
        candidate.check_effects(extended)?;
        let bound = old.has_effects() || candidate.has_effects();
        let result = old.extend(candidate, placement, depth, &original, &extended.problem()?)?;
        Ok(if bound { result.record_effects(extended) } else { result })
    }

    fn check_extension(&self, extended: &Self) -> Result<()> {
        let original = self.direct()?;
        let new = extended.direct()?;
        for (old, next) in original.effects().into_iter().zip(new.effects()) {
            if !old.is_equal(&next.restrict_domain(&self.domain)?)? {
                return Err(invalid("extension changes existing accesses"));
            }
        }

        if !original.entry.is_equal(&new.entry)?
            || !original.exit.is_subset(&new.exit)?
            || !self.live_out().is_equal(&extended.live_out().restrict_range(&original.exit)?)?
            || !self.live_in().is_equal(&extended.live_in().restrict_domain(&self.domain)?)?
            || !self.flow().same_sources(extended.flow(), &original.reads)?
        {
            return Err(invalid("extension changes an original read or output"));
        }
        Ok(())
    }
}

impl Accesses {
    fn effects(&self) -> [&Relation; 4] {
        [&self.reads, &self.must_writes, &self.may_writes, &self.kills]
    }

    fn check_expansion(&self, new: &Self, contraction: &Relation) -> Result<()> {
        if !self.entry.is_equal(&new.entry)? || !self.exit.is_equal(&new.exit)? {
            return Err(invalid("expansion changes boundary locations"));
        }
        for (old, next) in self.effects().into_iter().zip(new.effects()) {
            if !contraction.then(old)?.is_equal(next)? {
                return Err(invalid("expansion changes occurrence effects"));
            }
        }
        Ok(())
    }
}

impl Schedule {
    /// Bind a trusted description of the original effects. The schedule and all
    /// subsequent rewrites must preserve both the effects and the existing rules.
    pub fn bind_effects(&self, effects: &Dependences) -> Result<Self> {
        self.check_effects(effects)?;
        if self.has_effects() {
            return Ok(self.clone());
        }
        let next = effects.problem()?;
        let result = self.clone().with_obligations(&next)?;
        Ok(result.record_effects(effects))
    }

    /// Commit each same-domain run once. Each change of domain uses the
    /// previous checked effects. No failed draft is observable.
    pub fn rewrite(&self, edits: &[Rewrite]) -> Result<Self> {
        use std::borrow::Cow;
        let mut current = Cow::Borrowed(self);
        let mut start = 0;
        for (i, edit) in edits.iter().enumerate() {
            if !matches!(edit, Rewrite::Expand { .. } | Rewrite::Extend { .. }) {
                continue;
            }
            if start < i {
                current = Cow::Owned(current.rewrite_group(&edits[start..i])?);
            }
            let old = current.effects()?;
            current = Cow::Owned(match edit {
                Rewrite::Expand { candidate, contraction, effects } => {
                    old.expand(&current, candidate.as_ref().clone(), contraction, effects)?
                }
                Rewrite::Extend { candidate, placement, depth, effects } => {
                    old.extend(&current, candidate.as_ref().clone(), placement, *depth, effects)?
                }
                _ => unreachable!(),
            });
            start = i + 1;
        }
        if start == edits.len() {
            Ok(current.into_owned())
        } else {
            current.rewrite_group(&edits[start..])
        }
    }
}
