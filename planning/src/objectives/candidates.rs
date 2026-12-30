use super::{Assessment, Measured, Measurement, Prepared, Ranking};
use crate::invalid;
use crate::retention::check_lifetimes;
use icosa::runtime::{Work, Workspace, charge};
use icosa::{
    Error, Int, Problem, Relation, Result, Rule, Schedule, Solver,
    schedule::{OrderWitness, SharedOptions, Times},
};
use std::borrow::Cow;
use std::collections::{BTreeSet, HashMap};
use std::hash::BuildHasher;

/// A named alternative.
#[derive(serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Candidate {
    pub name: String,
    pub source: Source,
}

/// A supplied map, one solver with its settings or a whole shared family.
#[derive(serde::Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Source {
    ScheduleMap(Relation),
    Solve(Solver),
    /// Every legal normalized clock within the specified shared family.
    Family(SharedOptions),
}

#[derive(Debug)]
pub enum Rejection {
    Duplicate(String),
    Stalled,
    Exhausted,
}

/// Scores in tier order and total bytes above the per-pool caps.
#[derive(serde::Serialize, Debug)]
pub struct Progress {
    pub scores: Vec<Int>,
    pub excess: Int,
}

impl From<&Assessment> for Progress {
    fn from(a: &Assessment) -> Self {
        Self { scores: a.scores.clone(), excess: a.excess.clone() }
    }
}

#[derive(Debug)]
pub enum Verdict {
    Improved(Progress),
    Tied(Progress),
    NoImprovement(Progress),
    Precedence(Error),
    Storage(OrderWitness),
    Unchanged,
}

impl Candidate {
    /// The goals that the families add to the rules of `problem`. Equal names need equal goals.
    pub(super) fn goals(candidates: &[Self], problem: &Problem) -> Result<Vec<Rule>> {
        let families = candidates.iter().filter_map(|candidate| match &candidate.source {
            Source::Family(family) => Some(family),
            Source::ScheduleMap(_) | Source::Solve(_) => None,
        });
        let known: BTreeSet<_> = problem.rules().iter().map(Rule::name).collect();
        let mut goals = Vec::<Rule>::new();
        for family in families {
            let scored = problem.soft_goals(family)?.into_iter().map(|goal| goal.rule);
            for goal in scored.filter(|goal| !known.contains(&goal.name())) {
                match goals.iter().find(|rule| rule.name() == goal.name()) {
                    None => goals.push(goal),
                    Some(rule) if *rule == goal => (),
                    Some(rule) => {
                        let name = rule.name();
                        return Err(invalid(format!("families disagree on the goal {name}")));
                    }
                }
            }
        }
        Ok(goals)
    }

    fn validate(candidates: &[Self]) -> Result<&Self> {
        let first = candidates.first().ok_or_else(|| invalid("expected a candidate"))?;
        let mut names = BTreeSet::new();
        for c in candidates {
            if c.name.is_empty() || c.name.contains('#') || !names.insert(&c.name) {
                return Err(invalid("candidate names must be distinct, nonempty and exclude #"));
            }
        }
        Ok(first)
    }
}

impl Prepared<'_> {
    /// Check and measure a single candidate.
    pub(super) fn seed(&self, seed: &Candidate) -> Result<(Schedule, Assessment)> {
        Candidate::validate(std::slice::from_ref(seed))?;
        charge(Work::Region, 1)?;
        let map = match &seed.source {
            Source::ScheduleMap(map) => Cow::Borrowed(map),
            Source::Solve(solver) => Cow::Owned(self.solve(solver)?.map()?),
            Source::Family(_) => return Err(invalid("the seed must be a single candidate")),
        };
        let schedule = self.supplied(&map)?;
        let assessment = self.accept(seed.name.clone(), map, schedule.times())?;
        Ok((schedule, assessment))
    }

    /// A failed search reports a cycle of the rules instead, if a binding has one.
    fn solve(&self, solver: &Solver) -> Result<Schedule> {
        let result = self.problem.solve(solver);
        if matches!(result, Err(Error::Stalled | Error::Exhausted)) {
            self.check_cycles()?;
        }
        result
    }

    pub(super) fn compare(&self, candidates: &[Candidate]) -> Result<Ranking> {
        let first = Candidate::validate(candidates)?;
        let mut batch = Batch::new(self.cases.len())?;
        for c in candidates {
            charge(Work::Region, 1)?;
            let name = c.name.clone();
            match &c.source {
                Source::ScheduleMap(map) => {
                    let schedule = self.supplied(map)?;
                    self.add(&mut batch, name, Cow::Borrowed(map), schedule.times())?;
                }
                Source::Solve(solver) => match self.problem.solve(solver) {
                    Ok(schedule) => {
                        let map = Cow::Owned(schedule.map()?);
                        self.add(&mut batch, name, map, schedule.serial().times())?;
                    }
                    Err(Error::Exhausted) => batch.reject(name, Rejection::Exhausted),
                    Err(Error::Stalled) => batch.reject(name, Rejection::Stalled),
                    Err(e) => return Err(e),
                },
                Source::Family(family) => self.family(&mut batch, name, family)?,
            }
        }
        let ranking = batch.finish(first.name.clone());
        if ranking.candidates.is_empty() {
            self.check_cycles()?;
        }
        Ok(ranking)
    }

    fn check_cycles(&self) -> Result<()> {
        for case in &self.cases {
            self.problem.linearize(&case.parameters, case.limit)?;
        }
        Ok(())
    }

    /// Prove the original rules for a map from the caller.
    fn supplied(&self, map: &Relation) -> Result<Schedule> {
        let context = self.model.context.parameters();
        let mut names = map.parameters().iter();
        if names.any(|p| !self.parameters.contains(p) && !context.contains(p)) {
            return Err(invalid("unknown timestamp parameter"));
        }
        Schedule::from_map(self.problem.clone(), map)
    }

    fn family(&self, batch: &mut Batch, name: String, family: &SharedOptions) -> Result<()> {
        let mut n = 0usize;
        let mut best = None::<(Measured, String, Times)>;
        let mut space = Workspace::new()?;
        self.reserve(&mut space, 2)?;
        self.problem.shared_clocks(family, |_, times| {
            n += 1;
            self.check_storage(times)?;
            let next = self.measure(times, None)?;
            if best.as_ref().is_none_or(|(current, ..)| next.key() < current.key()) {
                best = Some((next, format!("{name}#{n}"), times.clone()));
            }
            Ok(())
        })?;
        drop(space);
        if let Some((best, name, times)) = best {
            let map = times.map(self.problem.domain())?;
            match batch.find(&map) {
                None => batch.add(best.named(name, map))?,
                Some(original) => {
                    let reason = Rejection::Duplicate(original.name.clone());
                    batch.reject(name, reason);
                }
            }
        } else {
            batch.reject(name.clone(), Rejection::Exhausted);
        }
        batch.searched(name);
        Ok(())
    }

    /// Measure `map`, the serial order of `times`, unless an earlier candidate has it.
    fn add(
        &self,
        batch: &mut Batch,
        name: String,
        map: Cow<'_, Relation>,
        times: &Times,
    ) -> Result<()> {
        if let Some(original) = batch.find(&map) {
            let reason = Rejection::Duplicate(original.name.clone());
            batch.reject(name, reason);
        } else {
            batch.add(self.accept(name, map, times)?)?;
        }
        Ok(())
    }

    /// Compare the checked result of a move with the incumbent. Return it if it is better.
    pub(super) fn trial(
        &self,
        next: Result<Schedule>,
        current: &Assessment,
    ) -> Result<(Verdict, Option<(Schedule, Assessment)>)> {
        let next = match next {
            Err(e @ Error::Violation(_)) => return Ok((Verdict::Precedence(e), None)),
            next => next?,
        };
        let map = next.map()?;
        if map == current.schedule_map {
            return Ok((Verdict::Unchanged, None));
        }
        if let Some(holds) = &self.holds
            && let Some(witness) = next.times().counterexample(holds)?
        {
            return Ok((Verdict::Storage(witness), None));
        }
        let candidate = self.measure(next.times(), Some(&map))?.named(String::new(), map);
        let progress = Progress::from(&candidate);
        match candidate.key().cmp(&current.key()) {
            std::cmp::Ordering::Less => Ok((Verdict::Improved(progress), Some((next, candidate)))),
            std::cmp::Ordering::Equal => Ok((Verdict::Tied(progress), None)),
            std::cmp::Ordering::Greater => Ok((Verdict::NoImprovement(progress), None)),
        }
    }

    fn accept(&self, name: String, map: Cow<'_, Relation>, times: &Times) -> Result<Assessment> {
        self.check_storage(times)?;
        Ok(self.measure(times, Some(&map))?.named(name, map.into_owned()))
    }

    fn check_storage(&self, times: &Times) -> Result<()> {
        self.holds.as_ref().map_or(Ok(()), |holds| check_lifetimes(times, holds))
    }

    /// Account for `count` assessments.
    pub(super) fn reserve(&self, space: &mut Workspace, count: usize) -> Result<()> {
        Assessment::reserve(space, self.cases.len(), count)
    }
}

impl Assessment {
    /// Account for `count` assessments of `cases` bindings each.
    fn reserve(space: &mut Workspace, cases: usize, count: usize) -> Result<()> {
        space.include::<Self>(count)?;
        space.include::<Measurement>(cases.max(1).saturating_mul(count))
    }
}

struct Batch {
    cases: usize,
    results: Vec<Assessment>,
    families: Vec<String>,
    rejected: Vec<(String, Rejection)>,
    // Assessments own the maps. A hash narrows the structural equality check.
    seen: HashMap<u64, Vec<usize>>,
    space: Workspace,
}

impl Batch {
    fn new(cases: usize) -> Result<Self> {
        Ok(Self {
            cases,
            results: Vec::new(),
            families: Vec::new(),
            rejected: Vec::new(),
            seen: HashMap::new(),
            space: Workspace::new()?,
        })
    }

    fn reject(&mut self, name: String, reason: Rejection) {
        self.rejected.push((name, reason));
    }

    /// Record that the search of family `name` is complete.
    fn searched(&mut self, name: String) {
        self.families.push(name);
    }

    fn find(&self, map: &Relation) -> Option<&Assessment> {
        let bucket = self.seen.get(&self.seen.hasher().hash_one(map))?;
        bucket.iter().map(|&i| &self.results[i]).find(|r| r.schedule_map == *map)
    }

    fn add(&mut self, result: Assessment) -> Result<()> {
        Assessment::reserve(&mut self.space, self.cases, 1)?;
        let hash = self.seen.hasher().hash_one(&result.schedule_map);
        self.seen.entry(hash).or_default().push(self.results.len());
        self.results.push(result);
        Ok(())
    }

    fn finish(self, baseline: String) -> Ranking {
        let best = self.results.iter().filter(|c| c.is_feasible()).min_by_key(|c| c.key());
        let winner = best.map(|c| c.name.clone());
        let first_difference = best.and_then(|b| {
            let base = self.results.first().filter(|a| a.name == baseline && a.is_feasible())?;
            base.scores.iter().zip(&b.scores).position(|(x, y)| x != y)
        });
        Ranking {
            baseline,
            exhaustive_families: self.families,
            winner,
            first_difference,
            candidates: self.results,
            rejected: self.rejected,
        }
    }
}
