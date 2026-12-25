use super::{Assessment, Prepared, Ranking};
use crate::schedule::{OrderWitness, Schedule, Times, search};
use crate::{Error, Int, Problem, Relation, Result, SharedOptions, Solver, invalid};
use smallvec::SmallVec;
use std::borrow::Cow;
use std::collections::{BTreeSet, HashMap};
use std::hash::BuildHasher;

/// A named alternative. Use a single checked map or solve as the baseline.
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
    fn validate(candidates: &[Self]) -> Result<&Self> {
        let first = candidates.first().ok_or_else(|| invalid("missing baseline"))?;
        if matches!(first.source, Source::Family(_)) {
            return Err(invalid("baseline must be a single candidate"));
        }
        let mut names = BTreeSet::new();
        for c in candidates {
            if c.name.is_empty() || c.name.contains('#') || !names.insert(&c.name) {
                return Err(invalid("candidate names must be distinct, nonempty and exclude #"));
            }
        }
        Ok(first)
    }

    /// The map, and whether a solver already proved the original rules.
    fn resolve(&self, problem: &Problem) -> Result<(Cow<'_, Relation>, bool)> {
        match &self.source {
            Source::ScheduleMap(map) => Ok((Cow::Borrowed(map), false)),
            Source::Solve(solver) => Ok((Cow::Owned(problem.solve(solver)?.map()?), true)),
            Source::Family(_) => Err(invalid("baseline must be a single candidate")),
        }
    }
}

impl Prepared<'_> {
    pub(super) fn seed(&self, seed: &Candidate) -> Result<Assessment> {
        Candidate::validate(std::slice::from_ref(seed))?;
        crate::runtime::charge(crate::Work::Region)?;
        let (times, solved) = match seed.resolve(self.problem) {
            Err(e @ (Error::Stalled | Error::Exhausted)) => {
                self.check_cycles()?;
                return Err(e);
            }
            result => result?,
        };
        self.accept(seed.name.clone(), times, solved)
    }

    pub(super) fn compare(&self, candidates: &[Candidate]) -> Result<Ranking> {
        let first = Candidate::validate(candidates)?;
        let mut batch =
            Batch { space: crate::runtime::Workspace::for_model(0)?, ..Batch::default() };
        for c in candidates {
            crate::runtime::charge(crate::Work::Region)?;
            if let Source::Family(s) = &c.source {
                batch.families.push(c.name.clone());
                self.family(&mut batch, &c.name, s)?;
                continue;
            }
            let name = c.name.clone();
            match c.resolve(self.problem) {
                Ok((times, solved)) => self.add(&mut batch, name, times, solved)?,
                Err(Error::Exhausted) => batch.rejected.push((name, Rejection::Exhausted)),
                Err(Error::Stalled) => batch.rejected.push((name, Rejection::Stalled)),
                Err(e) => return Err(e),
            }
        }
        if batch.results.is_empty() {
            self.check_cycles()?;
        }
        Ok(batch.finish(first.name.clone()))
    }

    fn check_cycles(&self) -> Result<()> {
        for case in &self.cases {
            self.problem.serialization(&case.parameters, self.model.limit)?;
        }
        Ok(())
    }

    fn family(&self, batch: &mut Batch, name: &str, s: &SharedOptions) -> Result<()> {
        let (required, _) = self.problem.shared_goals(s)?.split();
        let mut n = 0usize;
        search::visit(self.problem, s, &required, |_, times, _| {
            n += 1;
            let map = times.map(self.problem.domain())?;
            self.add(batch, format!("{name}#{n}"), Cow::Owned(map), true)
        })?;
        if n == 0 {
            batch.rejected.push((name.to_owned(), Rejection::Exhausted));
        }
        Ok(())
    }

    fn add(
        &self,
        batch: &mut Batch,
        name: String,
        times: Cow<'_, Relation>,
        solved: bool,
    ) -> Result<()> {
        let hash = batch.seen.hasher().hash_one(times.as_ref());
        let bucket = batch.seen.entry(hash).or_default();
        if let Some(original) =
            bucket.iter().map(|&i| &batch.results[i]).find(|r| r.schedule_map == *times)
        {
            batch.rejected.push((name, Rejection::Duplicate(original.name.clone())));
            return Ok(());
        }
        batch.space.include::<Assessment>(1)?;
        batch.space.include::<super::Observation>(self.bindings())?;
        let result = self.accept(name, times, solved)?;
        bucket.push(batch.results.len());
        batch.results.push(result);
        Ok(())
    }

    /// Compare the checked result of a move with the incumbent. Return it if it is better.
    pub(super) fn trial(
        &self,
        next: Result<Schedule>,
        current: &Assessment,
    ) -> Result<(Verdict, Option<(Schedule, Assessment)>)> {
        let next = match next {
            Err(e @ Error::Violation { .. }) => return Ok((Verdict::Precedence(e), None)),
            next => next?,
        };
        let map = next.map()?;
        if map == current.schedule_map {
            return Ok((Verdict::Unchanged, None));
        }
        if let Some(w) = self.misplaced(next.times())? {
            return Ok((Verdict::Storage(w), None));
        }
        let candidate = self.measure(String::new(), map)?;
        let progress = Progress::from(&candidate);
        match candidate.key().cmp(&current.key()) {
            std::cmp::Ordering::Less => Ok((Verdict::Improved(progress), Some((next, candidate)))),
            std::cmp::Ordering::Equal => Ok((Verdict::Tied(progress), None)),
            std::cmp::Ordering::Greater => Ok((Verdict::NoImprovement(progress), None)),
        }
    }

    fn accept(&self, name: String, times: Cow<'_, Relation>, solved: bool) -> Result<Assessment> {
        if self.check(&times, solved)?.is_some() {
            return Err(invalid("each acquire must precede the holds of its value"));
        }
        self.measure(name, times.into_owned())
    }

    /// Prove the original rules, unless a solver did, and then the lifetimes.
    fn check(&self, map: &Relation, solved: bool) -> Result<Option<OrderWitness>> {
        if solved {
            return match &self.holds {
                None => Ok(None),
                Some(holds) => Times::from_maps([map])?.counterexample(holds),
            };
        }
        let context = self.model.context.parameters();
        let mut names = map.parameters().iter();
        if names.any(|p| !self.parameters.contains(p) && !context.contains(p)) {
            return Err(invalid("unknown timestamp parameter"));
        }
        self.misplaced(Schedule::from_map(self.problem.clone(), map)?.times())
    }

    /// A hold that `times` does not place after its acquire.
    fn misplaced(&self, times: &Times) -> Result<Option<OrderWitness>> {
        self.holds.as_ref().map_or(Ok(None), |holds| times.counterexample(holds))
    }
}

#[derive(Default)]
struct Batch {
    space: crate::runtime::Workspace,
    results: Vec<Assessment>,
    families: Vec<String>,
    rejected: Vec<(String, Rejection)>,
    // Assessments own the maps. A hash narrows the structural equality check.
    seen: HashMap<u64, SmallVec<[usize; 1]>>,
}

impl Batch {
    fn finish(self, baseline: String) -> Ranking {
        let best = self.results.iter().filter(|c| c.is_feasible()).min_by_key(|c| c.key());
        let winner = best.map(|c| c.name.clone());
        let first_difference = best.and_then(|b| {
            let base = self.results.first().filter(|a| a.name == baseline && a.is_feasible())?;
            if base.key().1 != b.key().1 {
                return None;
            }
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
