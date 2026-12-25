//! Deterministic first-improvement search on a checked serial schedule.
use super::evidence::distinct;
use super::{
    Assessment, Candidate, Focus, Objectives, Prepared, Progress, Source, Transformation, Verdict,
};
use crate::runtime::{self, Traversal};
use crate::schedule::Schedule;
use crate::{Kind, Name, Problem, Result, Space, Work, invalid};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet, VecDeque};

/// Both budgets start after scoring the baseline. An empty tile list disables tiling.
#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Search {
    pub attempts: usize,
    pub work_budget: Option<usize>,
    /// Explore one further edit from ties if no single edit improves the result.
    #[serde(default = "lookahead_enabled")]
    pub lookahead: bool,
    #[serde(default)]
    pub tile_sizes: Vec<u32>,
}

fn lookahead_enabled() -> bool {
    true
}

#[derive(Clone, Copy, Debug, Serialize, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
pub enum Stop {
    Attempts,
    WorkBudget,
    NeighborhoodExhausted,
}

#[derive(Debug)]
pub struct Trial {
    /// Zero for the baseline, otherwise the one-based index of an improved or tied trial.
    pub parent: usize,
    pub change: Transformation,
    pub verdict: Verdict,
}

#[derive(Debug)]
pub struct Optimization {
    pub baseline: Progress,
    /// Least excess, then least cost. Only feasible when violations is empty.
    pub best: Assessment,
    /// Zero for the seed, otherwise the trial producing the best map.
    pub best_trial: usize,
    pub stop: Stop,
    pub trials: Vec<Trial>,
    /// Measurement used to start each neighborhood, keyed by parent trial.
    pub focus: BTreeMap<usize, Focus>,
}

impl From<Optimization> for Candidate {
    /// Reuse the best checked map. The next comparison measures it again.
    fn from(result: Optimization) -> Self {
        Self { name: result.best.name, source: Source::ScheduleMap(result.best.schedule_map) }
    }
}

impl Objectives {
    /// Improve a single injective schedule. Every accepted map passes all
    /// original rules and storage orders. A hard Request limit is still an error.
    pub fn improve(
        &self,
        problem: &Problem,
        seed: &Candidate,
        search: &Search,
    ) -> Result<Optimization> {
        if search.tile_sizes.iter().any(|&s| s < 2) {
            return Err(invalid("tile sizes must be at least two"));
        }
        if matches!(self.machine, super::Machine::Serial) {
            return Err(invalid("improve requires timed or symbolic execution"));
        }
        let prepared = self.prepare(problem)?;
        let mut space = runtime::Workspace::for_model(0)?;
        space.include::<Assessment>(1)?;
        space.include::<super::Observation>(prepared.bindings())?;
        let best = prepared.seed(seed)?;
        let mut result = Optimization {
            baseline: Progress::from(&best),
            best_trial: 0,
            best,
            trials: Vec::new(),
            focus: BTreeMap::new(),
            stop: Stop::Attempts,
        };
        if search.attempts > 0 {
            let mut run = || prepared.improve(search, &mut result);
            result.stop = if let Some(budget) = search.work_budget {
                runtime::with_budget(budget, run)?.unwrap_or(Stop::WorkBudget)
            } else {
                run()?
            };
        }
        if result.best_trial != 0 {
            result.best.name = format!("{}-trial-{}", seed.name, result.best_trial);
        }
        Ok(result)
    }
}

impl Focus {
    /// All statements, those of the evidence first.
    fn priority(&self, domain: &crate::Set) -> Result<Vec<Name>> {
        let mut names: Vec<_> = match self {
            Self::TimedPeak { live, .. } => {
                let holders = live.iter().flat_map(|x| x.holders.iter().rev());
                holders.map(|hold| hold.space.name()).collect()
            }
            Self::SymbolicPeak(peak) => {
                let holds = peak.holds.pair_views();
                let live = holds.filter(|pair| !pair.points.clauses().is_empty());
                live.map(|pair| pair.source.name()).collect()
            }
            Self::Critical { path, .. } => {
                path.iter().rev().map(|(event, ..)| event.space.name()).collect()
            }
            Self::Wait { before, after, .. } => vec![after.space.name(), before.space.name()],
            Self::Rule { statements, .. } => statements.clone(),
            Self::General => Vec::new(),
        };
        names.extend(domain.spaces().map(Space::name));
        distinct(names)
    }
}

/// A statement priority also promotes its transitive predecessors. Cycles
/// in this graph can be legal at instance level, so keep each group intact.
#[derive(Default)]
struct Predecessors(BTreeMap<Name, BTreeSet<Name>>);

impl Predecessors {
    fn new<'a>(orders: impl Iterator<Item = &'a crate::Relation>) -> Result<Self> {
        let mut graph = Self::default();
        let mut visits = Traversal::default();
        for pairs in orders {
            for pair in pairs.pair_views() {
                visits.step()?;
                if !pair.points.clauses().is_empty() {
                    graph.0.entry(pair.target.name()).or_default().insert(pair.source.name());
                }
            }
        }
        Ok(graph)
    }

    fn through(&self, target: Name) -> Result<BTreeSet<Name>> {
        let mut visits = Traversal::default();
        let mut group = BTreeSet::from([target]);
        let mut pending = vec![target];
        while let Some(node) = pending.pop() {
            if let Some(inputs) = self.0.get(&node) {
                visits.add(inputs.len())?;
                pending.extend(inputs.iter().copied().filter(|p| group.insert(*p)));
            }
        }
        Ok(group)
    }

    fn apply(&self, schedule: &Schedule, change: &Transformation) -> Result<Schedule> {
        let group = match change {
            Transformation::Sequence { through } => self.through(*through)?,
            _ => BTreeSet::new(),
        };
        schedule.changed(change, &group)
    }
}

impl Prepared<'_> {
    fn improve(&self, search: &Search, result: &mut Optimization) -> Result<Stop> {
        runtime::charge(Work::Region)?;
        let mut evidence = runtime::Workspace::for_model(0)?;
        let domain = self.problem.domain();
        let mut best = Schedule::from_map(self.problem.clone(), &result.best.schedule_map)?;
        let hard = self.rules.values().filter(|r| r.kind() == Kind::Before).map(|r| r.pairs());
        let graph = Predecessors::new(hard.chain(self.holds.iter()))?;
        'restart: while result.trials.len() < search.attempts {
            evidence.include::<Focus>(1)?;
            let focus = self.focus(&result.best)?;
            let priority = focus.priority(domain)?;
            let incumbent = result.best_trial;
            result.focus.insert(incumbent, focus);
            // Store only trial indices. Rebuild a tied schedule when its turn arrives.
            let mut pending = VecDeque::from([incumbent]);
            while let Some(parent) = pending.pop_front() {
                let tied;
                let base = if parent == incumbent {
                    &best
                } else {
                    tied = graph.apply(&best, &result.trials[parent - 1].change)?;
                    &tied
                };
                let (axes, phases) = base.axes()?;
                for change in proposals(search, &priority, &axes, &phases) {
                    runtime::charge(Work::Region)?;
                    let trial = result.trials.len() + 1;
                    evidence.include::<Trial>(1)?;
                    let next = graph.apply(base, &change);
                    let (verdict, accepted) = self.trial(next, &result.best)?;
                    if search.lookahead
                        && parent == incumbent
                        && matches!(verdict, Verdict::Tied(_))
                    {
                        pending.push_back(trial);
                    }
                    result.trials.push(Trial { parent, change, verdict });
                    if let Some((schedule, assessment)) = accepted {
                        best = schedule;
                        result.best = assessment;
                        result.best_trial = trial;
                        continue 'restart;
                    }
                    if trial == search.attempts {
                        return Ok(Stop::Attempts);
                    }
                }
            }
            return Ok(Stop::NeighborhoodExhausted);
        }
        Ok(Stop::Attempts)
    }
}

fn proposals<'a>(
    search: &'a Search,
    priority: &'a [Name],
    axes: &'a [usize],
    phases: &'a [usize],
) -> impl Iterator<Item = Transformation> + 'a {
    use Transformation::{Distribute, Fuse, Interchange, Sequence, Shift, Tile};
    // Moving the only statement changes no order.
    let statements = if priority.len() > 1 { priority } else { &[] };
    let fuse = axes.iter().filter_map(|&axis| {
        let phase = *phases.iter().rev().find(|&&p| p < axis)?;
        Some(Fuse { phase, axis })
    });
    let sequence = statements.iter().map(|&through| Sequence { through });
    let exchange = axes.windows(2).map(|pair| Interchange { a: pair[0], b: pair[1] });
    let tiles = axes.iter().enumerate().flat_map(|(i, &axis)| {
        let width = if axes.get(i + 1) == Some(&(axis + 1)) { 2 } else { 1 };
        search.tile_sizes.iter().map(move |&size| Tile { axis, size, width })
    });
    let distribute = axes.iter().filter_map(|&axis| {
        let phase = *phases.iter().find(|&&p| p > axis)?;
        Some(Distribute { phase, axis })
    });
    let shifts = statements.iter().flat_map(move |&statement| {
        axes.iter()
            .chain(phases)
            .flat_map(move |&axis| [-1, 1].into_iter().map(move |by| Shift { statement, axis, by }))
    });
    fuse.chain(distribute).chain(sequence).chain(exchange).chain(tiles).chain(shifts)
}
