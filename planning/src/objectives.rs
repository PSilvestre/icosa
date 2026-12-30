//! Compare checked schedules over symbolic, serial or timed executions.
mod binding;
mod candidates;
mod capture;
mod cost;
mod evidence;
mod execution;
mod finite;
mod frontier;
mod gaps;
mod guided;
mod moves;
mod serial;
use crate::memory::Memory;
use crate::retention::{
    Cut, Endpoints, Model, Peak, PreparedStorage, Retained, StorageProfile, SymbolicPeak,
    storage_orders,
};
use crate::timeline::{Resources, Timeline};
use crate::{invalid, region};
use binding::{Binding, Inputs};
pub use candidates::{Candidate, Progress, Rejection, Source, Verdict};
pub use capture::RankingFile;
use cost::Readings;
pub use cost::{Cost, Metric, Tier};
use execution::Evaluator;
pub use frontier::{Choice, Frontier};
use gaps::TickGaps;
pub use guided::{Optimization, Search, Stop, Trial};
use icosa::runtime::Workspace;
use icosa::schedule::{Kind, Times};
use icosa::{Int, Name, Point, Problem, Relation, Result, Rule, Set, Space, Values};
pub use moves::Transformation;
use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};

/// What runs the instances of a schedule.
#[derive(serde::Deserialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
pub enum Machine {
    /// No execution. Metrics are maxima over the whole context, and only the enclosing
    /// [`Request`](icosa::Request) bounds the work.
    Symbolic,
    /// One instance at a time in schedule order.
    Serial {
        /// Bounds the bindings and each enumeration.
        limit: usize,
        /// Work of each statement, one by default.
        #[serde(deserialize_with = "crate::text::named")]
        costs: BTreeMap<Name, u64>,
        /// Buffers to place in reusable slots. The budget is a capacity.
        #[serde(deserialize_with = "Option::deserialize")]
        slots: Option<Memory>,
    },
    /// Tasks on finite resources, with the schedule as their priority.
    Timed {
        /// Bounds the bindings and each enumeration.
        limit: usize,
        #[serde(deserialize_with = "capture::resources")]
        resources: Resources,
    },
}

/// How to measure and rank schedules. A capacity counts before all tiers. Every tier is
/// minimized, the most important first.
pub struct Objectives {
    pub context: Set,
    pub machine: Machine,
    pub storage: Option<PreparedStorage>,
    pub tiers: Vec<Tier>,
}

/// Worst serial work strictly between the endpoints of one rule.
#[derive(serde::Serialize, Debug, PartialEq, Eq)]
pub struct WorkGap {
    #[serde(serialize_with = "crate::text::decimal")]
    pub cost: u128,
    pub pair: (Point, Point),
    pub parameters: Values,
}

/// Where the worst serial values occur. The first binding wins ties.
#[derive(serde::Serialize, Debug)]
pub struct SerialSummary {
    pub gaps: BTreeMap<Name, WorkGap>,
    /// One peak per pool in caller order.
    pub peaks: Vec<Peak>,
}

/// Values at one finite binding, or independent maxima in symbolic mode.
#[derive(serde::Serialize, Debug)]
pub struct Measurement {
    #[serde(rename = "metrics", serialize_with = "capture::metrics")]
    pub values: BTreeMap<Metric, Int>,
    pub execution: Option<TimedRun>,
    pub parameters: Option<Values>,
}

#[derive(Debug)]
pub struct TimedRun {
    pub order: Vec<Point>,
    pub timeline: Timeline,
}

/// A capacity that a schedule exceeds, at the binding with the most bytes.
#[derive(serde::Serialize, Debug)]
pub struct CapacityViolation {
    /// None for the slot budget.
    pub pool: Option<Name>,
    #[serde(serialize_with = "crate::text::decimal")]
    pub capacity: u128,
    /// Live bytes of a pool, or reserved bytes of all slots.
    pub bytes: Int,
    pub parameters: Values,
    /// The first step with these bytes.
    pub cut: Cut,
}

#[derive(serde::Serialize, Debug)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Focus {
    /// The allocations that are live at the peak of a finite execution.
    Peak {
        pool: Name,
        parameters: Values,
        cut: Cut,
        #[serde(rename = "allocations")]
        live: Vec<Retained>,
    },
    SymbolicPeak(Box<SymbolicPeak>),
    /// A critical path in elapsed ticks, including resource handoffs.
    #[serde(rename = "critical_path")]
    Critical {
        parameters: Values,
        #[serde(serialize_with = "capture::path")]
        path: Vec<(Point, u128, u128)>,
    },
    /// The consumer starts at `start` after the producer finishes at `end`.
    Wait {
        rule: Name,
        parameters: Values,
        before: Point,
        after: Point,
        #[serde(rename = "producer_end", serialize_with = "crate::text::decimal")]
        end: u128,
        #[serde(rename = "consumer_start", serialize_with = "crate::text::decimal")]
        start: u128,
    },
    /// Endpoint statements of the named rule, consumers first.
    Rule {
        metric: Metric,
        maximum: Int,
        statements: Vec<Name>,
    },
    General,
}

#[derive(serde::Serialize, Debug)]
pub struct Assessment {
    pub name: String,
    pub schedule_map: Relation,
    pub observations: Vec<Measurement>,
    pub scores: Vec<Int>,
    /// Top-level additive contributions for each tier at its maximum.
    pub terms: Vec<Vec<Int>>,
    /// Index of the measurement attaining each worst cost. Independent tiers have no common binding.
    pub witnesses: Vec<Option<usize>>,
    pub violations: Vec<CapacityViolation>,
    /// Bytes above each capacity, summed over the violations. Zero iff feasible.
    pub excess: Int,
    pub serial: Option<SerialSummary>,
}

impl Assessment {
    fn is_feasible(&self) -> bool {
        self.excess == Int::ZERO
    }

    /// The order of every search.
    fn key(&self) -> (&Int, &[Int]) {
        (&self.excess, &self.scores)
    }

    /// The largest value of a metric over all bindings. None if it was not measured.
    pub fn worst(&self, metric: &Metric) -> Option<&Int> {
        self.maximum(metric).map(|(_, value)| value)
    }
}

/// An [`Assessment`] without its name and map.
struct Measured {
    observations: Vec<Measurement>,
    scores: Vec<Int>,
    terms: Vec<Vec<Int>>,
    witnesses: Vec<Option<usize>>,
    violations: Vec<CapacityViolation>,
    excess: Int,
    serial: Option<SerialSummary>,
}

impl Measured {
    /// The order of [`Assessment::key`].
    fn key(&self) -> (&Int, &[Int]) {
        (&self.excess, &self.scores)
    }

    fn named(self, name: String, schedule_map: Relation) -> Assessment {
        let Self { observations, scores, terms, witnesses, violations, excess, serial } = self;
        Assessment {
            name,
            schedule_map,
            observations,
            scores,
            terms,
            witnesses,
            violations,
            excess,
            serial,
        }
    }
}

#[derive(Debug)]
pub struct Ranking {
    /// The name of the first candidate.
    pub baseline: String,
    /// None means no evaluated candidate fit. See rejections for unsolved sources.
    pub winner: Option<String>,
    /// Zero-based. Absent for a tie, a decision by capacity or a baseline without a schedule of
    /// its own name.
    pub first_difference: Option<usize>,
    pub candidates: Vec<Assessment>,
    pub exhaustive_families: Vec<String>,
    pub rejected: Vec<(String, Rejection)>,
}

impl Ranking {
    /// The first candidate with the least excess, then the least scores. It is the winner iff
    /// it fits every capacity.
    pub fn best(&self) -> Option<&Assessment> {
        self.candidates.iter().min_by_key(|candidate| candidate.key())
    }
}

struct Prepared<'a> {
    problem: &'a Problem,
    model: &'a Objectives,
    storage: Option<&'a Model>,
    /// The rules of the problem and the goals of the families.
    rules: BTreeMap<Name, &'a Rule>,
    /// Parameters of the domain and rules.
    parameters: BTreeSet<Name>,
    metrics: BTreeSet<Metric>,
    /// Each acquire before the holds of its value.
    holds: Option<Relation>,
    /// Bindings with the pairs of all `rules`. Empty in symbolic mode.
    cases: Vec<Binding>,
    /// Present with storage in symbolic mode.
    endpoints: Option<Endpoints<'a>>,
    /// Accounts for `cases`.
    space: Workspace,
}

impl Objectives {
    /// Rank in declaration order. The first feasible minimum wins exact ties.
    /// A failed work or workspace limit aborts the whole operation, including family search.
    /// A tier can name a rule of the problem or a goal of a ranked family.
    pub fn rank(&self, problem: &Problem, candidates: &[Candidate]) -> Result<Ranking> {
        let goals = Candidate::goals(candidates, problem)?;
        self.prepare(problem, &goals)?.compare(candidates)
    }

    /// Metrics can name the rules of the problem and `goals`.
    fn prepare<'a>(&'a self, problem: &'a Problem, goals: &'a [Rule]) -> Result<Prepared<'a>> {
        if self.tiers.is_empty() || region(&self.context)?.is_empty()? {
            return Err(invalid("expected cost tiers and a nonempty parameter context"));
        }
        let storage = self.storage.as_ref().map(PreparedStorage::model);
        let mut metrics = BTreeSet::new();
        for tier in &self.tiers {
            tier.prepare(&mut metrics, !matches!(self.machine, Machine::Symbolic))?;
        }
        let rules = problem.rules().iter().chain(goals);
        let parameters = rules.clone().flat_map(|r| r.pairs().parameters());
        let mut prepared = Prepared {
            problem,
            model: self,
            storage,
            rules: rules.map(|r| (r.name(), r)).collect(),
            parameters: problem.domain().parameters().iter().chain(parameters).copied().collect(),
            metrics,
            holds: storage.map(|s| storage_orders(problem, s)).transpose()?,
            cases: Vec::new(),
            endpoints: None,
            space: Workspace::new()?,
        };
        for m in &prepared.metrics {
            prepared.validate(m)?;
        }
        match &self.machine {
            Machine::Symbolic => prepared.endpoints = storage.map(Endpoints::new).transpose()?,
            Machine::Serial { limit, costs, slots } => {
                prepared.check_statements(costs.keys())?;
                prepared.enumerate(slots.as_ref(), *limit)?;
            }
            Machine::Timed { limit, resources } => {
                prepared.check_statements(resources.tasks.keys())?;
                prepared.enumerate(None, *limit)?;
                prepared.check_tasks(resources)?;
            }
        }
        Ok(prepared)
    }
}

impl Prepared<'_> {
    fn check_statements<'n>(&self, mut names: impl Iterator<Item = &'n Name>) -> Result<()> {
        let known: BTreeSet<_> = self.problem.domain().spaces().map(Space::name).collect();
        match names.find(|name| !known.contains(*name)) {
            Some(name) => Err(invalid(format!("unknown statement {name}"))),
            None => Ok(()),
        }
    }

    fn enumerate(&mut self, slots: Option<&Memory>, limit: usize) -> Result<()> {
        let rules: Vec<_> = self.rules.values().copied().collect();
        let inputs = Inputs { problem: self.problem, rules: &rules, storage: self.storage, slots };
        let context = &self.model.context;
        self.cases =
            Binding::enumerate(&inputs, context, &self.parameters, limit, &mut self.space)?;
        Ok(())
    }

    fn validate(&self, m: &Metric) -> Result<()> {
        let (serial, slots, resources) = match &self.model.machine {
            Machine::Symbolic => (false, false, None),
            Machine::Serial { slots, .. } => (true, slots.is_some(), None),
            Machine::Timed { resources, .. } => (false, false, Some(resources)),
        };
        let timed = resources.is_some();
        let rule = |s: &String| self.rules.get(&Name::text(s));
        let valid = match m {
            Metric::Gap(s) | Metric::Miss(s) => rule(s).is_some(),
            Metric::Work(s) => serial && rule(s).is_some(),
            Metric::Distance(s) => timed && rule(s).is_some(),
            Metric::Peak(s) => {
                let name = Name::text(s);
                self.storage.is_some_and(|model| model.pools.iter().any(|p| p.name == name))
            }
            Metric::Idle(s) => resources.is_some_and(|r| r.capacities.contains_key(&Name::text(s))),
            Metric::Wait(s) => timed && rule(s).is_some_and(|r| r.kind() == Kind::Before),
            Metric::MemoryTime => (timed || serial) && self.storage.is_some(),
            Metric::SlotPeak | Metric::SlotReserved => slots,
            Metric::Makespan => timed,
        };
        if !valid {
            return Err(invalid(format!("unavailable objective metric {m:?}")));
        }
        Ok(())
    }

    /// Count the pools of a checked clock in symbolic mode.
    fn profile<'c>(&'c self, clock: &'c Relation) -> Result<Option<StorageProfile<'c>>> {
        let events = self.endpoints.as_ref();
        events.map(|events| events.profile(clock, &self.model.context, None)).transpose()
    }

    fn symbolic(
        &self,
        clock: &Relation,
        profile: Option<&StorageProfile<'_>>,
    ) -> Result<Measurement> {
        let mut values = Readings::new();
        let mut gaps = None;
        for metric in &self.metrics {
            let (kind, rule) = match metric {
                Metric::Gap(rule) => (Kind::Near, rule),
                Metric::Miss(rule) => (Kind::Align, rule),
                _ => continue,
            };
            let gaps = match &mut gaps {
                Some(gaps) => gaps,
                None => gaps.insert(TickGaps::new(clock, &self.model.context)?),
            };
            let worst = gaps.worst(kind, self.rules[&Name::text(rule)])?;
            values.insert(metric.clone(), worst);
        }
        if let Some(profile) = profile {
            for (pool, bytes) in profile.maxima()? {
                values.insert(Metric::Peak(pool.to_string()), bytes);
            }
        }
        Ok(Measurement { values, execution: None, parameters: None })
    }

    /// Evaluate globally checked times in serial order. `map` is their map, if it is known.
    fn measure(&self, times: &Times, map: Option<&Relation>) -> Result<Measured> {
        let (observations, serial, violations) = match &self.model.machine {
            Machine::Symbolic => {
                let map = match map {
                    Some(map) => Cow::Borrowed(map),
                    None => Cow::Owned(times.map(self.problem.domain())?),
                };
                let profile = self.profile(&map)?;
                let rows = vec![self.symbolic(&map, profile.as_ref())?];
                let violations = self.violations(&rows, |pool, _| {
                    let peak = profile.as_ref().map(|p| p.peak(pool)).transpose()?.flatten();
                    Ok(peak.map(|peak| (peak.parameters, Cut::Time(peak.cut))))
                })?;
                (rows, None, violations)
            }
            Machine::Serial { costs, slots, .. } => {
                let budget = slots.as_ref().and_then(Memory::budget);
                let (rows, summary, over) = self.serial(times, costs, budget)?;
                let mut violations = self.violations(&rows, |pool, _| {
                    let peak = summary.peaks.iter().find(|peak| peak.pool == pool);
                    Ok(peak.and_then(|peak| Some((peak.parameters.clone(), peak.cut.clone()?))))
                })?;
                violations.extend(over);
                (rows, Some(summary), violations)
            }
            Machine::Timed { resources, .. } => {
                let clock = Evaluator::new(times, &self.cases)?;
                let rows = self.cases.iter().map(|case| self.time(case, resources, &clock));
                let rows = rows.collect::<Result<Vec<_>>>()?;
                let violations = self.violations(&rows, |pool, worst| {
                    let tick = worst.execution.as_ref().and_then(|run| run.peak_time(pool));
                    Ok(worst.parameters.clone().zip(tick.map(Cut::Tick)))
                })?;
                (rows, None, violations)
            }
        };
        let independent = self.model.tiers.iter().any(|t| matches!(t, Tier::Independent(_)));
        let maxima = if independent { maximums(&observations) } else { Readings::new() };
        let scores = self.model.tiers.iter().map(|tier| score(tier, &observations, &maxima));
        let (scores, terms, witnesses) = scores.collect::<Result<_>>()?;
        let excess = violations.iter().map(|v| &v.bytes - Int::from(v.capacity)).sum();
        Ok(Measured { observations, scores, terms, witnesses, violations, excess, serial })
    }
}

impl TimedRun {
    /// The first tick with the most live bytes of a pool.
    fn peak_time(&self, pool: Name) -> Option<u128> {
        self.timeline.peak_times.get(&pool).copied()
    }
}

fn maximums(observations: &[Measurement]) -> Readings {
    let mut values = Readings::new();
    for (metric, value) in observations.iter().flat_map(|o| &o.values) {
        let worst = values.entry(metric.clone()).or_insert_with(|| value.clone());
        if value > worst {
            worst.clone_from(value);
        }
    }
    values
}

// The index names the first measurement attaining the combined worst cost.
// Independent maxima can come from different measurements.
type Score = (Int, Vec<Int>, Option<usize>);

fn score(tier: &Tier, observations: &[Measurement], maxima: &Readings) -> Result<Score> {
    let terms = match tier.cost() {
        Cost::Sum(xs) => xs.as_slice(),
        term => std::slice::from_ref(term),
    };
    let evaluate = |values: &Readings, witness| -> Result<Score> {
        let terms = terms.iter().map(|x| x.evaluate(values)).collect::<Result<Vec<_>>>()?;
        let value = terms.iter().fold(Int::ZERO, |a, x| a + x);
        Ok((value, terms, witness))
    };
    if matches!(tier, Tier::Independent(_)) {
        return evaluate(maxima, None);
    }
    let mut best: Option<Score> = None;
    for (i, o) in observations.iter().enumerate() {
        let score = evaluate(&o.values, Some(i))?;
        if best.as_ref().is_none_or(|prev| score.0 > prev.0) {
            best = Some(score);
        }
    }
    best.ok_or_else(|| invalid("empty parameter context"))
}
