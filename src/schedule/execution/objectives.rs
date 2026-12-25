//! Compare checked schedules over symbolic, serial or timed executions.
mod binding;
mod candidates;
mod capture;
mod cost;
mod evidence;
mod finite;
mod guided;
pub use crate::schedule::loops::Transformation;
use crate::schedule::{
    retention::score::{TickGaps, excess},
    retention::{Endpoints, PreparedStorage, Retained, StorageProfile, SymbolicPeak},
    timeline::{Resources, Timeline},
};
use crate::{Int, Kind, Name, Point, Problem, Relation, Result, Rule, Set, Values, invalid};
pub(super) use binding::Binding;
pub use candidates::{Candidate, Progress, Rejection, Source, Verdict};
pub use capture::rank_json;
use cost::Readings;
pub use cost::{Cost, Metric, Tier};
pub use guided::{Optimization, Search, Stop, Trial};
use std::collections::{BTreeMap, BTreeSet};

pub use super::{Measured, SerialSummary, SlotUsage, WorkGap};
pub use crate::schedule::retention::{Choice, Frontier};

#[derive(serde::Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Machine {
    Symbolic,
    Serial,
    Timed(#[serde(deserialize_with = "capture::timed")] Resources),
}

pub enum Layout {
    None,
    Pools(PreparedStorage),
    Slots(crate::schedule::memory::Memory),
}

/// All tiers are minimized, most important first. The limit applies per
/// enumeration. Symbolic counting obeys only the enclosing Request.
pub struct Objectives {
    pub context: Set,
    pub limit: usize,
    pub machine: Machine,
    pub layout: Layout,
    pub costs: BTreeMap<Name, u64>,
    pub tiers: Vec<Tier>,
}

/// Values at one finite binding, or independent maxima in symbolic mode.
#[derive(serde::Serialize, Debug)]
pub struct Observation {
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

/// An attaining elapsed tick or symbolic timestamp cut.
#[derive(serde::Serialize, Debug)]
pub struct Violation {
    pub pool: Name,
    #[serde(serialize_with = "crate::schedule::solve::decimal")]
    pub capacity: u128,
    pub bytes: Int,
    pub parameters: Values,
    pub cut: Vec<Int>,
}

#[derive(serde::Serialize, Debug)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Focus {
    TimedPeak {
        pool: Name,
        parameters: Values,
        #[serde(rename = "tick", serialize_with = "crate::schedule::solve::decimal")]
        tick: u128,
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
        #[serde(rename = "producer_end", serialize_with = "crate::schedule::solve::decimal")]
        end: u128,
        #[serde(rename = "consumer_start", serialize_with = "crate::schedule::solve::decimal")]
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
    pub observations: Vec<Observation>,
    pub scores: Vec<Int>,
    /// Top-level additive contributions for each tier at its maximum.
    pub terms: Vec<Vec<Int>>,
    /// Observation attaining each worst cost. Independent tiers have no common binding.
    pub witnesses: Vec<Option<usize>>,
    pub violations: Vec<Violation>,
    /// Sum over pools of the worst excess, zero iff feasible.
    pub excess: Int,
    pub serial: Option<SerialSummary>,
}

impl Assessment {
    fn is_feasible(&self) -> bool {
        self.excess == Int::ZERO
    }

    fn key(&self) -> (&Int, Option<SlotUsage>, &[Int]) {
        (&self.excess, self.serial.as_ref().and_then(|s| s.slots), &self.scores)
    }
}

#[derive(Debug)]
pub struct Ranking {
    pub baseline: String,
    /// None means no evaluated candidate fit. See rejections for unsolved sources.
    pub winner: Option<String>,
    /// Zero-based. Absent for a tie, a rejected baseline or a decision by capacity.
    pub first_difference: Option<usize>,
    pub candidates: Vec<Assessment>,
    pub exhaustive_families: Vec<String>,
    pub rejected: Vec<(String, Rejection)>,
}

struct Prepared<'a> {
    space: crate::runtime::Workspace,
    problem: &'a Problem,
    model: &'a Objectives,
    rules: BTreeMap<Name, &'a Rule>,
    /// Parameters of the domain and rules.
    parameters: BTreeSet<Name>,
    metrics: BTreeSet<Metric>,
    /// Each acquire before the holds of its value.
    holds: Option<Relation>,
    caps: BTreeMap<Name, Option<u128>>,
    /// Bindings with the pairs of all `rules`. Empty in symbolic mode.
    cases: Vec<Binding>,
    /// Present with storage and without resources.
    endpoints: Option<Endpoints<'a>>,
}

impl Objectives {
    /// Rank in declaration order. The first feasible minimum wins exact ties.
    /// A failed work limit aborts the whole operation, including family search.
    pub fn rank(&self, problem: &Problem, candidates: &[Candidate]) -> Result<Ranking> {
        self.prepare(problem)?.compare(candidates)
    }

    /// Retain checked schedules with nondominated symbolic peaks and penalties.
    pub fn frontier(&self, problem: &Problem, family: &crate::SharedOptions) -> Result<Frontier> {
        let Layout::Pools(storage) = &self.layout else {
            return Err(invalid("frontier needs pools"));
        };
        if !matches!(self.machine, Machine::Symbolic)
            || !self.tiers.is_empty()
            || !self.costs.is_empty()
        {
            return Err(invalid("frontier needs symbolic execution and family pricing"));
        }
        storage.frontier(problem, family, &self.context)
    }
    fn prepare<'a>(&'a self, problem: &'a Problem) -> Result<Prepared<'a>> {
        if self.tiers.is_empty() || self.context.parameter_guard()?.sample()?.is_none() {
            return Err(invalid("expected cost tiers and a nonempty parameter context"));
        }
        let storage = self.layout.storage();
        if !matches!(self.machine, Machine::Serial)
            && (!self.costs.is_empty() || matches!(self.layout, Layout::Slots(_)))
        {
            return Err(invalid("statement costs and slots require serial execution"));
        }
        let mut metrics = BTreeSet::new();
        for tier in &self.tiers {
            tier.prepare(&mut metrics, !matches!(self.machine, Machine::Symbolic))?;
        }
        let holds = storage.map(|s| problem.storage_orders(s)).transpose()?;
        let caps = storage.iter().flat_map(|s| &s.pools).map(|p| (p.name, p.capacity)).collect();
        let parameters = problem.rules().iter().flat_map(|r| r.pairs().parameters());
        let mut prepared = Prepared {
            space: crate::runtime::Workspace::for_model(0)?,
            problem,
            model: self,
            rules: problem.rules().iter().map(|r| (r.name(), r)).collect(),
            parameters: problem.domain().parameters().iter().chain(parameters).copied().collect(),
            metrics,
            holds,
            caps,
            cases: Vec::new(),
            endpoints: None,
        };
        for m in &prepared.metrics {
            prepared.validate(m)?;
        }
        if matches!(self.machine, Machine::Symbolic) {
            prepared.endpoints = storage.map(Endpoints::new).transpose()?;
        } else {
            let rules: Vec<_> = prepared.rules.values().copied().collect();
            prepared.cases = Binding::enumerate(self, problem, &rules, &mut prepared.space)?;
            if let Machine::Timed(resources) = &self.machine {
                prepared.check_tasks(resources)?;
            }
        }
        Ok(prepared)
    }
}

impl Prepared<'_> {
    fn bindings(&self) -> usize {
        self.cases.len().max(1)
    }
    fn validate(&self, m: &Metric) -> Result<()> {
        let resources = match &self.model.machine {
            Machine::Timed(r) => Some(r),
            _ => None,
        };
        let rule = |s: &String| self.rules.get(&Name::text(s));
        let valid = match m {
            Metric::Gap(s) | Metric::Miss(s) => rule(s).is_some(),
            Metric::Work(s) => matches!(self.model.machine, Machine::Serial) && rule(s).is_some(),
            Metric::Distance(s) => resources.is_some() && rule(s).is_some(),
            Metric::Peak(s) => self.caps.contains_key(&Name::text(s)),
            Metric::Idle(s) => resources.is_some_and(|r| r.capacities.contains_key(&Name::text(s))),
            Metric::Wait(s) => {
                resources.is_some() && rule(s).is_some_and(|r| r.kind() == Kind::Before)
            }
            Metric::MemoryTime => {
                (resources.is_some() || matches!(self.model.machine, Machine::Serial))
                    && self.model.layout.storage().is_some()
            }
            Metric::Makespan => resources.is_some(),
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
    ) -> Result<Observation> {
        let mut values = Readings::new();
        let gaps = TickGaps::new(clock, &self.model.context)?;
        for metric in &self.metrics {
            let (kind, rule) = match metric {
                Metric::Gap(rule) => (Kind::Near, rule),
                Metric::Miss(rule) => (Kind::Align, rule),
                _ => continue,
            };
            let worst = gaps.worst(kind, self.rules[&Name::text(rule)])?;
            values.insert(metric.clone(), worst);
        }
        if let Some(profile) = profile {
            for (pool, bytes) in profile.maxima()? {
                values.insert(Metric::Peak(pool.to_string()), bytes);
            }
        }
        Ok(Observation { values, execution: None, parameters: None })
    }

    /// Evaluate one globally checked priority.
    fn measure(&self, name: String, schedule_map: Relation) -> Result<Assessment> {
        let profile = self.profile(&schedule_map)?;
        let mut serial = None;
        let observations = if matches!(self.model.machine, Machine::Serial) {
            let rules: Vec<_> = self.rules.values().copied().collect();
            let (rows, summary) =
                super::observe(&self.cases, &rules, &schedule_map, self.model.limit)?;
            serial = Some(summary);
            rows
        } else if let Machine::Timed(resources) = &self.model.machine {
            let cases = self.cases.iter();
            cases.map(|c| self.time(c, resources, &schedule_map)).collect::<Result<Vec<_>>>()?
        } else {
            vec![self.symbolic(&schedule_map, profile.as_ref())?]
        };
        let violations = self.violations(&observations, profile.as_ref(), serial.as_ref())?;
        let independent = self.model.tiers.iter().any(|t| matches!(t, Tier::Independent(_)));
        let maxima = if independent { maximums(&observations) } else { Readings::new() };
        let scores = self.model.tiers.iter().map(|tier| score(tier, &observations, &maxima));
        let (scores, terms, witnesses) = scores.collect::<Result<_>>()?;
        let excess = if let (Layout::Slots(m), Some(slots)) =
            (&self.model.layout, serial.as_ref().and_then(|s| s.slots))
        {
            m.score(slots).excess
        } else {
            excess(violations.iter().map(|v| (v.bytes.clone(), Some(v.capacity))))
        };
        Ok(Assessment {
            name,
            schedule_map,
            observations,
            scores,
            terms,
            witnesses,
            violations,
            excess,
            serial,
        })
    }
}

fn maximums(observations: &[Observation]) -> Readings {
    let mut values = Readings::new();
    for (metric, value) in observations.iter().flat_map(|o| &o.values) {
        let worst = values.entry(metric.clone()).or_insert_with(|| value.clone());
        if value > worst {
            worst.clone_from(value);
        }
    }
    values
}

// The index names the first observation attaining the combined worst cost.
// Independent maxima can come from different observations.
type Score = (Int, Vec<Int>, Option<usize>);

fn score(tier: &Tier, observations: &[Observation], maxima: &Readings) -> Result<Score> {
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
