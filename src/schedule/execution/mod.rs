//! Choose a single symbolic clock by its execution on a bounded parameter set.
pub mod objectives;
pub mod timeline;
use super::retention::replay::{PoolPeak, Span};
pub use super::retention::score::SlotUsage;
use super::retention::score::{Score, excess};
use super::retention::{Model, Peak, Violation, check_lifetimes};
use super::{Clock, Kind, Problem, Schedule, SharedOptions, goals::Objective, search};
use crate::{Error, Int, Name, Point, Result, Values, invalid};
use crate::{Relation, Rule};
use objectives::{Binding, Layout, Machine, Metric, Objectives, Observation};
use std::collections::BTreeMap;

/// Worst serial work strictly between the endpoints of one proximity rule.
#[derive(serde::Serialize, Debug, PartialEq, Eq)]
pub struct WorkGap {
    #[serde(serialize_with = "crate::schedule::solve::decimal")]
    pub cost: u128,
    pub pair: (Point, Point),
    pub parameters: Values,
}

/// The clock is legal globally. The measurements cover the specified context.
#[derive(Debug)]
pub struct Measured {
    pub schedule: Schedule,
    pub summary: SerialSummary,
    pub scores: Vec<Int>,
    pub excess: Int,
}

#[derive(serde::Serialize, Debug)]
pub struct SerialSummary {
    pub gaps: BTreeMap<Name, WorkGap>,
    pub slots: Option<SlotUsage>,
    pub peaks: Vec<Peak>,
    #[serde(serialize_with = "crate::schedule::solve::decimal")]
    pub memory_time: u128,
    pub first_over: Option<Box<Violation>>,
}

/// The serial execution of one case. Reuse the buffers between clocks.
#[derive(Default)]
struct Serial {
    /// Tick, statement rank and instance. Instances in point order break ties.
    order: Vec<(Int, usize, usize)>,
    /// The position of each instance in `order`.
    positions: Vec<usize>,
    /// Work completed before each position, then the total.
    elapsed: Vec<u128>,
}

impl Serial {
    fn prefix(&mut self, case: &Binding) -> Result<()> {
        self.positions.resize(self.order.len(), 0);
        self.elapsed.clear();
        let mut total = 0u128;
        crate::runtime::Traversal::default().add(self.order.len())?;
        for (position, &(_, _, i)) in self.order.iter().enumerate() {
            self.positions[i] = position;
            self.elapsed.push(total);
            total = total.checked_add(u128::from(case.costs[i])).ok_or(Error::ALLOCATION)?;
        }
        self.elapsed.push(total);
        Ok(())
    }

    fn tick(&self, instance: usize) -> &Int {
        &self.order[self.positions[instance]].0
    }

    /// Work strictly between two instances, in either order.
    fn between(&self, a: usize, b: usize) -> u128 {
        let (a, b) = (self.positions[a], self.positions[b]);
        self.elapsed[a.max(b)].saturating_sub(self.elapsed[a.min(b) + 1])
    }
}

/// Independent maxima of one clock over all cases. The first case wins ties.
#[derive(Default)]
struct Assessment {
    slots: Option<SlotUsage>,
    gaps: BTreeMap<Name, WorkGap>,
    /// The worst cost of each goal: intervening work, or one for a missed alignment.
    costs: Vec<u128>,
    /// The physical peak of each pool in caller order, with its binding.
    pools: BTreeMap<usize, (Values, PoolPeak<usize>)>,
    memory_time: u128,
}

impl Assessment {
    fn measure(
        clock: &Clock,
        rank_of: impl Fn(Name) -> usize,
        cases: &[Binding],
        goals: &[Objective],
        serial: &mut Serial,
    ) -> Result<Self> {
        let mut worst = Self { costs: vec![0; goals.len()], ..Self::default() };
        for case in cases {
            crate::runtime::charge(crate::Work::Region)?;
            clock.timestamps(&case.points, &rank_of, &mut serial.order);
            serial.order.sort_unstable();
            serial.prefix(case)?;
            worst.price(case, goals, serial);
            worst.layout(case, serial, None)?;
        }
        Ok(worst)
    }
    fn layout(
        &mut self,
        case: &Binding,
        serial: &Serial,
        mut row: Option<&mut Observation>,
    ) -> Result<()> {
        if let Some((graph, nodes)) = &case.slots {
            let found = graph.usage(serial.order.iter().map(|&(_, _, i)| nodes[i]))?;
            let slots = self.slots.get_or_insert_default();
            slots.peak_bytes = slots.peak_bytes.max(found.peak_bytes);
            slots.reserved_bytes = slots.reserved_bytes.max(found.reserved_bytes);
        }
        // Storage steps are serial positions, so instances of one tick stay apart.
        let Some(storage) = &case.storage else { return Ok(()) };
        let steps = case.events.iter().map(|&i| Span::at(serial.positions[i]));
        let live = storage.occupy(steps.collect())?;
        let elapsed = |s: Span<usize>| serial.elapsed[s.last + 1] - serial.elapsed[s.first];
        let time = live.memory_time(elapsed)?;
        self.memory_time = self.memory_time.max(time);
        if let Some(o) = row.as_mut() {
            o.values.insert(Metric::MemoryTime, Int::from(time));
        }
        for (i, peak) in live.peaks(None)?.into_iter().enumerate() {
            if let Some(o) = row.as_mut() {
                o.values.insert(Metric::Peak(peak.pool.to_string()), Int::from(peak.physical));
            }
            if self.pools.get(&i).is_none_or(|(_, old)| old.physical < peak.physical) {
                self.pools.insert(i, (case.parameters.clone(), peak));
            }
        }
        Ok(())
    }

    fn price(&mut self, case: &Binding, goals: &[Objective], serial: &Serial) {
        for (i, ((kind, rule, _), pairs)) in goals.iter().zip(&case.pairs).enumerate() {
            if *kind == Kind::Align {
                let missed = |&(a, b): &(usize, usize)| serial.tick(a) != serial.tick(b);
                self.costs[i] = u128::from(self.costs[i] > 0 || pairs.iter().any(missed));
                continue;
            }
            let work = self.work(case, serial, rule.name(), pairs);
            self.costs[i] = self.costs[i].max(work);
        }
    }

    fn work(
        &mut self,
        case: &Binding,
        serial: &Serial,
        name: Name,
        pairs: &[(usize, usize)],
    ) -> u128 {
        let gaps = pairs.iter().rev().map(|&(a, b)| (serial.between(a, b), a, b));
        let Some((cost, a, b)) = gaps.max_by_key(|gap| gap.0) else {
            return 0;
        };
        if self.gaps.get(&name).is_none_or(|old| old.cost < cost) {
            let pair = (case.points[a].clone(), case.points[b].clone());
            self.gaps.insert(name, WorkGap { cost, pair, parameters: case.parameters.clone() });
        }
        cost
    }

    fn report(self) -> SerialSummary {
        let mut peaks = Vec::with_capacity(self.pools.len());
        let mut violation = None;
        for (parameters, peak) in self.pools.into_values() {
            let cut = peak.step.map(Int::from).into_iter().collect();
            match peak.report(parameters, cut) {
                Ok(peak) => peaks.push(peak),
                Err(found) => {
                    peaks.push(found.peak.clone());
                    violation.get_or_insert(found);
                }
            }
        }
        SerialSummary {
            gaps: self.gaps,
            slots: self.slots,
            peaks,
            memory_time: self.memory_time,
            first_over: violation,
        }
    }

    fn score(
        &self,
        goals: &[Objective],
        layout: &Layout,
        memory_time: Option<(u32, u32)>,
    ) -> Score {
        let mut score = if let (Layout::Slots(memory), Some(slots)) = (layout, self.slots) {
            memory.score(slots)
        } else {
            let pools = self.pools.values().map(|(_, p)| (Int::from(p.physical), p.capacity));
            Score { excess: excess(pools), ..Score::default() }
        };
        for (&(_, _, tier), &cost) in goals.iter().zip(&self.costs) {
            score.charge(tier, cost);
        }
        if let Some(tier) = memory_time {
            score.charge(tier, self.memory_time);
        }
        score
    }
}

impl Objectives {
    /// Keep the first checked clock minimizing excess, slot use and goal tiers. An empty search
    /// returns [`Error::Exhausted`]. Limits propagate unchanged.
    pub fn best(
        &self,
        problem: &Problem,
        strategy: &SharedOptions,
        memory_time: Option<(u32, u32)>,
    ) -> Result<Measured> {
        if !matches!(self.machine, Machine::Serial) || !self.tiers.is_empty() {
            return Err(invalid("best needs serial execution and family pricing"));
        }
        let storage = self.layout.storage();
        if memory_time.is_some_and(|(_, w)| w == 0 || storage.is_none()) {
            return Err(invalid("memory-time needs pools and a positive weight"));
        }
        let (required, goals) = problem.shared_goals(strategy)?.split();
        let lifetimes = storage.map(|model| problem.storage_orders(model)).transpose()?;
        let rules: Vec<_> = goals.iter().map(|(_, rule, _)| rule).collect();
        let mut space = crate::runtime::Workspace::for_model(0)?;
        space.include::<Assessment>(2)?;
        let cases = Binding::enumerate(self, problem, &rules, &mut space)?;
        let _scratch = reserve(&cases)?;
        let mut serial = Serial::default();
        let mut best: Option<(Score, Clock, Assessment)> = None;
        search::visit(problem, strategy, &required, |clock, times, ranks| {
            if let Some(lifetimes) = &lifetimes {
                check_lifetimes(times, lifetimes)?;
            }
            let rank_of = |name| ranks[problem.0.ids[&name]];
            let found = Assessment::measure(clock, rank_of, &cases, &goals, &mut serial)?;
            let score = found.score(&goals, &self.layout, memory_time);
            if best.as_ref().is_none_or(|(old, ..)| score < *old) {
                best = Some((score, clock.clone(), found));
            }
            Ok(())
        })?;
        let (score, clock, found) = best.ok_or(Error::Exhausted)?;
        if let Layout::Slots(memory) = &self.layout {
            memory.enforce(score.slots.unwrap_or_default())?;
        }
        Ok(Measured {
            schedule: problem.check_clock(clock)?,
            summary: found.report(),
            scores: score.goals.into_values().collect(),
            excess: score.excess,
        })
    }
}

impl Layout {
    fn storage(&self) -> Option<&Model> {
        match self {
            Self::Pools(s) => Some(s.model()),
            _ => None,
        }
    }
}

fn reserve(cases: &[Binding]) -> Result<crate::runtime::Workspace> {
    let n = cases.iter().map(|c| c.costs.len()).max().unwrap_or(0);
    let mut space = crate::runtime::Workspace::for_model(0)?;
    space.include::<(Int, usize, usize)>(n)?;
    space.include::<usize>(n)?;
    space.include::<u128>(n + 1)?;

    Ok(space)
}

fn observe(
    cases: &[Binding],
    rules: &[&Rule],
    map: &Relation,
    limit: usize,
) -> Result<(Vec<Observation>, SerialSummary)> {
    use num_traits::Signed;
    let _scratch = reserve(cases)?;
    let mut serial = Serial::default();
    let mut worst = Assessment::default();
    let mut observations = Vec::new();
    for binding in cases {
        crate::runtime::charge(crate::Work::Region)?;
        let mut list = map.pairs(&binding.parameters, limit)?;
        list.sort_unstable_by(|(_, a), (_, b)| a.coordinates.cmp(&b.coordinates));
        serial.order.clear();
        for (p, t) in list {
            let index =
                binding.points.binary_search(&p).map_err(|_| invalid("unknown scheduled point"))?;
            serial.order.push((t.coordinates[0].clone(), 0, index));
        }
        serial.prefix(binding)?;
        let mut values = BTreeMap::new();
        for (rule, pairs) in rules.iter().zip(&binding.pairs) {
            let name = rule.name();
            let gap = pairs
                .iter()
                .map(|&(a, b)| (serial.tick(a) - serial.tick(b)).abs())
                .max()
                .unwrap_or(Int::ZERO);
            let work = worst.work(binding, &serial, name, pairs);
            values.insert(Metric::Work(name.to_string()), Int::from(work));
            values.insert(Metric::Miss(name.to_string()), Int::from(gap != Int::ZERO));
            values.insert(Metric::Gap(name.to_string()), gap);
        }
        let mut row =
            Observation { parameters: Some(binding.parameters.clone()), values, execution: None };
        worst.layout(binding, &serial, Some(&mut row))?;
        observations.push(row);
    }
    Ok((observations, worst.report()))
}
