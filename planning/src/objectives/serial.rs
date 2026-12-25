//! Run a checked schedule map one instance at a time.
use super::binding::Binding;
use super::{CapacityViolation, Measurement, Metric, Prepared, Readings, SerialSummary, WorkGap};
use crate::memory::{Memory, Slots};
use crate::replay::Span;
use crate::retention::{Cut, Peak, Retained};
use icosa::runtime::charge;
use icosa::{Int, Name, Relation, Result, Rule, runtime::Work};
use num_traits::Signed;
use std::collections::BTreeMap;

/// What a serial execution costs, apart from its order.
#[derive(Clone, Copy)]
pub(super) struct Costs<'a> {
    pub(super) limit: usize,
    /// Work of each statement, one by default.
    pub(super) work: &'a BTreeMap<Name, u64>,
    pub(super) slots: Option<&'a Memory>,
}

/// The serial execution of one binding.
struct Run<'a> {
    case: &'a Binding,
    /// The first time coordinate of each instance.
    ticks: Vec<Int>,
    /// The position of each instance.
    positions: Vec<usize>,
    /// Work completed before each position, then the total.
    elapsed: Vec<u128>,
}

impl<'a> Run<'a> {
    fn new(case: &'a Binding, map: &Relation, costs: Costs<'_>) -> Result<Self> {
        charge(Work::Region, 1)?;
        let (order, times) = case.execution(map, costs.limit)?;
        let positions = case.positions(&order)?;
        let ticks = positions.iter().map(|&p| times[p].coordinates[0].clone()).collect();
        let mut elapsed = vec![0];
        let mut total = 0u128;
        for point in &order {
            total += u128::from(costs.work.get(&point.space.name()).copied().unwrap_or(1));
            elapsed.push(total);
        }
        Ok(Self { case, ticks, positions, elapsed })
    }

    /// Work strictly between two instances, in either order.
    fn between(&self, a: usize, b: usize) -> u128 {
        let (a, b) = (self.positions[a], self.positions[b]);
        self.elapsed[a.max(b)].saturating_sub(self.elapsed[a.min(b) + 1])
    }

    /// Read the distances of one rule. The result is its first pair with the most work between.
    fn rule(
        &self,
        rule: &Rule,
        pairs: &[(usize, usize)],
        values: &mut Readings,
    ) -> Option<WorkGap> {
        let apart = |&(a, b): &(usize, usize)| (&self.ticks[a] - &self.ticks[b]).abs();
        let gap = pairs.iter().map(apart).max().unwrap_or(Int::ZERO);
        let gaps = pairs.iter().rev().map(|&(a, b)| (self.between(a, b), a, b));
        let worst = gaps.max_by_key(|gap| gap.0);
        let name = rule.name().to_string();
        let work = worst.map_or(0, |(cost, ..)| cost);
        values.insert(Metric::Work(name.clone()), Int::from(work));
        values.insert(Metric::Miss(name.clone()), Int::from(gap != Int::ZERO));
        values.insert(Metric::Gap(name), gap);
        let (cost, a, b) = worst?;
        let pair = (self.case.points[a].clone(), self.case.points[b].clone());
        Some(WorkGap { cost, pair, parameters: self.case.parameters.clone() })
    }

    /// Read the pools, one peak each in caller order. A step is a position, so instances of one
    /// tick stay apart.
    fn storage(&self, values: &mut Readings) -> Result<Vec<Peak>> {
        let Some(storage) = &self.case.storage else { return Ok(Vec::new()) };
        let live = storage.occupy(|i| Span::at(self.positions[i]))?;
        let time = live.memory_time(|s| self.elapsed[s.last + 1] - self.elapsed[s.first])?;
        values.insert(Metric::MemoryTime, Int::from(time));
        let peaks = live.peaks()?.into_iter().map(|peak| {
            values.insert(Metric::Peak(peak.pool.to_string()), Int::from(peak.physical));
            peak.report(self.case.parameters.clone(), Cut::Ordinal)
        });
        Ok(peaks.collect())
    }

    /// Read the slots. The result is the excess over the budget.
    fn slots(
        &self,
        budget: Option<u128>,
        values: &mut Readings,
    ) -> Result<Option<CapacityViolation>> {
        let Some(outputs) = &self.case.slots else { return Ok(None) };
        let live = outputs.occupy(|i| Span::at(self.positions[i]))?;
        let Slots { usage, reserved_at, .. } = Slots::assign(&live)?;
        values.insert(Metric::SlotPeak, Int::from(usage.peak));
        values.insert(Metric::SlotReserved, Int::from(usage.reserved));
        let over = budget.zip(reserved_at).filter(|&(budget, _)| usage.reserved > budget);
        Ok(over.map(|(capacity, step)| CapacityViolation {
            pool: None,
            capacity,
            bytes: Int::from(usage.reserved),
            parameters: self.case.parameters.clone(),
            cut: Cut::Ordinal(step),
        }))
    }
}

impl Prepared<'_> {
    /// Measure every binding. Also gives the worst excess over the slot budget. The first
    /// binding wins ties.
    pub(super) fn serial(
        &self,
        map: &Relation,
        costs: Costs<'_>,
    ) -> Result<(Vec<Measurement>, SerialSummary, Option<CapacityViolation>)> {
        let budget = costs.slots.and_then(Memory::budget);
        let mut measurements = Vec::with_capacity(self.cases.len());
        let mut summary = SerialSummary { gaps: BTreeMap::new(), peaks: Vec::new() };
        let mut over: Option<CapacityViolation> = None;
        for case in &self.cases {
            let run = Run::new(case, map, costs)?;
            let mut values = Readings::new();
            for (rule, pairs) in self.rules.values().zip(&case.pairs) {
                if let Some(gap) = run.rule(rule, pairs, &mut values) {
                    summary.widen(rule.name(), gap);
                }
            }
            summary.raise(run.storage(&mut values)?);
            let found = run.slots(budget, &mut values)?;
            if let Some(found) = found
                && over.as_ref().is_none_or(|old| old.bytes < found.bytes)
            {
                over = Some(found);
            }
            let parameters = Some(case.parameters.clone());
            measurements.push(Measurement { values, execution: None, parameters });
        }
        Ok((measurements, summary, over))
    }

    /// The live allocations at the recorded peak of `pool`. A pool without allocations has none.
    pub(super) fn serial_peak(
        &self,
        summary: &SerialSummary,
        map: &Relation,
        costs: Costs<'_>,
        pool: Name,
    ) -> Result<Option<(&Binding, Cut, Vec<Retained>)>> {
        let peak = summary.peaks.iter().find(|peak| peak.pool == pool);
        let Some((peak, &Cut::Ordinal(step))) = peak.and_then(|p| Some((p, p.cut.as_ref()?)))
        else {
            return Ok(None);
        };
        let case = self.cases.iter().find(|case| case.parameters == peak.parameters);
        let case = case.expect("a peak names its binding");
        let run = Run::new(case, map, costs)?;
        let storage = case.storage.as_ref().expect("a pool peak needs storage");
        let live = storage.occupy(|i| Span::at(run.positions[i]))?.retained(pool, step)?;
        Ok(Some((case, Cut::Ordinal(step), live)))
    }
}

impl SerialSummary {
    fn widen(&mut self, rule: Name, gap: WorkGap) {
        if self.gaps.get(&rule).is_none_or(|old| old.cost < gap.cost) {
            self.gaps.insert(rule, gap);
        }
    }

    fn raise(&mut self, peaks: Vec<Peak>) {
        if self.peaks.is_empty() {
            self.peaks = peaks;
            return;
        }
        for (old, peak) in self.peaks.iter_mut().zip(peaks) {
            if old.physical < peak.physical {
                *old = peak;
            }
        }
    }
}
