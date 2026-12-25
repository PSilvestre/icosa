//! Run a checked clock one instance at a time.
use super::binding::Binding;
use super::execution::{Evaluator, Execution};
use super::{CapacityViolation, Measurement, Metric, Prepared, Readings, SerialSummary, WorkGap};
use crate::memory::Slots;
use crate::replay::Span;
use crate::retention::{Cut, Peak, Retained};
use icosa::runtime::charge;
use icosa::schedule::Times;
use icosa::{Int, Name, Result, Rule, runtime::Work};
use std::collections::BTreeMap;
use std::slice;

/// The serial execution of one binding.
struct Run<'a> {
    case: &'a Binding,
    execution: Execution,
    /// Work completed before each position, then the total.
    elapsed: Vec<u128>,
}

impl<'a> Run<'a> {
    /// `costs` is the work of each statement, one by default.
    fn new(case: &'a Binding, clock: &Evaluator<'_>, costs: &BTreeMap<Name, u64>) -> Result<Self> {
        charge(Work::Region, 1)?;
        let execution = clock.at(case)?;
        let mut elapsed = vec![0];
        let mut total = 0u128;
        for &i in &execution.instances {
            let cost = costs.get(&case.points[i].space.name());
            total += u128::from(cost.copied().unwrap_or(1));
            elapsed.push(total);
        }
        Ok(Self { case, execution, elapsed })
    }

    /// The step of an instance.
    fn step(&self, instance: usize) -> Span<usize> {
        Span::at(self.execution.positions[instance])
    }

    /// Work strictly between two instances, in either order.
    fn between(&self, a: usize, b: usize) -> u128 {
        let (a, b) = (self.execution.positions[a], self.execution.positions[b]);
        self.elapsed[a.max(b)].saturating_sub(self.elapsed[a.min(b) + 1])
    }

    /// Read the distances of one rule. The result is the most work between a pair, and the first
    /// such pair.
    fn rule(
        &self,
        rule: &Rule,
        pairs: &[(usize, usize)],
        values: &mut Readings,
    ) -> Option<(u128, usize, usize)> {
        let gap = self.execution.gap(pairs);
        let gaps = pairs.iter().rev().map(|&(a, b)| (self.between(a, b), a, b));
        let worst = gaps.max_by_key(|gap| gap.0);
        let name = rule.name().to_string();
        let work = worst.map_or(0, |(cost, ..)| cost);
        values.insert(Metric::Work(name.clone()), Int::from(work));
        values.insert(Metric::Miss(name.clone()), Int::from(gap != Int::ZERO));
        values.insert(Metric::Gap(name), gap);
        worst
    }

    /// Read the pools, one peak each in caller order. A step is a position, so instances of one
    /// tick stay apart.
    fn storage(&self, values: &mut Readings) -> Result<Vec<Peak>> {
        let Some(storage) = &self.case.storage else { return Ok(Vec::new()) };
        let live = storage.occupy(|i| self.step(i))?;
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
        let live = outputs.occupy(|i| self.step(i))?;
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
    /// Measure every binding. Also gives the worst excess over the slot `budget`. The first
    /// binding wins ties.
    pub(super) fn serial(
        &self,
        times: &Times,
        costs: &BTreeMap<Name, u64>,
        budget: Option<u128>,
    ) -> Result<(Vec<Measurement>, SerialSummary, Option<CapacityViolation>)> {
        let clock = Evaluator::new(times, &self.cases)?;
        let mut measurements = Vec::with_capacity(self.cases.len());
        let mut summary = SerialSummary { gaps: BTreeMap::new(), peaks: Vec::new() };
        let mut over: Option<CapacityViolation> = None;
        for case in &self.cases {
            let run = Run::new(case, &clock, costs)?;
            let mut values = Readings::new();
            for (rule, pairs) in self.rules.values().zip(&case.pairs) {
                if let Some(worst) = run.rule(rule, pairs, &mut values) {
                    summary.widen(rule.name(), case, worst);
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
        times: &Times,
        costs: &BTreeMap<Name, u64>,
        pool: Name,
    ) -> Result<Option<(&Binding, Cut, Vec<Retained>)>> {
        let peak = summary.peaks.iter().find(|peak| peak.pool == pool);
        let Some((peak, &Cut::Ordinal(step))) = peak.and_then(|p| Some((p, p.cut.as_ref()?)))
        else {
            return Ok(None);
        };
        let case = self.cases.iter().find(|case| case.parameters == peak.parameters);
        let case = case.expect("a peak names its binding");
        let run = Run::new(case, &Evaluator::new(times, slice::from_ref(case))?, costs)?;
        let storage = case.storage.as_ref().expect("a pool peak needs storage");
        let live = storage.occupy(|i| run.step(i))?.retained(pool, step)?;
        Ok(Some((case, Cut::Ordinal(step), live)))
    }
}

impl SerialSummary {
    fn widen(&mut self, rule: Name, case: &Binding, (cost, a, b): (u128, usize, usize)) {
        if self.gaps.get(&rule).is_none_or(|old| old.cost < cost) {
            let pair = (case.points[a].clone(), case.points[b].clone());
            let parameters = case.parameters.clone();
            self.gaps.insert(rule, WorkGap { cost, pair, parameters });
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
