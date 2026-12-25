//! Recover witnesses only for violations and the current search incumbent.
use super::{
    Assessment, Binding, CapacityViolation, Costs, Focus, Machine, Measurement, Metric, Prepared,
};
use crate::runtime::Traversal;
use crate::schedule::retention::{Cut, Retained, replay::Span};
use crate::{Int, Name, Result, Values};
use std::collections::BTreeSet;

/// Keep the first mention of each statement.
pub(super) fn distinct(names: impl IntoIterator<Item = Name>) -> Result<Vec<Name>> {
    let mut visits = Traversal::default();
    let mut seen = BTreeSet::new();
    let mut order = Vec::new();
    for name in names {
        visits.step()?;
        if seen.insert(name) {
            order.push(name);
        }
    }
    Ok(order)
}

impl Assessment {
    /// The last binding with the largest value, and that value.
    pub(super) fn maximum(&self, metric: &Metric) -> Option<(usize, &Int)> {
        let rows = self.observations.iter().enumerate();
        rows.filter_map(|(i, o)| Some((i, o.values.get(metric)?))).max_by_key(|(_, value)| *value)
    }

    /// Every metric of a tier has a value in each row.
    fn measured(&self, metric: &Metric) -> (usize, &Int) {
        self.maximum(metric).expect("every tier reads a measured metric")
    }

    fn critical(&self) -> Focus {
        let timed = self.observations[0].execution.is_some();
        let index = match self.witnesses[0] {
            Some(i) => i,
            None if timed => self.measured(&Metric::Makespan).0,
            None => return Focus::General,
        };
        let Measurement { execution: Some(e), parameters: Some(parameters), .. } =
            &self.observations[index]
        else {
            return Focus::General;
        };
        let t = &e.timeline;
        let path = t.critical_path.iter().map(|&i| (e.order[i].clone(), t.starts[i], t.ends[i]));
        Focus::Critical { parameters: parameters.clone(), path: path.collect() }
    }
}

impl Prepared<'_> {
    /// The worst peak of every pool above its capacity, in caller order. `locate` gives the
    /// binding and the cut of a peak, from the first row that attains it.
    pub(super) fn violations(
        &self,
        rows: &[Measurement],
        mut locate: impl FnMut(Name, &Measurement) -> Result<Option<(Values, Cut)>>,
    ) -> Result<Vec<CapacityViolation>> {
        let mut violations = Vec::new();
        for pool in self.storage.iter().flat_map(|model| &model.pools) {
            let Some(capacity) = pool.capacity else { continue };
            let metric = Metric::Peak(pool.name.to_string());
            let worst = rows.iter().rev().max_by_key(|row| &row.values[&metric]);
            let worst = worst.expect("a measurement has a row");
            let bytes = worst.values[&metric].clone();
            if bytes > Int::from(capacity) {
                let (parameters, cut) =
                    locate(pool.name, worst)?.expect("a pool with live bytes has a peak");
                let pool = Some(pool.name);
                violations.push(CapacityViolation { pool, capacity, bytes, parameters, cut });
            }
        }
        Ok(violations)
    }

    fn peak_focus(&self, current: &Assessment, pool: Name) -> Result<Focus> {
        let found = match (&self.model.machine, &current.serial) {
            (Machine::Serial { limit, costs, slots }, Some(summary)) => {
                let costs = Costs { limit: *limit, work: costs, slots: slots.as_ref() };
                self.serial_peak(summary, &current.schedule_map, costs, pool)?
            }
            (Machine::Timed { .. }, _) => self.timed_peak(current, pool)?,
            _ => {
                let profile = self.profile(&current.schedule_map)?;
                let peak = profile.map(|profile| profile.peak(pool)).transpose()?.flatten();
                return Ok(peak.map_or(Focus::General, |p| Focus::SymbolicPeak(Box::new(p))));
            }
        };
        Ok(found.map_or(Focus::General, |(case, cut, live)| Focus::Peak {
            pool,
            parameters: case.parameters.clone(),
            cut,
            live,
        }))
    }

    /// The live allocations at the peak of `pool`. A pool without allocations has none.
    fn timed_peak(
        &self,
        current: &Assessment,
        pool: Name,
    ) -> Result<Option<(&Binding, Cut, Vec<Retained>)>> {
        let peaks = self.cases.iter().zip(&current.observations).filter_map(|(case, o)| {
            let run = o.execution.as_ref()?;
            Some((case, run, run.peak_time(pool)?))
        });
        let worst = peaks.max_by_key(|(_, run, _)| run.timeline.peaks[&pool]);
        let Some((case, run, tick)) = worst else { return Ok(None) };
        let storage = case.storage.as_ref().expect("a pool peak needs storage");
        let at = case.positions(&run.order)?;
        let (starts, ends) = (&run.timeline.starts, &run.timeline.ends);
        let live = storage.occupy(|i| Span { first: starts[at[i]], last: ends[at[i]] })?;
        Ok(Some((case, Cut::Tick(tick), live.retained(pool, tick)?)))
    }

    pub(super) fn focus(&self, current: &Assessment) -> Result<Focus> {
        if let Some(v) = current.violations.iter().max_by_key(|v| &v.bytes - Int::from(v.capacity))
        {
            return v.pool.map_or(Ok(Focus::General), |pool| self.peak_focus(current, pool));
        }
        let mut primary = BTreeSet::new();
        self.model.tiers[0].cost().collect(&mut primary)?;
        for metric in &primary {
            match metric {
                Metric::Peak(name) => return self.peak_focus(current, Name::text(name)),
                Metric::Wait(name) => {
                    let (i, maximum) = current.measured(metric);
                    let run = current.observations[i].execution.as_ref();
                    let run = run.expect("a wait is measured on a timeline");
                    return self.wait_at(&self.cases[i], run, Name::text(name), maximum);
                }
                Metric::Work(name)
                | Metric::Gap(name)
                | Metric::Miss(name)
                | Metric::Distance(name) => {
                    let (_, maximum) = current.measured(metric);
                    let pairs = self.rules[&Name::text(name)].pairs().pair_views();
                    let ends = pairs.flat_map(|pair| [pair.target.name(), pair.source.name()]);
                    return Ok(Focus::Rule {
                        metric: metric.clone(),
                        maximum: maximum.clone(),
                        statements: distinct(ends)?,
                    });
                }
                Metric::Makespan
                | Metric::Idle(_)
                | Metric::MemoryTime
                | Metric::SlotPeak
                | Metric::SlotReserved => (),
            }
        }
        Ok(current.critical())
    }
}
