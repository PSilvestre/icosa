//! Recover witnesses only for violations and the current search incumbent.
use super::{Assessment, Focus, Metric, Observation, Prepared, StorageProfile, Violation};
use crate::runtime::Traversal;
use crate::{Int, Name, Result, invalid};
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
    fn maximum(&self, metric: &Metric) -> Result<(usize, &Int)> {
        self.observations
            .iter()
            .enumerate()
            .filter_map(|(i, o)| Some((i, o.values.get(metric)?)))
            .max_by_key(|(_, value)| *value)
            .ok_or_else(|| invalid(format!("missing objective observation for {metric:?}")))
    }

    fn critical(&self) -> Result<Focus> {
        let index = match self.witnesses[0] {
            Some(i) => i,
            None if self.observations[0].execution.is_some() => self.maximum(&Metric::Makespan)?.0,
            None => return Ok(Focus::General),
        };
        let Some(e) = &self.observations[index].execution else { return Ok(Focus::General) };
        let t = &e.timeline;
        let path =
            t.critical_path.iter().map(|&i| (e.order[i].clone(), t.starts[i], t.ends[i])).collect();
        Ok(Focus::Critical {
            parameters: self.observations[index].parameters.clone().unwrap(),
            path,
        })
    }
}

impl Prepared<'_> {
    /// The worst peak of every pool above its capacity.
    pub(super) fn violations(
        &self,
        observations: &[Observation],
        profile: Option<&StorageProfile<'_>>,
        serial: Option<&super::SerialSummary>,
    ) -> Result<Vec<Violation>> {
        let mut violations = Vec::new();
        for (&pool, &capacity) in &self.caps {
            let Some(capacity) = capacity else { continue };
            let metric = Metric::Peak(pool.to_string());
            // Report the first attaining binding. Search starts at the last one.
            let worst = observations.iter().rev().max_by_key(|o| &o.values[&metric]);
            let Some(worst) = worst.filter(|o| o.values[&metric] > Int::from(capacity)) else {
                continue;
            };
            let (parameters, cut) = if let Some(run) = &worst.execution {
                (worst.parameters.clone().unwrap(), vec![Int::from(run.timeline.peak_times[&pool])])
            } else if let Some(summary) = serial {
                let peak = summary
                    .peaks
                    .iter()
                    .find(|p| p.pool == pool)
                    .ok_or_else(|| invalid("missing serial peak"))?;
                (peak.parameters.clone(), peak.cut.clone())
            } else {
                let peak = profile.map(|p| p.peak(pool)).transpose()?.flatten();
                let peak = peak.ok_or_else(|| invalid("missing storage peak"))?;
                (peak.parameters, peak.cut)
            };
            let bytes = worst.values[&metric].clone();
            violations.push(Violation { pool, capacity, bytes, parameters, cut });
        }
        Ok(violations)
    }

    fn peak_focus(&self, current: &Assessment, pool: Name) -> Result<Focus> {
        if let Some(profile) = self.profile(&current.schedule_map)? {
            let peak = profile.peak(pool)?;
            return Ok(peak.map_or(Focus::General, |p| Focus::SymbolicPeak(Box::new(p))));
        }
        // An empty pool has no peak. A zero-byte allocation has one.
        let peaks = self.cases.iter().zip(&current.observations).filter_map(|(case, o)| {
            let run = o.execution.as_ref()?;
            Some((case, run, *run.timeline.peak_times.get(&pool)?))
        });
        let worst = peaks.max_by_key(|(_, run, _)| run.timeline.peaks[&pool]);
        let Some((case, run, tick)) = worst else { return Ok(Focus::General) };
        let placed = case.placed(&case.positions(&run.order)?);
        let (events, positions) = placed.ok_or_else(|| invalid("missing storage events"))?;
        let live = run.timeline.occupy(events, positions)?;
        let peak = live.peaks(Some(pool))?.into_iter().find(|p| p.pool == pool);
        let live = peak.ok_or_else(|| invalid("missing pool at peak"))?.live;
        Ok(Focus::TimedPeak { pool, parameters: case.parameters.clone(), tick, live })
    }

    pub(super) fn focus(&self, current: &Assessment) -> Result<Focus> {
        if let Some(v) = current.violations.iter().max_by_key(|v| &v.bytes - Int::from(v.capacity))
        {
            return self.peak_focus(current, v.pool);
        }
        let mut primary = BTreeSet::new();
        self.model.tiers[0].cost().collect(&mut primary)?;
        for metric in &primary {
            match metric {
                Metric::Peak(name) => return self.peak_focus(current, Name::text(name)),
                Metric::Wait(name) => {
                    let (i, maximum) = current.maximum(metric)?;
                    let rule = Name::text(name);
                    let execution = current.observations[i]
                        .execution
                        .as_ref()
                        .ok_or_else(|| invalid("missing timeline"))?;
                    return self.wait_at(&self.cases[i], execution, rule, maximum);
                }
                Metric::Work(name)
                | Metric::Gap(name)
                | Metric::Miss(name)
                | Metric::Distance(name) => {
                    let (_, maximum) = current.maximum(metric)?;
                    let pairs = self.rules[&Name::text(name)].pairs().pair_views();
                    let ends = pairs.flat_map(|pair| [pair.target.name(), pair.source.name()]);
                    return Ok(Focus::Rule {
                        metric: metric.clone(),
                        maximum: maximum.clone(),
                        statements: distinct(ends)?,
                    });
                }
                Metric::Makespan | Metric::Idle(_) | Metric::MemoryTime => (),
            }
        }
        current.critical()
    }
}
