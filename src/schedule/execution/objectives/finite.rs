//! Run a checked schedule map on finite resources at one binding.
use super::Binding;
use super::{Focus, Metric, Observation, Prepared, Readings, Resources, TimedRun, Timeline};
use crate::runtime::Traversal;
use crate::{Int, Kind, Name, Relation, Result, invalid};
use num_traits::Signed;
use std::collections::BTreeSet;

impl Prepared<'_> {
    /// Check overrides against all enumerated instances.
    pub(super) fn check_tasks(&self, resources: &Resources) -> Result<()> {
        resources.validate()?;
        let problem = self.problem;
        if let Some(name) = resources.tasks.keys().find(|&&n| !problem.has_statement(n)) {
            return Err(invalid(format!("task for unknown statement {name}")));
        }
        let points: BTreeSet<_> = self.cases.iter().flat_map(|case| &case.points).collect();
        for point in &points {
            resources.task(point)?;
        }
        if resources.overrides.keys().any(|p| !points.contains(p)) {
            return Err(invalid("task override outside context"));
        }
        Ok(())
    }

    /// Time one case and read its metrics. Launch distances are read on request.
    pub(super) fn time(
        &self,
        case: &Binding,
        resources: &Resources,
        clock: &Relation,
    ) -> Result<Observation> {
        let mut list = clock.pairs(&case.parameters, self.model.limit)?;
        list.sort_unstable_by(|(_, x), (_, y)| x.coordinates.cmp(&y.coordinates));
        let (order, times): (Vec<_>, Vec<_>) = list.into_iter().unzip();
        let at = case.positions(&order)?;
        let rules = self.rules.values().zip(&case.pairs);
        let required = rules.clone().filter(|(rule, _)| rule.kind() == Kind::Before);
        let edges = required.flat_map(|(_, pairs)| pairs).map(|&(a, b)| (at[a], at[b]));
        let edges: Vec<_> = edges.collect();
        let (timeline, launches) = resources.simulate(&order, &edges, case.placed(&at))?;
        let mut values = readings(&timeline, case.storage.is_some());
        for (rule, pairs) in rules {
            let (mut wait, mut gap) = (0, Int::ZERO);
            for &(a, b) in pairs {
                let (i, j) = (at[a], at[b]);
                gap = gap.max((&times[i].coordinates[0] - &times[j].coordinates[0]).abs());
                if rule.kind() == Kind::Before {
                    wait = wait.max(timeline.starts[j] - timeline.ends[i]);
                }
            }
            let name = rule.name().to_string();
            let distance = Metric::Distance(name.clone());
            if self.metrics.contains(&distance) {
                let apart = |&(a, b): &(usize, usize)| launches[at[a]].abs_diff(launches[at[b]]);
                values.insert(distance, Int::from(pairs.iter().map(apart).max().unwrap_or(0)));
            }
            values.insert(Metric::Miss(name.clone()), Int::from(gap != Int::ZERO));
            values.insert(Metric::Gap(name.clone()), gap);
            if rule.kind() == Kind::Before {
                values.insert(Metric::Wait(name), Int::from(wait));
            }
        }
        let execution = TimedRun { order, timeline };
        Ok(Observation {
            values,
            execution: Some(execution),
            parameters: Some(case.parameters.clone()),
        })
    }

    /// The first pair of `rule` that waits for `ticks`.
    pub(super) fn wait_at(
        &self,
        case: &Binding,
        execution: &TimedRun,
        rule: Name,
        ticks: &Int,
    ) -> Result<Focus> {
        let index = self.rules.keys().position(|&name| name == rule);
        let index = index.ok_or_else(|| invalid("missing timed rule"))?;
        let at = case.positions(&execution.order)?;
        let timeline = &execution.timeline;
        let mut visits = Traversal::default();
        for &(a, b) in &case.pairs[index] {
            visits.step()?;
            let (end, start) = (timeline.ends[at[a]], timeline.starts[at[b]]);
            if Int::from(start - end) == *ticks {
                return Ok(Focus::Wait {
                    rule,
                    parameters: case.parameters.clone(),
                    before: case.points[a].clone(),
                    after: case.points[b].clone(),
                    end,
                    start,
                });
            }
        }
        Ok(Focus::General)
    }
}

fn readings(timeline: &Timeline, stored: bool) -> Readings {
    let mut values = Readings::from([(Metric::Makespan, Int::from(timeline.makespan))]);
    for (resource, &idle) in &timeline.idle {
        values.insert(Metric::Idle(resource.to_string()), Int::from(idle));
    }
    if stored {
        values.insert(Metric::MemoryTime, Int::from(timeline.memory_time));
    }
    for (pool, &bytes) in &timeline.peaks {
        values.insert(Metric::Peak(pool.to_string()), Int::from(bytes));
    }
    values
}
