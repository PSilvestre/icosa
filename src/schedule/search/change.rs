//! Keep a shared clock across an edit of its problem, or say why it changes.
use super::{Clock, Cost, Problem, Schedule, Score, SharedOptions};
use crate::schedule::DependenceWitness;
use crate::{Error, Int, Result};
use std::collections::BTreeMap;

/// The first reason to replace a previous shared clock after an edit.
#[derive(Clone, Debug, Eq, PartialEq)]
#[non_exhaustive]
pub enum ClockChange {
    Retained,
    /// The statement list, allowed slopes or offset box changed.
    OutsideFamily,
    /// The previous clock breaks this required pair.
    Violation(Box<DependenceWitness>),
    /// The first strictly cheaper tier. A missing old cost denotes infinity.
    Improved {
        priority: u32,
        before: Option<Int>,
        after: Int,
    },
    /// The caller requested a different ready order at the same cost.
    TieOrder,
}

impl ClockChange {
    /// The first tier where the optimum beats the score of an admissible clock.
    fn improvement(old: Score, best: &Score) -> Option<Self> {
        old.into_iter().find_map(|(priority, (_, before))| {
            let (before, after) = match (before, &best[&priority].1) {
                (before, after) if before == *after => return None,
                (Cost::Infinite, Cost::Finite(after)) => (None, after.clone()),
                (Cost::Finite(before), Cost::Finite(after)) if before > *after => {
                    (Some(before), after.clone())
                }
                _ => unreachable!("an admissible clock cannot beat the optimum"),
            };
            Some(Self::Improved { priority, before, after })
        })
    }
}

impl Problem {
    fn admits(&self, options: &SharedOptions, clock: &Clock) -> bool {
        let names: Vec<_> = clock.order.iter().map(|&(name, _)| name).collect();
        self.ranks(&names).is_ok()
            && options.coefficients.contains(&clock.coefficients)
            && clock.order.iter().all(|(_, x)| (0..=i64::from(options.max_offset)).contains(x))
    }

    /// Optimize the edited problem. Among equal scores, prefer the old clock
    /// if still admissible. Explicit tie priorities apply to the retained
    /// offsets. Both the old and returned clocks use the current hard rules.
    ///
    /// This is an opt-in secondary objective. It does not minimize a distance
    /// between different clocks when a change is necessary. The search
    /// budget bounds optimization. A request also bounds the comparison.
    pub fn reschedule(
        &self,
        options: &SharedOptions,
        previous: &Clock,
    ) -> Result<(Schedule, ClockChange)> {
        let goals = self.shared_goals(options)?;
        let (selected, score) = self.best_shared(options, &goals, None)?;
        if selected.clock().as_ref() == Some(previous) {
            return Ok((selected, ClockChange::Retained));
        }
        if !self.admits(options, previous) {
            return Ok((selected, ClockChange::OutsideFamily));
        }
        let old = match self.check_clock(previous.clone()) {
            Ok(schedule) => schedule,
            Err(Error::Violation { rule, before, after, parameters, .. }) => {
                let edge = DependenceWitness::new(rule, (*before, *after, parameters));
                return Ok((selected, ClockChange::Violation(Box::new(edge))));
            }
            Err(error) => return Err(error),
        };
        let offsets: BTreeMap<_, _> = previous.order.iter().copied().collect();
        let offsets: Vec<_> = self.domain().spaces().map(|s| offsets[&s.name()]).collect();
        let (previous_score, retied) = self.rescore(options, &goals, previous, &offsets)?;
        if let Some(why) = ClockChange::improvement(previous_score, &score) {
            return Ok((selected, why));
        }
        if let Some(clock) = retied {
            return Ok((self.check_clock(clock)?, ClockChange::TieOrder));
        }
        Ok((old, ClockChange::Retained))
    }
}
