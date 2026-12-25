//! Reprice the nondominated measurements of a checked family of affine clocks.
use super::score::{Score, TickGaps, excess};
use super::{Endpoints, PreparedStorage, check_lifetimes, unknown_pool};
use crate::runtime::Traversal;
use crate::schedule::{Schedule, search};
use crate::{Error, Int, Name, Problem, Result, Set, SharedOptions, invalid};
use std::collections::BTreeMap;

/// A legal schedule and independent maxima over the complete context.
/// Different measurements can reach their maxima on different bindings.
#[derive(Debug)]
pub struct Choice {
    pub schedule: Schedule,
    /// Physical bytes by pool.
    pub peaks: BTreeMap<Name, Int>,
    /// An alignment miss (0 or 1) or worst absolute tick gap by active rule.
    pub penalties: BTreeMap<Name, Int>,
}

/// One checked clock per nondominated vector of peaks and penalties.
/// Change capacities and weights without repeating the solver queries.
#[derive(Debug)]
pub struct Frontier {
    choices: Vec<Choice>,
    limits: BTreeMap<Name, Option<u128>>,
    preferences: BTreeMap<Name, (u32, u32)>,
}

impl PreparedStorage {
    /// Measure physical peaks and named goals without enumerating events or bindings.
    /// Every clock must satisfy the original rules globally. As for
    /// [`crate::schedule::execution::objectives::Objectives::best`], the rules must imply the
    /// lifetimes. Only the supplied context contributes to the scores.
    ///
    /// The strategy bounds the clock family. Use [`crate::Request`] to bound the work.
    /// An unbounded distance, unsupported candidate or limit aborts the
    /// search, so a partial frontier cannot certify infeasibility.
    pub(in crate::schedule) fn frontier(
        &self,
        problem: &Problem,
        strategy: &SharedOptions,
        context: &Set,
    ) -> Result<Frontier> {
        let (orders, soft) = problem.shared_goals(strategy)?.split();
        if context.parameter_guard()?.sample()?.is_none() {
            return Err(invalid("empty storage context"));
        }
        let lifetimes = problem.storage_orders(&self.0)?;
        let events = Endpoints::new(&self.0)?;
        let mut choices = Vec::<(crate::schedule::Clock, [BTreeMap<Name, Int>; 2])>::new();
        let mut retained = crate::runtime::Workspace::for_model(0)?;
        let mut frontier = Frontier {
            choices: Vec::new(),
            limits: self.0.pools.iter().map(|pool| (pool.name, pool.capacity)).collect(),
            preferences: soft.iter().map(|(_, rule, cost)| (rule.name(), *cost)).collect(),
        };
        search::visit(problem, strategy, &orders, |clock, times, _| {
            check_lifetimes(times, &lifetimes)?;
            let map = times.map(problem.domain())?;
            let gaps = TickGaps::new(&map, context)?;
            let mut penalties = BTreeMap::new();
            for (kind, rule, _) in &soft {
                penalties.insert(rule.name(), gaps.worst(*kind, rule)?);
            }
            let peaks = events.profile(&map, context, None)?.maxima()?;
            let costs = [peaks, penalties];
            let size = choices.len().saturating_mul((costs[0].len() + costs[1].len()).max(1));
            Traversal::default().add(size.saturating_mul(2))?;
            if !choices.iter().any(|(_, old)| dominates(old, &costs)) {
                choices.retain(|(_, old)| !dominates(&costs, old));
                let bytes = (choices.len() + 1)
                    .checked_mul(size_of::<Choice>())
                    .ok_or(Error::ALLOCATION)?;
                retained.resize(bytes.div_ceil(size_of::<Int>()))?;
                choices.push((clock.clone(), costs));
            }
            Ok(())
        })?;
        for (schedule, [peaks, penalties]) in choices {
            frontier.choices.push(Choice {
                schedule: problem.check_clock(schedule)?,
                peaks,
                penalties,
            });
        }
        if frontier.choices.is_empty() {
            return Err(Error::Exhausted);
        }
        Ok(frontier)
    }
}

/// Both sides measure the same pools and rules.
fn dominates(left: &[BTreeMap<Name, Int>; 2], right: &[BTreeMap<Name, Int>; 2]) -> bool {
    left.iter().zip(right).all(|(a, b)| a.values().zip(b.values()).all(|(a, b)| a <= b))
}

impl Frontier {
    pub fn choices(&self) -> &[Choice] {
        &self.choices
    }

    pub fn set_capacity(&mut self, pool: impl Into<Name>, bytes: Option<u128>) -> Result<()> {
        let pool = pool.into();
        *self.limits.get_mut(&pool).ok_or_else(|| unknown_pool(pool))? = bytes;
        Ok(())
    }

    /// Reprice an active rule. Smaller priorities come first. Zero weight
    /// disables the rule without removing its measurement.
    pub fn set_preference(
        &mut self,
        rule: impl Into<Name>,
        priority: u32,
        weight: u32,
    ) -> Result<()> {
        let rule = rule.into();
        let cost = self.preferences.get_mut(&rule);
        *cost.ok_or_else(|| invalid(format!("unknown goal '{rule}'")))? = (priority, weight);
        Ok(())
    }

    /// Minimize summed capacity excess, then weighted goal tiers, then
    /// weighted pool peaks. Omitted pool weights default to one.
    /// A positive excess proves no clock in this family fits the entire context.
    pub fn best(&self, weights: &[(Name, u32)]) -> Result<(&Choice, Int)> {
        let mut prices = BTreeMap::new();
        for &(name, weight) in weights {
            if !self.limits.contains_key(&name) || prices.insert(name, weight).is_some() {
                return Err(invalid(format!("unknown or duplicate pool '{name}'")));
            }
        }
        let mut best: Option<(Score, &Choice)> = None;
        for choice in &self.choices {
            crate::runtime::charge(crate::Work::Region)?;
            let pools = choice.peaks.iter().map(|(name, peak)| (peak.clone(), self.limits[name]));
            let mut score = Score { excess: excess(pools), ..Score::default() };
            for (name, penalty) in &choice.penalties {
                score.charge(self.preferences[name], penalty.clone());
            }
            for (name, peak) in &choice.peaks {
                score.peaks += peak * prices.get(name).copied().unwrap_or(1);
            }
            if best.as_ref().is_none_or(|(old, _)| score < *old) {
                best = Some((score, choice));
            }
        }
        let (score, choice) = best.ok_or(Error::Exhausted)?;
        Ok((choice, score.excess))
    }
}
