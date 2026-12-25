//! Reprice the nondominated measurements of a checked family of affine clocks.
use super::gaps::TickGaps;
use crate::retention::{Endpoints, PreparedStorage, check_lifetimes, storage_orders, unknown_pool};
use crate::{invalid, region, traverse};
use icosa::runtime::Workspace;
use icosa::schedule::Clock;
use icosa::{Error, Int, Name, Problem, Result, Schedule, Set, schedule::SharedOptions};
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

impl Frontier {
    /// Measure physical peaks and the goals of `family` over `context`, without enumerating
    /// events or bindings. Every clock satisfies the original rules globally. The rules must
    /// imply the lifetimes.
    ///
    /// An unbounded distance or a limit stops the search with an error, because a partial
    /// frontier cannot certify infeasibility.
    pub fn new(
        problem: &Problem,
        storage: &PreparedStorage,
        family: &SharedOptions,
        context: &Set,
    ) -> Result<Self> {
        let goals = problem.soft_goals(family)?;
        if region(context)?.is_empty()? {
            return Err(invalid("empty storage context"));
        }
        let model = storage.model();
        let lifetimes = storage_orders(problem, model)?;
        let events = Endpoints::new(model)?;
        let mut found = Vec::<(Clock, [BTreeMap<Name, Int>; 2])>::new();
        // Accounts for the most choices at one time.
        let (mut space, mut most) = (Workspace::new()?, 0);
        problem.shared_clocks(family, |clock, times| {
            check_lifetimes(times, &lifetimes)?;
            let map = times.map(problem.domain())?;
            let gaps = TickGaps::new(&map, context)?;
            let mut penalties = BTreeMap::new();
            for goal in &goals {
                penalties.insert(goal.rule.name(), gaps.worst(goal.kind, &goal.rule)?);
            }
            let costs = [events.profile(&map, context, None)?.maxima()?, penalties];
            traverse(found.len())?;
            if !found.iter().any(|(_, old)| dominates(old, &costs)) {
                found.retain(|(_, old)| !dominates(&costs, old));
                if found.len() == most {
                    space.include::<Choice>(1)?;
                    most += 1;
                }
                found.push((clock.clone(), costs));
            }
            Ok(())
        })?;
        if found.is_empty() {
            return Err(Error::Exhausted);
        }
        let choices = found.into_iter().map(|(clock, [peaks, penalties])| {
            Ok(Choice { schedule: problem.check_clock(clock)?, peaks, penalties })
        });
        Ok(Self {
            choices: choices.collect::<Result<_>>()?,
            limits: model.pools.iter().map(|pool| (pool.name, pool.capacity)).collect(),
            preferences: goals
                .iter()
                .map(|goal| (goal.rule.name(), (goal.priority, goal.weight)))
                .collect(),
        })
    }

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
        let key = |choice: &Choice| {
            let (mut excess, mut peaks) = (Int::ZERO, Int::ZERO);
            for (name, peak) in &choice.peaks {
                if let Some(limit) = self.limits[name] {
                    excess += (peak - Int::from(limit)).max(Int::ZERO);
                }
                peaks += peak * prices.get(name).copied().unwrap_or(1);
            }
            let mut goals = BTreeMap::<u32, Int>::new();
            for (name, penalty) in &choice.penalties {
                let (priority, weight) = self.preferences[name];
                *goals.entry(priority).or_default() += penalty * weight;
            }
            (excess, goals, peaks)
        };
        let keys = self.choices.iter().map(|choice| (key(choice), choice));
        let best = keys.min_by(|(a, _), (b, _)| a.cmp(b));
        let ((excess, ..), choice) = best.expect("a frontier has a choice");
        Ok((choice, excess))
    }
}

/// Both sides measure the same pools and rules.
fn dominates(left: &[BTreeMap<Name, Int>; 2], right: &[BTreeMap<Name, Int>; 2]) -> bool {
    left.iter().zip(right).all(|(a, b)| a.values().zip(b.values()).all(|(a, b)| a <= b))
}
