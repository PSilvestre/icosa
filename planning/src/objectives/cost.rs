//! Inspectable objective syntax. Leaves name observations, never a solver variable.
use crate::invalid;
use icosa::runtime::charge;
use icosa::{
    Error, Int, Problem, Result,
    runtime::Work,
    schedule::{Kind, SharedOptions},
};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

/// Gap and Miss use the first timestamp coordinate. Wait uses elapsed ticks.
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Metric {
    Makespan,
    Idle(String),
    MemoryTime,
    /// Physical bytes of one pool.
    Peak(String),
    /// Live bytes of the outputs in slots.
    SlotPeak,
    /// Capacity of all slots, including idle ones.
    SlotReserved,
    Wait(String),
    Gap(String),
    /// Serial work strictly between the endpoints of a rule.
    Work(String),
    Miss(String),
    /// Maximum absolute difference in launch positions, including tied starts.
    Distance(String),
}

/// Pure integer expression. A product by a constant gives a weighted term.
/// Coefficients and unit conversions are explicit. No callbacks or rounding.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Cost {
    Constant(i64),
    Sum(Vec<Self>),
    Product(Vec<Self>),
    Maximum(Vec<Self>),
    Positive(Box<Self>),
    #[serde(untagged)]
    Metric(Metric),
}

/// A maximum of a combined cost can differ from combining separate maxima.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Tier {
    Worst(Cost),
    Independent(Cost),
}

pub(super) type Readings = BTreeMap<Metric, Int>;

impl Cost {
    /// Add every metric that this expression reads.
    pub(super) fn collect(&self, leaves: &mut BTreeSet<Metric>) -> Result<()> {
        match self {
            Self::Constant(_) => (),
            Self::Metric(m) => {
                leaves.insert(m.clone());
            }
            Self::Positive(x) => x.collect(leaves)?,
            Self::Sum(xs) | Self::Product(xs) | Self::Maximum(xs) => {
                if xs.is_empty() {
                    return Err(invalid("empty cost expression"));
                }
                for x in xs {
                    x.collect(leaves)?;
                }
            }
        }
        Ok(())
    }

    /// Evaluate with exact integers. Missing observations are never zero-filled.
    pub fn evaluate(&self, values: &BTreeMap<Metric, Int>) -> Result<Int> {
        charge(Work::Region, 1)?;
        let reduce = |xs: &[Self], op: fn(Int, Int) -> Int| {
            let (first, rest) = xs.split_first().ok_or_else(|| invalid("empty cost expression"))?;
            rest.iter().try_fold(first.evaluate(values)?, |a, x| Ok(op(a, x.evaluate(values)?)))
        };
        match self {
            Self::Constant(n) => Ok(Int::from(*n)),
            Self::Metric(m) => {
                values.get(m).cloned().ok_or_else(|| invalid(format!("missing metric {m:?}")))
            }
            Self::Positive(x) => Ok(x.evaluate(values)?.max(Int::ZERO)),
            Self::Sum(xs) => reduce(xs, |a, b| a + b),
            Self::Product(xs) => reduce(xs, |a, b| a * b),
            Self::Maximum(xs) => reduce(xs, Int::max),
        }
    }
}

impl Tier {
    /// The goals of a family, one tier for each priority. An alignment costs its miss, and any
    /// other goal costs `distance` of its rule, for example [`Metric::Gap`] or [`Metric::Work`].
    ///
    /// The tiers can name goals of `family` that are not rules of the problem. Rank them with
    /// that family among the candidates.
    pub fn goals(
        problem: &Problem,
        family: &SharedOptions,
        distance: fn(String) -> Metric,
    ) -> Result<Vec<Self>> {
        let mut tiers = BTreeMap::<u32, Vec<Cost>>::new();
        for goal in problem.soft_goals(family)? {
            let metric: fn(String) -> Metric =
                if goal.kind == Kind::Align { Metric::Miss } else { distance };
            let cost = Cost::Metric(metric(goal.rule.name().to_string()));
            let weight = Cost::Constant(i64::from(goal.weight));
            tiers.entry(goal.priority).or_default().push(Cost::Product(vec![weight, cost]));
        }
        Ok(tiers.into_values().map(|goals| Self::Independent(Cost::Sum(goals))).collect())
    }

    pub(super) fn cost(&self) -> &Cost {
        match self {
            Self::Worst(x) | Self::Independent(x) => x,
        }
    }
    pub(super) fn prepare(&self, leaves: &mut BTreeSet<Metric>, finite: bool) -> Result<()> {
        self.cost().collect(leaves)?;
        if !finite
            && matches!(self, Self::Worst(x) if !matches!(x, Cost::Constant(_) | Cost::Metric(_)))
        {
            return Err(Error::Unsupported(
                "symbolic combined worst cost requires a joint maximum",
            ));
        }
        Ok(())
    }
}
