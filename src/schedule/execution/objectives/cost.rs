//! Inspectable objective syntax. Leaves name observations, never a solver variable.
use crate::{Error, Int, Result, invalid};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

/// Gap and Miss use the first timestamp coordinate. Wait uses elapsed ticks.
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Metric {
    Makespan,
    Idle(String),
    MemoryTime,
    Peak(String),
    Wait(String),
    Gap(String),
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
        crate::runtime::charge(crate::Work::Region)?;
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
    pub(super) fn cost(&self) -> &Cost {
        match self {
            Self::Worst(x) | Self::Independent(x) => x,
        }
    }
    pub(super) fn prepare(&self, leaves: &mut BTreeSet<Metric>, timed: bool) -> Result<()> {
        self.cost().collect(leaves)?;
        if !timed
            && matches!(self, Self::Worst(x) if !matches!(x, Cost::Constant(_) | Cost::Metric(_)))
        {
            return Err(Error::Unsupported(
                "symbolic combined worst cost requires a joint maximum",
            ));
        }
        Ok(())
    }
}
