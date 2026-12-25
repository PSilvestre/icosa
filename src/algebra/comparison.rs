//! Cache necessary conditions for inclusion without changing the exact proof.
use super::{Key, Side, Space, Union};
use crate::runtime::{self, Traversal};
use crate::{Affine, Int, Result};

/// An owned set or relation prepared for repeated semantic comparisons.
/// The preparation budget covers only the optional range analysis. Use a
/// [`crate::Request`] to bound the complete comparison, including exact proofs.
#[derive(Clone, Debug)]
pub struct PreparedComparison<T> {
    value: T,
    ranges: Option<Vec<Range>>,
}

impl<T> AsRef<T> for PreparedComparison<T> {
    fn as_ref(&self) -> &T {
        &self.value
    }
}

// Each inhabited space contributes one interval over all parameter values.
// The last coordinate of a pair follows the input and then output axes.
// A scalar space contributes zero exactly when it is inhabited. Each end
// is the value of an integer point, which `Formula::image_bounds` must
// guarantee. Equal objects then have equal ranges however they are written.
#[derive(Clone, Debug, Eq, PartialEq)]
struct Range {
    key: (Space, Option<Space>),
    min: Option<Int>,
    max: Option<Int>,
}

impl Range {
    fn covers(&self, other: &Self) -> bool {
        // Missing lower and upper endpoints mean -infinity and +infinity.
        self.min <= other.min
            && self.max.as_ref().is_none_or(|hi| other.max.as_ref().is_some_and(|x| x <= hi))
    }
}

impl<K: Key> Union<K> {
    /// Spend up to `budget` work units preparing repeated equality and subset tests.
    /// If preparation runs out of work, comparisons still use the original object.
    pub fn prepare_comparison(self, budget: usize) -> Result<PreparedComparison<Self>> {
        let ranges = if budget == 0 {
            None
        } else {
            crate::solver::optional_proof(runtime::with_budget(budget, || self.ranges()))?
        };
        Ok(PreparedComparison { value: self, ranges })
    }

    fn ranges(&self) -> Result<Vec<Range>> {
        let last = |space: &Space, side: Side| space.arity().checked_sub(1).map(|i| side.var(i));
        let mut ranges = Vec::new();
        for (key, formula) in &self.0 {
            let (input, output) = key.sides();
            let axis =
                output.and_then(|s| last(s, Side::Output)).or_else(|| last(input, Side::Input));
            let expr = axis.map_or_else(Affine::default, Affine::variable);
            if let Some(bounds) = formula.image_bounds(&expr)? {
                ranges.push(Range {
                    key: (input.clone(), output.cloned()),
                    min: bounds.min,
                    max: bounds.max,
                });
            }
        }
        Ok(ranges)
    }
}

impl<K: Key> PreparedComparison<Union<K>> {
    /// True exactly when the two objects contain the same points or pairs.
    pub fn is_equal(&self, other: &Self) -> Result<bool> {
        if let (Some(left), Some(right)) = (&self.ranges, &other.ranges) {
            if left.len() != right.len() {
                return Ok(false);
            }
            let mut visits = Traversal::default();
            for (a, b) in left.iter().zip(right) {
                visits.step()?;
                if a != b {
                    return Ok(false);
                }
            }
        }
        self.value.is_equal(&other.value)
    }

    /// True exactly when every point or pair of this object belongs to `other`.
    pub fn is_subset(&self, other: &Self) -> Result<bool> {
        if let (Some(left), Some(right)) = (&self.ranges, &other.ranges) {
            if left.len() > right.len() {
                return Ok(false);
            }
            let mut visits = Traversal::default();
            for a in left {
                visits.step()?;
                let Ok(i) = right.binary_search_by(|b| b.key.cmp(&a.key)) else {
                    return Ok(false);
                };
                if !right[i].covers(a) {
                    return Ok(false);
                }
            }
        }
        self.value.is_subset(&other.value)
    }
}
