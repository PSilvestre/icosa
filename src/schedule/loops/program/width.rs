//! The parameters for which a scan in 64 bits cannot overflow.
use super::{Indices, LoopIndex, LoopNode, LoopRange};
use crate::algebra::{Condition, Floor};
use crate::{Affine, Int, Test};
use num_integer::Integer;
use num_traits::Signed;
use std::collections::BTreeMap;

/// The bound `slope * n + offset` of a magnitude, where every parameter lies in `-n..=n`.
#[derive(Clone, Default)]
struct Magnitude {
    slope: Int,
    offset: Int,
}

impl Magnitude {
    fn constant(offset: Int) -> Self {
        Self { slope: Int::ZERO, offset }
    }

    /// A bound of both.
    fn join(self, other: Self) -> Self {
        Self { slope: self.slope.max(other.slope), offset: self.offset.max(other.offset) }
    }
}

/// The greatest `n` that satisfies every bound so far, and a bound of each index.
struct Proof {
    limit: Int,
    indices: BTreeMap<LoopIndex, Magnitude>,
}

impl Proof {
    /// Lower the limit until `size` fits in `i64`. `None` if no limit does that.
    fn fit(&mut self, size: &Magnitude) -> Option<()> {
        let room = Int::from(i64::MAX) - &size.offset;
        if room.is_negative() {
            return None;
        }
        if size.slope.is_positive() {
            let limit = room.div_floor(&size.slope);
            if limit < self.limit {
                self.limit = limit;
            }
        }
        Some(())
    }

    /// The sum of the magnitudes of the terms. It bounds every product and every partial sum in
    /// any order.
    fn form(&mut self, form: &Affine) -> Option<Magnitude> {
        let mut size = Magnitude::constant(form.intercept().abs());
        for (x, c) in LoopIndex::terms(form) {
            let scale = c.abs();
            self.fit(&Magnitude::constant(scale.clone()))?;
            if let LoopIndex::Parameter(_) = x {
                size.slope += scale;
            } else {
                let index = self.indices.get(&x)?;
                size.slope += &index.slope * &scale;
                size.offset += &index.offset * &scale;
            }
        }
        self.fit(&size)?;
        Some(size)
    }

    /// A positive divisor cannot increase the magnitude of an integer.
    fn floor(&mut self, floor: &Floor) -> Option<Magnitude> {
        self.fit(&Magnitude::constant(floor.divisor.clone()))?;
        self.form(&floor.numerator)
    }

    fn conditions(&mut self, all: &[Condition]) -> Option<()> {
        for Condition { form, test } in all {
            self.form(form)?;
            if let Test::Divisible(d, _) = test {
                self.fit(&Magnitude::constant(d.clone()))?;
            }
        }
        Some(())
    }

    fn values(&mut self, indices: &[Indices]) -> Option<()> {
        for (tests, values) in indices.iter().flat_map(|i| &i.cases) {
            self.conditions(tests)?;
            for value in values {
                self.form(value)?;
            }
        }
        Some(())
    }

    /// The bounds of a range limit each index inside it. A loop also computes the value that is
    /// one step past them, and a parallel loop the distance between them.
    fn range(&mut self, range: &LoopRange, parallel: bool) -> Option<Magnitude> {
        self.conditions(&range.guard)?;
        self.form(&range.phase)?;
        let mut index = Magnitude::default();
        for bound in range.lower.iter().chain(&range.upper) {
            index = index.join(self.floor(bound)?);
        }
        let ends = Int::from(if parallel { 2 } else { 1 });
        let offset = &index.offset * &ends + &range.step;
        self.fit(&Magnitude { slope: &index.slope * &ends, offset })?;
        Some(index)
    }

    fn nodes(&mut self, nodes: &[LoopNode]) -> Option<()> {
        for node in nodes {
            match node {
                LoopNode::Let { index, value, body } => {
                    let size = self.floor(value)?;
                    self.indices.insert(*index, size);
                    self.nodes(body)?;
                }
                LoopNode::If { any, body } | LoopNode::Assume { any, body } => {
                    any.iter().try_for_each(|all| self.conditions(all))?;
                    self.nodes(body)?;
                }
                LoopNode::Scan { index, ranges, body, parallel, .. } => {
                    let mut size = Magnitude::default();
                    for range in ranges {
                        size = size.join(self.range(range, *parallel)?);
                    }
                    self.indices.insert(*index, size);
                    self.nodes(body)?;
                }
                LoopNode::Mark { indices, body, .. } => {
                    self.values(indices)?;
                    self.nodes(body)?;
                }
                LoopNode::Call { indices, .. } | LoopNode::Launch { indices, .. } => {
                    self.values(indices)?;
                }
            }
        }
        Some(())
    }
}

impl LoopNode {
    /// An `n` such that a run of `nodes` in `i64` cannot overflow if every parameter lies in
    /// `-n..=n`. This covers each product, each sum of terms in any order and each index one
    /// step past its range. `None` if there is no proof for any `n`,
    /// or if `nodes` read the index of a loop around them.
    pub fn parameter_limit(nodes: &[Self]) -> Option<i64> {
        let mut proof = Proof { limit: i64::MAX.into(), indices: BTreeMap::new() };
        proof.nodes(nodes)?;
        i64::try_from(&proof.limit).ok()
    }
}
