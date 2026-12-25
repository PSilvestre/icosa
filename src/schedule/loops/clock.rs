//! One affine tick for every statement, and its levels.
use super::{Level, Times};
use crate::algebra::Side;
use crate::schedule::Problem;
use crate::{Affine, Int, Name, Result};

/// A shared dot product, with one offset per statement. Entries in `order`
/// break ties, followed by lexicographic order within a statement.
/// Missing coefficients and coordinates contribute zero.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Clock {
    pub coefficients: Vec<i64>,
    pub order: Vec<(Name, i64)>,
}

/// The sum of the first `dimensions` coordinates of `side`, weighted by `coefficients`.
pub(in crate::schedule) fn dot(coefficients: &[i64], side: Side, dimensions: usize) -> Affine {
    let terms = coefficients.iter().take(dimensions).enumerate();
    Affine::from_coefficients(Int::ZERO, terms.map(|(i, &a)| (side.var(i), Int::from(a))))
}

impl Clock {
    /// The tick of every instance. The rank and the coordinates break ties.
    pub(in crate::schedule) fn times(&self, problem: &Problem, ranks: &[usize]) -> Result<Times> {
        Times::whole(problem.domain(), |i, space| {
            let rank = ranks[i];
            let offset = Affine::constant(self.order[rank].1);
            let tick = dot(&self.coefficients, Side::Input, space.arity()) + offset;
            let ties = (0..space.arity()).map(Level::coordinate);
            let levels = [Level::new(tick), Level::constant(rank)].into_iter().chain(ties);
            (levels.collect(), 1)
        })
    }
}
