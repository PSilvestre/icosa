//! One affine tick for every statement, and its levels.
use super::{Level, Times};
use crate::algebra::Side;
use crate::schedule::Problem;
use crate::{Affine, Int, Name, Point, Result};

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
    /// Points are in tuple order, so look up the offset and tie rank once per statement.
    pub(in crate::schedule) fn timestamps(
        &self,
        points: &[Point],
        rank_of: impl Fn(Name) -> usize,
        order: &mut Vec<(Int, usize, usize)>,
    ) {
        order.clear();
        for group in points.chunk_by(|a, b| a.space == b.space) {
            let rank = rank_of(group[0].space.name());
            for point in group {
                let steps = point.coordinates.iter().zip(&self.coefficients);
                let tick = steps.fold(Int::from(self.order[rank].1), |t, (x, &a)| t + x * a);
                order.push((tick, rank, order.len()));
            }
        }
    }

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
