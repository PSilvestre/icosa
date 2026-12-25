//! Where a scan is cut.
use super::{Loop, LoopRange, whole};
use crate::algebra::Floor;
use crate::{Affine, Int};
use num_integer::Integer;
use num_traits::One;
use std::collections::BTreeSet;

/// The bounds that read a variable.
fn symbolic(bounds: &[Floor]) -> impl Iterator<Item = &Floor> {
    bounds.iter().filter(|b| b.numerator.value().is_none())
}

impl LoopRange {
    /// The greatest constant lower bound.
    fn start(&self) -> Option<Int> {
        self.lower.iter().filter_map(|b| Some(b.numerator.value()?.div_ceil(&b.divisor))).max()
    }

    /// The first value after the least constant upper bound.
    fn end(&self) -> Option<Int> {
        let last = |b: &Floor| Some(b.numerator.value()?.div_floor(&b.divisor));
        self.upper.iter().filter_map(last).min().map(|last| last + 1)
    }

    /// The values from `start` up to `end`, which is excluded. The range has no constant bound on
    /// an open side.
    fn clip(&self, start: Option<&Int>, end: Option<&Int>) -> Self {
        let side = |bounds: &[Floor], limit: Option<Int>| {
            let limit = limit.map(|x| whole(Affine::constant(x)));
            symbolic(bounds).cloned().chain(limit).collect()
        };
        Self {
            lower: side(&self.lower, start.cloned()),
            upper: side(&self.upper, end.map(|x| x - 1)),
            ..self.clone()
        }
    }
}

/// Cut a scan at every constant end of a range, so that the set of active parts is the same in a
/// whole cell. The cells are in increasing order and none is without a range. The number in front
/// of a range names its part. The result is one cell if the cells repeat the parts too often.
pub(super) fn cut(ranges: Vec<(usize, LoopRange)>, parts: usize) -> Vec<Vec<(usize, LoopRange)>> {
    let ends: Vec<_> = ranges.iter().map(|(_, range)| (range.start(), range.end())).collect();
    let cuts: BTreeSet<&Int> = ends.iter().flat_map(|(a, b)| [a, b]).flatten().collect();
    let cuts = [None].into_iter().chain(cuts.into_iter().map(Some)).chain([None]);
    let cuts: Vec<Option<&Int>> = cuts.collect();
    let mut cells = Vec::new();
    for ends_of_cell in cuts.windows(2) {
        let (start, end) = (ends_of_cell[0], ends_of_cell[1]);
        // An absent start is before every number, and an absent end is after every number.
        let active = |(first, last): &(Option<Int>, Option<Int>)| {
            first.as_ref() <= start
                && last.as_ref().is_none_or(|last| end.is_some_and(|end| end <= last))
        };
        let own = ranges.iter().zip(&ends).filter(|&(_, ends)| active(ends));
        let cell: Vec<_> = own.map(|((i, range), _)| (*i, range.clip(start, end))).collect();
        if !cell.is_empty() {
            cells.push(cell);
        }
    }
    let size: usize = cells.iter().map(|cell| cell.chunk_by(|a, b| a.0 == b.0).count()).sum();
    // Allow one extra body per varying range. A single tick cannot cross a cut.
    let varying = ranges.iter().filter(|(_, r)| super::point(std::iter::once(r)).is_none()).count();
    // When every part has one range with constant outer bounds, a cut
    // can separate endpoints but cannot simplify a union within a part.
    let simple = ranges.len() == parts && ends.iter().all(|(a, b)| a.is_some() && b.is_some());
    let extra = if simple { varying.min(cells.len().saturating_sub(1)) } else { varying };
    if size > parts + extra { vec![ranges] } else { cells }
}

impl Loop {
    /// Extend a dense range over `next` if both run the same nodes and `next` starts at its end.
    pub(super) fn join(&mut self, next: &Self) -> bool {
        let ([a], [b]) = (self.ranges.as_mut_slice(), next.ranges.as_slice()) else { return false };
        let joins = a.step.is_one()
            && b.step.is_one()
            && a.guard == b.guard
            && a.end().is_some()
            && a.end() == b.start()
            && symbolic(&a.lower).eq(symbolic(&b.lower))
            && symbolic(&a.upper).eq(symbolic(&b.upper))
            && self.body == next.body;
        if joins {
            a.upper.clone_from(&b.upper);
        }
        joins
    }
}
