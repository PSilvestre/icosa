//! Where a scan is cut.
use super::generate::Loop;
use super::{LoopRange, atom, condition, whole};
use crate::algebra::{Condition, Floor};
use crate::name::Var;
use crate::solver::Formula;
use crate::{Affine, Int, Result};
use num_integer::Integer;
use num_traits::One;
use std::collections::BTreeSet;

/// The ranges of a scan between two cuts. The number in front of a range names its part.
pub(super) type Cell = Vec<(usize, LoopRange)>;

/// The first value of a range and the first one after it, where constants give them.
type Ends = (Option<Int>, Option<Int>);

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

    /// The values of this range from `start` up to `end`, which is excluded. An absent limit is
    /// open.
    fn clip(&self, start: Option<&Int>, end: Option<&Int>) -> Self {
        let side = |bounds: &[Floor], limit: Option<Int>| {
            let limit = limit.map(|x| whole(Affine::constant(x)));
            symbolic(bounds).cloned().chain(limit).collect()
        };
        let start = self.start().max(start.cloned());
        let end = self.end().into_iter().chain(end.cloned()).min();
        Self {
            lower: side(&self.lower, start),
            upper: side(&self.upper, end.map(|x| x - 1)),
            ..self.clone()
        }
    }
}

/// The values from the greatest lower to the least upper bound, if `guard` holds. A side without a
/// bound is open.
#[derive(Clone, Debug, Default, PartialEq)]
pub(super) struct Cut {
    pub(super) lower: Vec<Floor>,
    pub(super) upper: Vec<Floor>,
    pub(super) guard: Vec<Condition>,
}

impl From<&LoopRange> for Cut {
    fn from(range: &LoopRange) -> Self {
        let LoopRange { guard, lower, upper, .. } = range.clone();
        Self { lower, upper, guard }
    }
}

impl Cut {
    /// Intervals that cover the values of `x` in each clause of `points`, for all values of
    /// `inner`.
    pub(super) fn covers(points: &Formula, x: Var, inner: &[Var]) -> Result<Vec<Self>> {
        let floors = |bounds: Vec<(Affine, Int)>| {
            bounds.into_iter().map(|(numerator, divisor)| Floor { numerator, divisor }).collect()
        };
        let spans = points.spans(x, inner)?.into_iter().map(|span| Self {
            lower: floors(span.lower),
            upper: floors(span.upper),
            guard: span.rest.into_iter().map(condition).collect(),
        });
        Ok(spans.collect())
    }
}

/// The value of a bound without variables.
fn fixed(bound: &Floor, lower: bool) -> Option<Int> {
    let n = bound.numerator.value()?;
    Some(if lower { n.div_ceil(&bound.divisor) } else { n.div_floor(&bound.divisor) })
}

/// Add `bound` to the bounds of one side, which keeps at most one constant.
fn add(bounds: &mut Vec<Floor>, bound: &Floor, lower: bool) {
    let Some(value) = fixed(bound, lower) else {
        if !bounds.contains(bound) {
            bounds.push(bound.clone());
        }
        return;
    };
    let old = bounds.iter().filter_map(|b| fixed(b, lower));
    let best = old.chain([value]).reduce(|a, b| if lower { a.max(b) } else { a.min(b) });
    bounds.retain(|b| b.numerator.value().is_none());
    bounds.extend(best.map(|value| whole(Affine::constant(value))));
}

impl LoopRange {
    /// The values before `cut`, in it and after it. Each side is a union.
    pub(super) fn apart(&self, cut: &Cut) -> [Vec<Self>; 3] {
        let before = cut.lower.iter().map(|b| {
            let mut range = self.clone();
            let last = Floor { numerator: b.numerator.clone() - Affine::constant(1), ..b.clone() };
            add(&mut range.upper, &last, false);
            range
        });
        let mut rest = self.clone();
        cut.lower.iter().for_each(|b| add(&mut rest.lower, b, true));
        let mut during = rest.clone();
        cut.upper.iter().for_each(|b| add(&mut during.upper, b, false));
        during.guard.extend(cut.guard.iter().cloned());
        let past = cut.upper.iter().map(|b| {
            let mut range = rest.clone();
            let next = Floor { numerator: b.numerator.clone() + Affine::constant(1), ..b.clone() };
            add(&mut range.lower, &next, true);
            range
        });
        let failed = cut.guard.iter().map(|test| {
            let mut range = rest.clone();
            range.guard.push(condition(atom(test).negate()));
            range
        });
        [before.collect(), vec![during], past.chain(failed).collect()]
    }
}

/// The cells between `cuts`, in increasing order and without those that no range meets.
fn cells(ranges: &[(usize, LoopRange)], ends: &[Ends], cuts: &BTreeSet<&Int>) -> Vec<Cell> {
    let cuts = [None].into_iter().chain(cuts.iter().copied().map(Some)).chain([None]);
    let cuts: Vec<Option<&Int>> = cuts.collect();
    let mut cells = Vec::with_capacity(cuts.len());
    for limits in cuts.windows(2) {
        let (start, end) = (limits[0], limits[1]);
        let before = |a: Option<&Int>, b: Option<&Int>| a.zip(b).is_none_or(|(a, b)| a < b);
        let own = ranges.iter().zip(ends).filter(|(_, (first, last))| {
            before(first.as_ref(), end) && before(start, last.as_ref())
        });
        let cell: Cell = own.map(|((i, range), _)| (*i, range.clip(start, end))).collect();
        if !cell.is_empty() {
            cells.push(cell);
        }
    }
    cells
}

/// Cut a scan at every constant end of a range, so that the set of active parts is the same in a
/// whole cell. If the cells repeat the parts too often, cut only around the values that lie in
/// every range. Without such values the scan stays whole.
pub(super) fn constant(ranges: Cell, parts: usize) -> Vec<Cell> {
    let ends: Vec<Ends> = ranges.iter().map(|(_, range)| (range.start(), range.end())).collect();
    let every = cells(&ranges, &ends, &ends.iter().flat_map(|(a, b)| [a, b]).flatten().collect());
    let size: usize = every.iter().map(|cell| cell.chunk_by(|a, b| a.0 == b.0).count()).sum();
    // Allow one extra body per varying range. A single tick cannot cross a cut.
    let varying = ranges.iter().filter(|(_, r)| super::point(std::iter::once(r)).is_none()).count();
    if size <= parts + varying {
        return every;
    }
    let first = ends.iter().filter_map(|(start, _)| start.as_ref()).max();
    let last = ends.iter().filter_map(|(_, end)| end.as_ref()).min();
    if first.zip(last).is_some_and(|(first, last)| first >= last) {
        return vec![ranges];
    }
    cells(&ranges, &ends, &first.into_iter().chain(last).collect())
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
