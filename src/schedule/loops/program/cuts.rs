//! Where a scan is cut, and the cells between the cuts.
use super::context::Context;
use super::parts::Part;
use super::{LoopRange, atom, condition};
use crate::algebra::{Condition, Floor};
use crate::name::Var;
use crate::solver::{Clause, Formula};
use crate::{Affine, Cap, Error, Int, Result};
use num_integer::Integer;
use std::borrow::Cow;
use std::collections::BTreeSet;

/// The ranges of a scan between two cuts. The number in front of a range names its part.
pub(super) type Cell = Vec<(usize, LoopRange)>;

/// The first value of a range and the first one after it, where constants give them.
type Ends = (Option<Int>, Option<Int>);

/// The value of a bound without variables.
fn fixed(bound: &Floor, lower: bool) -> Option<Int> {
    let n = bound.numerator.value()?;
    Some(if lower { n.div_ceil(&bound.divisor) } else { n.div_floor(&bound.divisor) })
}

/// The bounds that read a variable.
fn symbolic(bounds: &[Floor]) -> impl Iterator<Item = &Floor> {
    bounds.iter().filter(|b| b.numerator.value().is_none())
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
    /// The range of every value in this cut.
    pub(super) fn range(self) -> LoopRange {
        let Self { lower, upper, guard } = self;
        LoopRange { guard, lower, upper, phase: Affine::default(), step: Int::from(1) }
    }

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

    /// The values of `range` before this cut, in it and after it. Each side is a union.
    pub(super) fn split(&self, range: &LoopRange) -> [Vec<LoopRange>; 3] {
        let before = self.lower.iter().map(|b| {
            let mut before = range.clone();
            let last = Floor { numerator: b.numerator.clone() - Affine::constant(1), ..b.clone() };
            add(&mut before.upper, last, false);
            before
        });
        let mut rest = range.clone();
        self.lower.iter().for_each(|b| add(&mut rest.lower, b.clone(), true));
        let mut during = rest.clone();
        self.upper.iter().for_each(|b| add(&mut during.upper, b.clone(), false));
        during.guard.extend(self.guard.iter().cloned());
        let past = self.upper.iter().map(|b| {
            let mut past = rest.clone();
            let next = Floor { numerator: b.numerator.clone() + Affine::constant(1), ..b.clone() };
            add(&mut past.lower, next, true);
            past
        });
        let failed = self.guard.iter().map(|test| {
            let mut past = rest.clone();
            past.guard.push(condition(atom(test).negate()));
            past
        });
        [before.collect(), vec![during], past.chain(failed).collect()]
    }
}

/// Add `bound` to the bounds of one side. Of two bounds that differ by a constant, only the
/// tighter one stays.
fn add(bounds: &mut Vec<Floor>, bound: Floor, lower: bool) {
    let bound = fixed(&bound, lower).map_or(bound, |value| Affine::constant(value).into());
    for old in &mut *bounds {
        if old.divisor == bound.divisor && old.numerator.terms() == bound.numerator.terms() {
            let (a, b) = (old.numerator.intercept(), bound.numerator.intercept());
            if if lower { a < b } else { a > b } {
                *old = bound;
            }
            return;
        }
    }
    bounds.push(bound);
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

/// One index and the statements inside it.
pub(super) struct Axis<'a> {
    pub(super) x: Var,
    pub(super) level: usize,
    pub(super) parts: &'a [Part],
    /// Whether the index can have several values.
    pub(super) varies: bool,
}

impl<'a> Axis<'a> {
    /// The segment over the ranges of `cell`, if one of them has a value in `context`.
    pub(super) fn segment(&self, cell: Cell, context: &Context) -> Result<Option<Segment<'a>>> {
        let ranges = context.distinct(self.x, cell.iter().map(|(_, range)| range.clone()))?;
        let ranges = context.connected(self.x, ranges)?;
        let own = cell.chunk_by(|a, b| a.0 == b.0).map(|own| &self.parts[own[0].0]);
        let is_whole = own.clone().count() == self.parts.len();
        let parts = if is_whole { self.parts.into() } else { own.cloned().collect() };
        let &Self { x, level, .. } = self;
        Ok((!ranges.is_empty()).then_some(Segment { x, level, cell, ranges, parts }))
    }

    /// `cells`, where neighbours are one cell if one loop can run both without a new test.
    pub(super) fn joined(&self, cells: Vec<Cell>, context: &Context) -> Result<Vec<Cell>> {
        let mut joined: Vec<Cell> = Vec::with_capacity(cells.len());
        for cell in cells {
            if let Some(last) = joined.last_mut()
                && self.agree(last, &cell, context)?
            {
                let mut both: Cell = last.iter().chain(&cell).cloned().collect();
                both.sort_by_key(|(part, _)| *part);
                let segment = self.segment(both, context)?;
                if let Some(Segment { cell, ranges, .. }) = segment
                    && ranges.len() == 1
                {
                    *last = cell;
                    continue;
                }
            }
            joined.push(cell);
        }
        Ok(joined)
    }

    /// Whether the same statements run in both cells, with the same tests in the body.
    fn agree(&self, a: &Cell, b: &Cell, context: &Context) -> Result<bool> {
        let of = |cell: &Cell, twin: &Part| -> Vec<_> {
            let part = |(i, range): &(usize, LoopRange)| (&self.parts[*i], range.clone());
            cell.iter().map(part).filter(|(part, _)| part.is_twin(twin, self.level + 1)).collect()
        };
        let later = |own: Vec<(&Part, LoopRange)>| {
            let mut later = BTreeSet::new();
            for (part, range) in own {
                later.extend(part.later(&range.tests_of(self.x), context)?);
            }
            let covers = |a: &Clause, b: &Clause| a != b && a.iter().all(|atom| b.contains(atom));
            let all = later.clone();
            later.retain(|row| !all.iter().any(|other| covers(other, row)));
            Ok::<_, Error>(later)
        };
        let twins: Vec<_> = a.iter().chain(b).map(|(i, _)| &self.parts[*i]).collect();
        if twins.iter().any(|twin| of(a, twin).is_empty() || of(b, twin).is_empty()) {
            return Ok(false);
        }
        for twin in twins {
            if later(of(a, twin))? != later(of(b, twin))? {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

/// The values of an index between two cuts and the statements that run there.
pub(super) struct Segment<'a> {
    pub(super) x: Var,
    pub(super) level: usize,
    pub(super) cell: Cell,
    /// The ranges of the cell, each value once if possible.
    pub(super) ranges: Vec<LoopRange>,
    pub(super) parts: Cow<'a, [Part]>,
}

/// The ranges of `cell` before `cut`, in it and after it, without those that hold no value.
pub(super) fn apart(cell: &Cell, cut: &Cut, x: Var, context: &Context) -> Result<[Cell; 3]> {
    let mut sides = [Cell::new(), Cell::new(), Cell::new()];
    for own in cell.chunk_by(|a, b| a.0 == b.0) {
        let mut ranges = [vec![], vec![], vec![]];
        for (_, range) in own {
            for (all, more) in ranges.iter_mut().zip(cut.split(range)) {
                all.extend(more);
            }
        }
        for (side, ranges) in sides.iter_mut().zip(ranges) {
            side.extend(context.distinct(x, ranges)?.into_iter().map(|range| (own[0].0, range)));
        }
    }
    Ok(sides)
}

/// The calls and cells of one program beyond one per statement.
const EXTRA: usize = 16384;

/// The calls and ranges that a program can still have.
pub(super) struct Budget(usize);

impl Budget {
    /// The budget for a program with this number of statements.
    pub(super) fn new(parts: usize) -> Self {
        Self(parts + EXTRA)
    }

    /// Count `more` calls or ranges.
    pub(super) fn spend(&mut self, more: usize) -> Result<()> {
        self.afford(more)?;
        self.0 -= more;
        Ok(())
    }

    /// Check that `more` calls or ranges are within the limit.
    pub(super) fn afford(&self, more: usize) -> Result<()> {
        if more > self.0 {
            return Err(Error::cap(Cap::LoopCopies));
        }
        Ok(())
    }

    /// Cut each cell. A cell stays whole if `cut` holds none or all of its values.
    pub(super) fn refine(
        &mut self,
        cells: Vec<Cell>,
        cut: &Cut,
        x: Var,
        context: &Context,
    ) -> Result<Vec<Cell>> {
        let mut refined = Vec::with_capacity(cells.len());
        for cell in cells {
            let [before, during, after] = apart(&cell, cut, x, context)?;
            if during.is_empty() || before.is_empty() && after.is_empty() {
                refined.push(cell);
                continue;
            }
            let sides = [before, during, after];
            let ranges: usize = sides.iter().map(Vec::len).sum();
            self.spend(ranges.saturating_sub(cell.len()))?;
            refined.extend(sides.into_iter().filter(|side| !side.is_empty()));
        }
        Ok(refined)
    }

    /// Cells where the values of all parts have the same bounds and guard, so that they only differ in
    /// their remainders.
    pub(super) fn even(&mut self, cell: Cell, x: Var, context: &Context) -> Result<Vec<Cell>> {
        let mut ranges = Vec::new();
        for own in cell.chunk_by(|a, b| a.0 == b.0) {
            let own = own.iter().map(|(_, range)| range.clone()).collect();
            ranges.extend(context.connected(x, own)?);
        }
        for range in context.distinct(x, ranges)? {
            let cells = self.refine(vec![cell.clone()], &Cut::from(&range), x, context)?;
            if cells.len() > 1 {
                let mut even = Vec::with_capacity(cells.len());
                for cell in cells {
                    even.extend(self.even(cell, x, context)?);
                }
                return Ok(even);
            }
        }
        Ok(vec![cell])
    }

    /// Cells where each range of `cell` is either everywhere or nowhere.
    pub(super) fn separate(&mut self, cell: Cell, x: Var, context: &Context) -> Result<Vec<Cell>> {
        let mut cuts: Vec<Cut> = Vec::new();
        for (_, range) in &cell {
            let cut = range.into();
            if !cuts.contains(&cut) {
                cuts.push(cut);
            }
        }
        cuts.iter().try_fold(vec![cell], |cells, cut| self.refine(cells, cut, x, context))
    }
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

impl LoopRange {
    /// The greatest constant lower bound.
    fn start(&self) -> Option<Int> {
        self.lower.iter().filter_map(|bound| fixed(bound, true)).max()
    }

    /// The first value after the least constant upper bound.
    fn end(&self) -> Option<Int> {
        self.upper.iter().filter_map(|bound| fixed(bound, false)).min().map(|last| last + 1)
    }

    /// The values of this range from `start` up to `end`, which is excluded. An absent limit is
    /// open.
    fn clip(&self, start: Option<&Int>, end: Option<&Int>) -> Self {
        let side = |bounds: &[Floor], limit: Option<Int>| {
            let limit = limit.map(|x| Affine::constant(x).into());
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
