//! Fixed fibers with a small cross section. Each assignment of the short
//! coordinates leaves an interval on the remaining axis. Merge intervals by
//! visible coordinates so overlapping clauses and witnesses count once.
use super::{Clause, Error, Formula, Int, MAX_SCAN, Result, Test, holes, region};
use crate::matrix::dot;
use crate::name::Var;
use crate::polyhedron::{Interval, Polyhedron, range};
use crate::solver::{
    envelope::{interval, progression},
    linear::{column_bounds, lift},
    locals,
};
use num_integer::Integer;
use num_traits::{One, ToPrimitive, Zero};

struct Piece {
    poly: Polyhedron,
    exclusions: Vec<Vec<Int>>,
    ranges: Vec<Interval>,
}

// The rational relaxation need only enclose the integer points.
fn plan(f: &Formula, axes: &[Var]) -> Result<Option<Vec<Piece>>> {
    // Bound the optional dense relaxation before allocating its rows.
    let mut cells = crate::solver::MAX_PIECES;
    let mut visits = crate::runtime::Traversal::default();
    let mut pieces = Vec::new();
    'piece: for row in &f.0 {
        if row.iter().any(|a| matches!(a.1, Test::Divisible(..))) {
            return Ok(None);
        }
        let mut vars = axes.to_vec();
        vars.extend(locals(row));
        let rows = row.len() + row.iter().filter(|a| a.1 == Test::Equal).count();
        let size = (2 * vars.len() + 1).saturating_mul(rows + 1);
        let Some(left) = cells.checked_sub(size) else { return Ok(None) };
        cells = left;
        visits.add(size)?;
        // On a line each disequality removes at most one point or the whole line.
        let (poly, mut exclusions) = lift(row, &vars)?;
        let mut lp = poly.relaxation()?;
        let mut ranges = vec![];
        for i in 0..vars.len() {
            crate::runtime::charge(crate::Work::Distance, 1)?;
            let Some(bounds) = column_bounds(&mut lp, vars.len(), i)? else { continue 'piece };
            let Some(range) = bounds.min.zip(bounds.max) else { return Ok(None) };
            ranges.push(range);
        }
        exclusions.retain(|row| may_vanish(row, &ranges));
        pieces.push(Piece { poly, exclusions, ranges });
    }
    Ok(Some(pieces))
}

// A disequality can remove a point only if its affine form can reach
// zero inside the enclosing box, including either endpoint.
fn may_vanish(row: &[Int], ranges: &[Interval]) -> bool {
    let (lo, hi) = range(row, ranges);
    let root = -&row[ranges.len()];
    lo <= root && root <= hi
}

impl Piece {
    fn segments(&self, axis: usize, point: &[Int], mut emit: impl FnMut(Int, Int)) {
        let Some((mut lo, hi)) = self.poly.integer_interval(axis, point, self.ranges[axis].clone())
        else {
            return;
        };
        let mut holes = Vec::new();
        for row in &self.exclusions {
            let c = &row[axis];
            let rest = dot(row, point) + &row[point.len()];
            if c.is_zero() {
                if rest.is_zero() {
                    return;
                }
                continue;
            }
            let (root, rem) = (-rest).div_rem(c);
            if rem.is_zero() && lo <= root && root <= hi {
                holes.push(root);
            }
        }
        holes.sort_unstable();
        holes.dedup();
        for hole in holes {
            if lo < hole {
                emit(lo, &hole - 1);
            }
            lo = hole + 1;
        }
        if lo <= hi {
            emit(lo, hi);
        }
    }

    // With no holes or coupled constraints, every integer between the
    // rounded column bounds can be combined with every other coordinate.
    fn independent_interval(&self, axis: usize) -> bool {
        self.exclusions.iter().all(|row| row[axis].is_zero())
            && self.poly.rows().iter().all(|row| {
                row[axis].is_zero()
                    || row[..self.ranges.len()].iter().filter(|x| !x.is_zero()).count() == 1
            })
    }

    fn size(&self, axis: usize) -> Option<usize> {
        self.ranges
            .iter()
            .enumerate()
            .filter(|(i, _)| *i != axis)
            .try_fold(1usize, |n, (_, (lo, hi))| n.checked_mul((hi - lo + Int::one()).to_usize()?))
    }
}

// The tests on `x` when every clause has the same ones and they use no other variable.
fn independent(f: &Formula, x: Var) -> Option<Clause> {
    let on = |row: &Clause| row.iter().filter(|a| a.0.contains(x)).cloned().collect::<Clause>();
    let tests = on(f.0.first()?);
    (tests.iter().all(|a| a.0.terms().len() == 1) && f.0.iter().all(|row| on(row) == tests))
        .then_some(tests)
}

// An independent axis multiplies the count. The scan covers the other axes only.
pub(super) fn count(f: &Formula, axes: &[Var]) -> Result<Option<Int>> {
    let mut rest = f.clone().canonical();
    let (mut factors, mut coupled) = (Vec::new(), Vec::new());
    for &x in axes {
        match independent(&rest, x) {
            Some(tests) => factors.push((x, tests)),
            None => coupled.push(x),
        }
    }
    for row in &mut rest.0 {
        row.retain(|a| !factors.iter().any(|(x, _)| a.0.contains(*x)));
    }
    let Some(lines) = scan(&rest, &coupled)? else { return Ok(None) };
    let count = factors.iter().try_fold(lines, |n, (x, tests)| -> Result<Int> {
        if n.is_zero() { Ok(n) } else { Ok(n * Formula::univariate(tests, *x)?.0) }
    });
    match count {
        // One axis can be unbounded and another one empty.
        Err(Error::Unbounded) if !f.feasible()? => Ok(Some(Int::ZERO)),
        count => count.map(Some),
    }
}

// A gap on any visible axis separates unions. Hidden coordinates never
// separate them: distinct witnesses can describe the same visible point.
fn groups(pieces: &mut [Piece], visible: usize) -> Result<Vec<&mut [Piece]>> {
    let mut groups = vec![pieces];
    let mut visits = crate::runtime::Traversal::default();
    for axis in 0..visible {
        let mut next = Vec::new();
        for mut group in groups {
            visits.add(group.len())?;
            group.sort_unstable_by(|a, b| a.ranges[axis].0.cmp(&b.ranges[axis].0));
            while let Some(first) = group.first() {
                let mut end = &first.ranges[axis].1;
                let mut len = 1;
                for piece in &group[1..] {
                    let (lo, hi) = &piece.ranges[axis];
                    if lo > end {
                        break;
                    }
                    end = end.max(hi);
                    len += 1;
                }
                let (band, rest) = group.split_at_mut(len);
                next.push(band);
                group = rest;
            }
        }
        groups = next;
    }
    Ok(groups)
}

// Within one group a common uncoupled interval repeats the same union
// at every coordinate. Scan its first line and scale the result once.
fn factor(pieces: &mut [Piece], visible: usize) -> Int {
    let mut scale = Int::one();
    for axis in 0..visible {
        let range = &pieces[0].ranges[axis];
        if range.0 == range.1
            || pieces.iter().any(|p| p.ranges[axis] != *range || !p.independent_interval(axis))
        {
            continue;
        }
        scale *= &range.1 - &range.0 + Int::one();
        for piece in pieces.iter_mut() {
            let (lo, hi) = &mut piece.ranges[axis];
            hi.clone_from(lo);
        }
    }
    scale
}

fn scan(f: &Formula, axes: &[Var]) -> Result<Option<Int>> {
    if axes.is_empty()
        || f.0.len() >= MAX_SCAN
        || f.variables().any(|v| !v.is_local() && !axes.contains(&v))
    {
        return Ok(None);
    }
    let Some(mut pieces) = plan(f, axes)? else { return Ok(None) };
    // Check the combined cost before consuming any of the region allowance.
    let mut remaining = MAX_SCAN - pieces.len();
    let mut scans = Vec::new();
    for group in groups(&mut pieces, axes.len())? {
        let scale = factor(group, axes.len());
        let Some((size, long)) = (0..axes.len())
            .filter_map(|long| {
                let cost = group.iter().try_fold(0usize, |n, p| {
                    n.checked_add(p.size(long)?.checked_mul(1 + p.exclusions.len())?)
                })?;
                Some((cost, long))
            })
            .min()
        else {
            return Ok(None);
        };
        if size >= remaining {
            return Ok(None);
        }
        remaining -= size;
        scans.push((group, long, scale));
    }

    let mut total = Int::ZERO;
    for (group, long, scale) in scans {
        total += scale * scan_lines(group, axes.len(), long)?;
    }
    Ok(Some(total))
}

fn scan_lines(pieces: &[Piece], visible: usize, long: usize) -> Result<Int> {
    let mut segments = vec![];
    for piece in pieces {
        region()?;
        let mut point = vec![Int::ZERO; piece.ranges.len()];
        for mut index in 0..piece.size(long).unwrap() {
            crate::runtime::charge(crate::Work::Region, 1 + piece.exclusions.len())?;
            for (i, (lo, hi)) in piece.ranges.iter().enumerate() {
                if i == long {
                    continue;
                }
                let len = (hi - lo + Int::one()).to_usize().unwrap();
                point[i] = lo + index % len;
                index /= len;
            }
            piece.segments(long, &point, |lo, hi| {
                segments.push((point[..visible].to_vec(), lo, hi));
            });
        }
    }
    Ok(union_length(segments))
}

fn union_length(mut segments: Vec<(Vec<Int>, Int, Int)>) -> Int {
    segments.sort_unstable();
    let mut total = Int::ZERO;
    let mut prev = None;
    for (key, mut lo, hi) in segments {
        if let Some((last, end)) = &prev
            && last == &key
        {
            if &hi <= end {
                continue;
            }
            lo = lo.max(end + 1);
        }
        total += &hi - lo + 1;
        prev = Some((key, hi));
    }
    total
}

impl Formula {
    /// The count and the sum of `x` in a clause on `x` alone.
    pub(super) fn univariate(row: &Clause, x: Var) -> Result<(Int, Int)> {
        region()?;
        if let Some((mut rest, holes)) = holes(row, x) {
            let mut total = Self::univariate(&rest, x)?;
            for hole in holes {
                rest.push(hole);
                let (count, sum) = Self::univariate(&rest, x)?;
                rest.pop();
                total.0 -= count;
                total.1 -= sum;
            }
            return Ok(total);
        }
        let Some((_, step, bounds)) = interval(row, x) else { return Ok((Int::ZERO, Int::ZERO)) };
        let (Some(first), Some(last)) = (bounds.min, bounds.max) else {
            return Err(Error::Unbounded);
        };
        let count = (&last - &first) / step + Int::one();
        let sum = (&first + &last) * &count / 2;
        Ok((count, sum))
    }

    pub(crate) fn stride(&self, x: Var) -> Int {
        if let [row] = self.0.as_slice()
            && let Some((start, step)) = progression(row, x)
        {
            // A local may change the residue. All differences are still
            // multiples of the gcd of its coefficients and the period.
            return start.iter().fold(step, |d, (_, a)| d.gcd(a));
        }
        Int::one()
    }
}
