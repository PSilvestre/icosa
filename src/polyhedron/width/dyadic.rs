//! The occupied dyadic coefficient boxes of a simplicial cone.
use super::super::{Interval, range};
use super::{Int, Matrix, Result, Vector, dot, negate};
use crate::linear::integer::IntegerProgram;
use crate::runtime::region;
use num_integer::Integer;
use num_traits::{One, Signed, Zero};

// Tighten a containing integer box with one inequality. Moving one
// coordinate away from the maximizing corner consumes the available slack.
fn tighten(row: &[Int], bounds: &mut [Interval]) -> bool {
    let slack = range(row, bounds).1 + &row[bounds.len()];
    if slack.is_negative() {
        return false;
    }
    for (a, (lo, hi)) in row.iter().zip(bounds) {
        if a.is_positive() {
            *lo = lo.clone().max(&*hi - &slack / a);
        } else if a.is_negative() {
            *hi = hi.clone().min(&*lo + &slack / -a);
        }
    }
    true
}

// In a simplicial cone w = R θ, the coordinates a = s θ are integral
// on lattice points. The common denominator s divides the lattice index.
struct Chart {
    rays: Matrix,
    coefficients: Matrix,
    scale: Int,
    rows: Vec<Vector>,
}

impl Chart {
    fn new(rays: Matrix) -> Result<Option<Self>> {
        let (n, k) = rays.shape();
        // U R = [H; 0], so a = (s H⁻¹) (U w)[:k]. The other rows of U
        // cut out the linear span of R, also for cones of dimension < n.
        let (mut h, mut u) = rays.hermite()?;
        let mut rows = vec![];
        for _ in k..n {
            h.pop_row();
            let mut eq = u.pop_row().unwrap();
            eq.push(Int::ZERO);
            rows.push(negate(&eq));
            rows.push(eq);
        }
        let Some((inv, scale)) = h.scaled_inverse()? else { return Ok(None) };
        let coefficients = inv.multiply(&u)?;
        let total = (0..n).map(|j| coefficients.rows().map(|row| &row[j]).sum::<Int>());
        rows.push(total.chain([-Int::one()]).collect());
        Ok(Some(Self { rays, coefficients, scale, rows }))
    }

    // The integer points of one cell. `None` when interval arithmetic already
    // shows the cell empty.
    fn cell(&self, bounds: &[Interval]) -> Result<Option<IntegerProgram>> {
        let n = self.rays.shape().0;
        let mut rows = self.rows.clone();
        let mut box_w = Vec::with_capacity(n);
        for row in self.rays.rows() {
            let (lo, hi) = range(row, bounds);
            let lo = lo.div_ceil(&self.scale);
            let hi = hi.div_floor(&self.scale);
            if lo > hi {
                return Ok(None);
            }
            box_w.push((lo, hi));
        }
        for (row, (a, b)) in self.coefficients.rows().zip(bounds) {
            rows.push([row, &[-a]].concat());
            rows.push([negate(row), vec![b.clone()]].concat());
        }
        if !rows.iter().all(|row| tighten(row, &mut box_w)) {
            return Ok(None);
        }
        Ok(Some(IntegerProgram::new(n, rows)?))
    }

    // A unimodular cone has no box besides its apex.
    fn occupied(&self) -> Result<usize> {
        if self.scale.is_one() {
            return Ok(0);
        }
        let mut bounds = vec![(Int::ZERO, &self.scale - 1); self.rays.shape().1];
        self.search(&mut bounds, 0)
    }

    fn search(&self, bounds: &mut [Interval], depth: usize) -> Result<usize> {
        let mut count = 0;
        let mut lo = Int::ZERO;
        while lo < self.scale {
            region()?;
            record!(|s| s.prefixes += 1);
            let end = if lo.is_zero() { Int::one() } else { (&lo * 2_i32).min(self.scale.clone()) };
            bounds[depth] = (lo, &end - 1);
            lo = end;
            let Some(mut cell) = self.cell(bounds)? else { continue };
            if cell.point()?.is_none() {
                continue;
            }
            if depth + 1 == bounds.len() {
                record!(|s| s.occupied += 1);
                count += 1;
            } else {
                count += self.search(bounds, depth + 1)?;
            }
        }
        bounds[depth] = (Int::ZERO, &self.scale - 1);
        Ok(count)
    }
}

pub(super) fn representatives(mut columns: Vec<Vector>) -> Result<usize> {
    region()?;
    // Wide rays first narrow the box for w early.
    columns.sort_by_cached_key(|r| std::cmp::Reverse(dot(r, r)));
    let rays = Matrix::from_rows(columns[0].len(), &columns).transpose();
    let Some(chart) = Chart::new(rays)? else { return Ok(0) };
    chart.occupied()
}
