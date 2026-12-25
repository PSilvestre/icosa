//! Coefficientwise multiplication by matching preimages inside the shared support box.
use super::{FiniteSeries, Int, Interval, Matrix, Polyhedron, Q, Result, Term, Vector, widen};
use crate::matrix::negate;
use crate::runtime::{self, region};
use num_traits::{Signed, Zero};

// Bounds that follow from a coordinate of the cone tighten the common
// box. A ray pointing out through a tight face has coefficient zero.
fn clip(term: &Term, bounds: &mut [Interval]) -> bool {
    for (i, (p, (lo, hi))) in term.offset.iter().zip(bounds).enumerate() {
        if *p > *lo && term.rays.iter().all(|a| !a[i].is_negative()) {
            lo.clone_from(p);
        }
        if *p < *hi && term.rays.iter().all(|a| !a[i].is_positive()) {
            hi.clone_from(p);
        }
        if lo > hi {
            return false;
        }
    }
    true
}

fn active<'a>(term: &'a Term, bounds: &[Interval]) -> Vec<&'a Vector> {
    let mut rays: Vec<_> = term.rays.iter().collect();
    for (i, (p, (lo, hi))) in term.offset.iter().zip(bounds).enumerate() {
        if (p == hi && rays.iter().all(|a| !a[i].is_negative()))
            || (p == lo && rays.iter().all(|a| !a[i].is_positive()))
        {
            rays.retain(|a| a[i].is_zero());
        }
    }
    rays
}

// Lex-positive rays from both series have a common positive grading.
// Bounding p+Au therefore bounds every nonnegative component of u and v
// in the system p+Au=q+Cv. Equalities are reduced before cone enumeration.
fn preimages(left: &Term, right: &Term, bounds: &[Interval]) -> Result<(Polyhedron, Matrix)> {
    let left_rays = active(left, bounds);
    let right_rays = active(right, bounds);
    let n = left_rays.len() + right_rays.len();
    let rows_needed = n.saturating_add(5usize.saturating_mul(bounds.len()));
    runtime::expansion(rows_needed.saturating_mul(n + 1))?;
    let mut rows: Vec<_> = Matrix::identity(n + 1).rows().take(n).map(<[Int]>::to_vec).collect();
    let mut map = Matrix::zeros(0, n + 1);
    for (i, (lo, hi)) in bounds.iter().enumerate() {
        let mut image = vec![Int::ZERO; n + 1];
        for (x, ray) in image.iter_mut().zip(&left_rays) {
            x.clone_from(&ray[i]);
        }
        image[n].clone_from(&left.offset[i]);
        let mut equal = image.clone();
        for (x, ray) in equal[left_rays.len()..].iter_mut().zip(&right_rays) {
            *x = -&ray[i];
        }
        equal[n] -= &right.offset[i];
        rows.push(negate(&equal));
        rows.push(equal);

        let mut lower = image.clone();
        lower[n] -= lo;
        let mut upper = negate(&image);
        upper[n] += hi;
        rows.extend([lower, upper].into_iter().filter(|row| row.iter().any(Signed::is_negative)));
        map.push_row(image);
    }
    Ok((Polyhedron::new(n, rows)?, map))
}

impl FiniteSeries {
    pub(super) fn matching(&self, other: &Self) -> Result<Self> {
        debug_assert_eq!(self.dim, other.dim);
        record!(|s| s.matches += 1);
        let mut out = Self::empty(self.dim);
        let (Some(left), Some(right)) = (&self.bounds, &other.bounds) else { return Ok(out) };
        let common: Vec<Interval> = left
            .iter()
            .zip(right)
            .map(|((a, b), (c, d))| (a.max(c).clone(), b.min(d).clone()))
            .collect();
        if common.iter().any(|(lo, hi)| lo > hi) {
            return Ok(out);
        }
        if self.match_points(other, &mut out)? {
            out.set_bounds(common);
            return Ok(out);
        }
        for (left, x) in &self.terms {
            region()?;
            let mut outer = common.clone();
            if !clip(left, &mut outer) {
                continue;
            }
            for (right, y) in &other.terms {
                region()?;
                record!(|s| s.term_pairs += 1);
                let mut inner = outer.clone();
                if !clip(right, &mut inner) {
                    continue;
                }
                let (p, map) = preimages(left, right, &inner)?;
                let matched = Self::points(&p)?.push(&map)?;
                out.accumulate(matched, &(x * y))?;
            }
        }
        out.set_bounds(common);
        Ok(out)
    }

    /// Add a multiple of another series. The sum of indicators is an
    /// indicator only when their supports are disjoint.
    pub(in crate::polyhedron) fn accumulate(&mut self, other: Self, scale: &Q) -> Result<()> {
        debug_assert_eq!(self.dim, other.dim);
        let Some(bounds) = other.bounds else { return Ok(()) };
        widen(&mut self.bounds, bounds);
        for (term, weight) in other.terms {
            region()?;
            self.insert(term, weight * scale)?;
        }
        Ok(())
    }
}
