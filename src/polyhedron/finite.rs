//! Finite Laurent sums. Bounds apply to the sum after cancellation, never to an individual cone.
//! An indicator is a finite sum whose coefficients are all zero or one.
mod points;
mod product;
mod sparse;
use super::{
    Int, Interval, Matrix, Polyhedron, Rational as Q, Result, Vector, dot, invalid, lattice, phase,
    range,
};
use crate::runtime::{self, region};
use num_traits::{One, Signed, Zero};
use std::collections::BTreeMap;

type Term = lattice::Term<Vector>;

#[derive(Clone)]
pub(super) struct FiniteSeries {
    dim: usize,
    bounds: Option<Vec<Interval>>,
    terms: BTreeMap<Term, Q>,
}

// Translate a polynomial in descending powers by Horner's rule. The leading
// coefficients cancel in P(x+k) - P(x), lowering the degree by one.
fn difference(poly: &[Q], k: &Int) -> Vec<Q> {
    let mut shifted = poly.to_vec();
    for i in 1..poly.len() {
        for j in (1..=i).rev() {
            let change = &shifted[j - 1] * k;
            shifted[j] += change;
        }
    }
    shifted.into_iter().zip(poly).skip(1).map(|(a, b)| a - b).collect()
}

// Grow a box to contain another.
fn widen(bounds: &mut Option<Vec<Interval>>, other: Vec<Interval>) {
    if let Some(bounds) = bounds {
        for ((lo, hi), (a, b)) in bounds.iter_mut().zip(other) {
            *lo = std::mem::take(lo).min(a);
            *hi = std::mem::take(hi).max(b);
        }
    } else {
        *bounds = Some(other);
    }
}

impl FiniteSeries {
    pub(super) fn empty(dim: usize) -> Self {
        Self { dim, bounds: None, terms: BTreeMap::new() }
    }

    fn set_bounds(&mut self, bounds: Vec<Interval>) {
        debug_assert_eq!(bounds.len(), self.dim);
        if self.terms.is_empty() || bounds.iter().any(|(lo, hi)| lo > hi) {
            self.terms.clear();
            self.bounds = None;
        } else {
            self.bounds = Some(bounds);
        }
    }

    // Lex-positive rays admit a common grading for coefficient products.
    // Reversing a ray uses 1/(1-z^a) = -z^(-a)/(1-z^(-a)).
    fn insert(&mut self, mut term: Term, mut weight: Q) -> Result<()> {
        if weight.is_zero() {
            return Ok(());
        }
        runtime::expansion(self.dim.saturating_mul(1 + term.rays.len()))?;
        for ray in &mut term.rays {
            let first = ray.iter().find(|x| !x.is_zero()).ok_or_else(|| invalid("zero ray"))?;
            if first.is_negative() {
                for (p, a) in term.offset.iter_mut().zip(ray) {
                    *a = -std::mem::take(a);
                    *p += &*a;
                }
                weight = -weight;
            }
        }
        term.rays.sort_unstable();
        lattice::add_term(&mut self.terms, term, weight);
        record!(|s| s.peak_terms = s.peak_terms.max(self.terms.len()));
        Ok(())
    }

    pub(super) fn moment(&self, axes: &[usize]) -> Result<Int> {
        if axes.iter().any(|&axis| axis >= self.dim) {
            return Err(invalid("moment axis outside series"));
        }
        lattice::moment(self.dim, &self.terms.iter(), axes)
    }

    pub(super) fn push(&self, map: &Matrix) -> Result<Self> {
        let (dim, width) = map.shape();
        debug_assert_eq!(width, self.dim + 1);
        let mut out = Self::empty(dim);
        let Some(bounds) = &self.bounds else { return Ok(out) };
        let mut direction = vec![];
        for (term, weight) in &self.terms {
            region()?;
            runtime::expansion(dim.saturating_mul(self.dim).saturating_mul(term.rays.len() + 1))?;
            let offset = map.rows().map(|row| dot(row, &term.offset) + &row[self.dim]).collect();
            let rays =
                term.rays.iter().map(|a| map.rows().map(|row| dot(row, a)).collect()).collect();
            let projected = Term { offset, rays };
            if projected.rays.iter().any(|a| a.iter().all(Zero::is_zero)) {
                if direction.is_empty() {
                    // All terms must use the same perturbation.
                    let rays: Vec<_> = self.terms.keys().flat_map(|term| &term.rays).collect();
                    direction = lattice::direction(self.dim, &[&vec![Int::ZERO; self.dim]], &rays)?;
                }
                out.singular(projected, term, weight, &direction)?;
            } else {
                out.insert(projected, weight.clone())?;
            }
        }
        let image = map.rows().map(|row| {
            let (lo, hi) = range(row, bounds);
            (lo + &row[self.dim], hi + &row[self.dim])
        });
        out.set_bounds(image.collect());
        Ok(out)
    }

    // The finite part of an image whose map collapses some rays of `term`.
    // With exponential perturbation, each extra power of Y/(1-Y) in
    // 1/(1-Y exp(k t)) multiplies the numerator by exp(k t)-1. This
    // takes one forward difference of the collapsed factors' finite part.
    fn singular(&mut self, image: Term, term: &Term, weight: &Q, direction: &[Int]) -> Result<()> {
        let mut poles = vec![];
        let mut steps = vec![];
        let mut rays = Vec::new();
        for (ray, mapped) in term.rays.iter().zip(image.rays) {
            let k = dot(ray, direction);
            if mapped.iter().all(Zero::is_zero) {
                poles.push(k);
            } else {
                rays.push(mapped);
                steps.push(k);
            }
        }
        let height = dot(&term.offset, direction);
        runtime::expansion(poles.len().saturating_pow(3))?;
        let poly = lattice::coefficients(Q::one(), &poles, 0);
        let mut pending = vec![(0, Term { offset: image.offset, rays }, poly)];
        while let Some((start, term, poly)) = pending.pop() {
            if poly.len() > 1 {
                for (j, k) in steps.iter().enumerate().skip(start) {
                    region()?;
                    runtime::expansion(poly.len().saturating_pow(2))?;
                    let mut next = term.clone();
                    let ray = &term.rays[j];
                    for (x, a) in next.offset.iter_mut().zip(ray) {
                        *x += a;
                    }
                    next.rays.push(ray.clone());
                    // Nondecreasing indices visit each choice of powers once.
                    pending.push((j, next, difference(&poly, k)));
                }
            }
            self.insert(term, weight * lattice::evaluate(&poly, &height))?;
        }
        Ok(())
    }

    // Remove the support of another indicator.
    fn remove(&mut self, other: &Self) -> Result<()> {
        let common = self.matching(other)?;
        self.accumulate(common, &-Q::one())
    }

    #[cfg(icosa_diagnostics)]
    pub(super) fn union(&self, other: &Self) -> Result<Self> {
        let mut out = self.clone();
        out.remove(other)?;
        out.accumulate(other.clone(), &Q::one())?;
        Ok(out)
    }

    #[cfg(icosa_diagnostics)]
    pub(super) fn same(&self, other: &Self) -> Result<bool> {
        let mut delta = self.clone();
        delta.accumulate(other.clone(), &-Q::one())?;
        Ok(delta.matching(&delta)?.moment(&[])?.is_zero())
    }

    // The indicator of the points without their last coordinate. Each
    // nonempty fiber of that coordinate is an integer interval, so subtract
    // the known subset P ∩ (P+e) before dropping it.
    pub(super) fn one_hidden(p: &Polyhedron, for_matching: bool) -> Result<Self> {
        let last = p.dim - 1;
        let mut minima = Self::points(p)?;
        if for_matching && let Some(keys) = minima.small_image(p, last)? {
            return Ok(keys);
        }
        let mut shifted = p.clone();
        for row in &mut shifted.rows {
            if row[last].is_positive() {
                row[p.dim] = &row[p.dim] - &row[last];
            }
        }
        minima.accumulate(Self::points(&shifted)?, &-Q::one())?;
        minima.filter(0, false)
    }

    // Keep the least height of each key and drop the height, the last
    // coordinate. The input is the complete height indicator, including
    // predecessors removed by earlier shifts. A zero shift count certifies
    // a single height.
    pub(super) fn filter(self, shifts: usize, early: bool) -> Result<Self> {
        let mut shift = Matrix::identity(self.dim);
        shift.insert_column(self.dim);
        let mut drop = shift.clone();
        drop.pop_row();
        if shifts == 0 {
            return self.push(&drop);
        }
        let mut kept = self.clone();
        let mut counts = None;
        for j in 1..=shifts {
            shift[self.dim - 1][self.dim] = j.into();
            let predecessors = self.push(&shift)?;
            record!(|s| s.products += 1);
            phase("height product", kept.remove(&predecessors))?;
            record!(|s| s.shifts += 1);
            if early {
                let keys = kept.push(&drop)?;
                let sum = keys.moment(&[])?;
                let pairs = phase("collision product", keys.matching(&keys))?.moment(&[])? - sum;
                record!(|s| s.collisions.push(pairs.clone()));
                if pairs.is_zero() {
                    counts = Some(keys);
                    break;
                }
            }
        }
        #[cfg(icosa_diagnostics)]
        if crate::projection_reference::checking() {
            let total = kept.moment(&[self.dim - 1])?;
            record!(|s| s.height_sums.push(total));
        }
        counts.map_or_else(|| kept.push(&drop), Ok)
    }
}
