//! A small projected support can stay explicit across repeated products.
use super::{FiniteSeries, Int, Polyhedron, Q, Result, Term, runtime};
use crate::runtime::region;
use num_traits::{One, ToPrimitive};

// Bound the scan independently of coefficient size and the caller's allowance.
const MAX_KEYS: usize = 4096;

impl FiniteSeries {
    // At a fixed prefix the last coordinate ranges over an integer interval.
    // Test its endpoints once, even when the interval has many witnesses.
    pub(super) fn small_image(&self, p: &Polyhedron, last: usize) -> Result<Option<Self>> {
        let Some(bounds) = &self.bounds else { return Ok(Some(Self::empty(last))) };
        let keys = &bounds[..last];
        let mut size = 1usize;
        let mut lengths = Vec::with_capacity(last);
        for (lo, hi) in keys {
            let Some(len) = (hi - lo + Int::one()).to_usize() else { return Ok(None) };
            size = size.saturating_mul(len);
            if size > MAX_KEYS {
                return Ok(None);
            }
            lengths.push(len);
        }
        let mut out = Self::empty(last);
        let mut point = vec![Int::ZERO; p.dim];
        let mut visits = runtime::Traversal::default();
        for mut index in 0..size {
            region()?;
            visits.add(p.dim.saturating_mul(p.rows.len()))?;
            for (x, ((lo, _), len)) in point.iter_mut().zip(keys.iter().zip(&lengths)) {
                *x = lo + index % len;
                index /= len;
            }
            if p.integer_interval(last, &point, bounds[last].clone()).is_some() {
                out.insert(Term { offset: point[..last].to_vec(), rays: vec![] }, Q::one())?;
            }
        }
        record!(|s| s.scanned_keys += size);
        out.set_bounds(keys.to_vec());
        Ok(Some(out))
    }

    // A rayless term names one coefficient. Equal offsets were already
    // combined by insertion, including all signs and multiplicities.
    pub(super) fn match_points(&self, other: &Self, out: &mut Self) -> Result<bool> {
        if self.terms.keys().chain(other.terms.keys()).any(|term| !term.rays.is_empty()) {
            return Ok(false);
        }
        let (small, large) =
            if self.terms.len() <= other.terms.len() { (self, other) } else { (other, self) };
        for (term, a) in &small.terms {
            region()?;
            record!(|s| s.point_lookups += 1);
            if let Some(b) = large.terms.get(term) {
                out.insert(term.clone(), a * b)?;
            }
        }
        Ok(true)
    }
}
