//! Parametric lattice width and recursive projection of thin integer layers.
use super::{Affine, Result, region};
use crate::matrix::{dot, unit};
use crate::polyhedron::width::{Dual, directions, duals, opposite};
use crate::{Int, Matrix};
use num_integer::Integer;
use std::collections::BTreeMap;

impl Dual<'_, Affine> {
    fn height(&self, w: &[Int]) -> Affine {
        let coefficients: Vec<_> = self.inverse.rows().map(|v| dot(v, w)).collect();
        Affine::combination(&coefficients, self.slacks.iter().copied())
    }
}

pub(super) struct Layer {
    pub(super) height: Affine,
    pub(super) step: Int,
    pub(super) axis: Vec<Int>,
}

pub(super) type Width = (Affine, Int);

// The height of `axis` above its lower support bound. An opposite basis
// bounds the same axis from above, which gives the width.
fn layer(lo: &Dual<'_, Affine>, hi: &Dual<'_, Affine>, axis: Vec<Int>) -> (Width, Layer) {
    let height = lo.height(&axis);
    let span = height.clone() * hi.denominator.clone() - hi.height(&axis) * lo.denominator.clone();
    let width = (span, &lo.denominator * &hi.denominator);
    (width, Layer { height, step: lo.denominator.clone(), axis })
}

fn thin(dual: &[Dual<'_, Affine>], n: usize) -> Result<Option<(Width, Layer)>> {
    // Try the duals of the reduced basis first. A width below one
    // certifies a single layer without constructing any integer hull.
    for j in (0..n).rev() {
        let axis = unit(n, j);
        for (lo, hi) in opposite(dual, j) {
            region()?;
            let (width, layer) = layer(lo, hi, axis.clone());
            if width.0.value().is_some_and(|v| v < &width.1) {
                return Ok(Some((width, layer)));
            }
        }
    }
    Ok(None)
}

pub(super) fn candidates(slacks: &[&Affine], moves: &Matrix) -> Result<BTreeMap<Width, Layer>> {
    let dual = duals(&moves.transpose(), slacks)?;
    if let Some(single) = thin(&dual, moves.shape().0)? {
        return Ok(BTreeMap::from([single]));
    }
    let mut result = BTreeMap::new();
    for (i, lo) in dual.iter().enumerate() {
        for hi in &dual[..i] {
            for axis in directions(lo, hi)? {
                region()?;
                let ((mut span, mut d), layer) = layer(lo, hi, axis);
                let g = span.iter().fold(d.gcd(span.intercept()), |g, (_, a)| g.gcd(a));
                span.divide_floor(&g);
                d /= g;
                if span.value().is_some() {
                    if result.keys().any(|(f, e): &Width| {
                        f.value().is_some_and(|v| v * &d <= span.intercept() * e)
                    }) {
                        continue;
                    }
                    result.retain(|(f, _), _| f.value().is_none());
                }
                result.entry((span, d)).or_insert(layer);
            }
        }
    }
    Ok(result)
}
