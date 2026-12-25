//! Distinct integer images of bounded lifts. An exposed height is the last
//! key of the child, so each chamber can discard it before disjoint addition.
use super::{Matrix, Polyhedron, Result, bounded, finite::FiniteSeries, width};
use num_traits::{One, Zero};

/// The indicator of the image of the integer points.
pub(super) fn image(p: &Polyhedron, map: &Matrix) -> Result<FiniteSeries> {
    let Some((section, affine)) = p.restrict(map)? else {
        return Ok(FiniteSeries::empty(map.shape().0));
    };
    let (lift, embedding) = bounded::adapt(&section, &affine)?;
    let visible = embedding.shape().1 - 1;
    project(&lift, visible)?.push(&embedding)
}

/// The indicator of the first `visible` coordinates of the integer points.
fn project(p: &Polyhedron, visible: usize) -> Result<FiniteSeries> {
    let hidden = p.dim - visible;
    if visible == 0 && hidden > 0 {
        // A constant map has one key exactly when the lift has a lattice point.
        let count = FiniteSeries::points(p)?.moment(&[])?;
        if count.is_zero() {
            return Ok(FiniteSeries::empty(0));
        }
        return FiniteSeries::points(&Polyhedron::new(0, vec![])?);
    }
    match hidden {
        0 => return FiniteSeries::points(p),
        1 => return FiniteSeries::one_hidden(p, false),
        _ => {}
    }
    let mut keys = FiniteSeries::empty(visible);
    width::chambers(p, visible, |child, shifts| {
        // The height filter multiplies the keys of this child.
        let heights = if hidden == 2 {
            FiniteSeries::one_hidden(child, true)?
        } else {
            project(child, visible + 1)?
        };
        keys.accumulate(heights.filter(shifts)?, &One::one())
    })?;
    Ok(keys)
}
