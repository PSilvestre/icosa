//! Distinct integer images of bounded lifts. An exposed height is the last
//! key of the child, so each chamber can discard it before disjoint addition.
#[cfg(icosa_diagnostics)]
use super::Int;
use super::{Matrix, Polyhedron, Result, bounded, finite::FiniteSeries, invalid, width};
#[cfg(icosa_diagnostics)]
use num_integer::Integer;
use num_traits::{One, Zero};

/// The indicator of the image of the integer points.
pub(super) fn image(p: &Polyhedron, map: &Matrix) -> Result<FiniteSeries> {
    let Some((section, affine)) = p.restrict(map)? else {
        return Ok(FiniteSeries::empty(map.shape().0));
    };
    let (lift, embedding) = bounded::adapt(&section, &affine)?;
    let visible = embedding.shape().1 - 1;
    record!(|s| {
        s.hidden = lift.dim - visible;
        s.offset = affine.rows().map(|row| row[section.dim].clone()).collect();
        s.row_gcd = affine
            .rows()
            .map(|row| row[..section.dim].iter().fold(Int::ZERO, |g, x| g.gcd(x)))
            .collect();
    });
    project(&lift, visible, false)?.push(&embedding)
}

/// The indicator of the first `visible` coordinates of the integer points.
pub(super) fn project(p: &Polyhedron, visible: usize, early: bool) -> Result<FiniteSeries> {
    let hidden = p.dim.checked_sub(visible).ok_or_else(|| invalid("too many key coordinates"))?;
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
            project(child, visible + 1, early)?
        };
        if shifts != 0 {
            record!(|s| s.height_filters += 1);
        }
        keys.accumulate(heights.filter(shifts, early)?, &One::one())
    })?;
    Ok(keys)
}

/// The number of chambers with one hidden coordinate, without any series.
#[cfg(icosa_diagnostics)]
pub(super) fn leaves(p: &Polyhedron, visible: usize) -> Result<usize> {
    if p.dim < visible + 2 {
        return Ok(1);
    }
    let mut count = 0;
    width::chambers(p, visible, |child, _| {
        count += leaves(child, visible + 1)?;
        Ok(())
    })?;
    Ok(count)
}
