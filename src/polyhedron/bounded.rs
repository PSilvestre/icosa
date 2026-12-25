//! Rational admission and integral coordinate changes for bounded images.
use super::{Int, Matrix, Polyhedron, RayLimit, integer, unit};
use crate::runtime::region;
use crate::{Result, Work, invalid, runtime};
use num_traits::Zero;

pub(super) enum Domain {
    Empty,
    Unbounded,
    Bounded,
}

// The homogeneous cone with time t >= 0 has a ray at positive time exactly when the
// polyhedron has a rational point. A line or a ray at time zero then recedes. Neither
// test makes an assertion about integer points.
pub(super) fn classify(p: &Polyhedron) -> Result<Domain> {
    let cone = p.cone_with(RayLimit::Request)?;
    Ok(if cone.is_empty() {
        Domain::Empty
    } else if cone.bounded_vertices(p.dim).is_some() {
        Domain::Bounded
    } else {
        Domain::Unbounded
    })
}

pub(super) fn feasible(p: &Polyhedron) -> Result<bool> {
    Ok(!p.cone_with(RayLimit::Request)?.is_empty())
}

// H = U Aᵀ. The trailing columns of Uᵀ span the saturated kernel.
// Return the visible columns of A Uᵀ with their original offsets.
fn chart<'a>(
    n: usize,
    rows: impl ExactSizeIterator<Item = &'a [Int]> + Clone,
) -> Result<(Matrix, Matrix)> {
    region()?;
    runtime::expansion(n.saturating_mul(rows.len().saturating_add(n)))?;
    let linear = Matrix::from_rows(n, rows.clone().map(|row| &row[..n]));
    let (mut h, u) = linear.transpose().hermite()?;
    h.retain_rows(|r| r.iter().any(|x| !x.is_zero()));
    h.push_row(rows.map(|row| row[n].clone()));
    Ok((h.transpose(), u.transpose()))
}

impl Polyhedron {
    /// Solve equalities until none is left, stated or exposed by tightening, and compose the
    /// map with each solution. Restriction to an equality lattice is bijective and lowers the
    /// dimension. `None` when these steps show that there is no integer point.
    pub(super) fn restrict(&self, map: &Matrix) -> Result<Option<(Self, Matrix)>> {
        if map.shape().1 != self.dim + 1 {
            return Err(invalid("wrong affine input dimension"));
        }
        let (mut section, mut output) = (self.clone(), map.clone());
        loop {
            let Some(rows) = integer::tighten(section.rows) else { return Ok(None) };
            section.rows = rows;
            let solved = integer::equality_lattice(section.dim, &section.rows)?;
            let Some((origin, mut change, rest)) = solved else { return Ok(None) };
            let (n, free) = change.shape();
            if free == n {
                return Ok(Some((section, output)));
            }
            runtime::charge(Work::Elimination)?;
            region()?;
            runtime::expansion((n + 1).saturating_mul(free + 1))?;
            change.insert_column(free);
            for (i, offset) in origin.into_iter().enumerate() {
                change[i][free] = offset;
            }
            change.push_row(unit(free + 1, free));
            output = output.multiply(&change)?;
            section = Self { dim: free, rows: rest };
        }
    }
}

/// Change coordinates so that the kernel of the map comes last. The new map
/// embeds the other coordinates.
pub(super) fn adapt(p: &Polyhedron, map: &Matrix) -> Result<(Polyhedron, Matrix)> {
    let (embedding, mut change) = chart(p.dim, map.rows())?;
    if embedding.shape().1 == p.dim + 1 {
        return Ok((p.clone(), map.clone()));
    }
    if change == Matrix::identity(p.dim) {
        return Ok((p.clone(), embedding));
    }
    change.insert_column(p.dim);
    Ok((p.preimage(&change)?, embedding))
}
