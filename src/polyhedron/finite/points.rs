//! The points of a bounded section as signed cones at its rational vertices.
use super::{FiniteSeries, Int, Matrix, Polyhedron, Result, Term, Vector, dot, lattice, widen};
use num_integer::Integer;

impl FiniteSeries {
    /// Sum over a known bounded section, retaining the ambient coordinates.
    pub(in crate::polyhedron) fn points(p: &Polyhedron) -> Result<Self> {
        let mut identity = Matrix::identity(p.dim);
        identity.insert_column(p.dim);
        let Some((section, map)) = p.restrict(&identity)? else {
            return Ok(Self::empty(p.dim));
        };
        let n = section.dim;
        let mut bounds = None;
        let mut sum = Self::empty(n);
        lattice::vertices(
            n,
            &section.rows,
            |indices, inverse, d, margins| {
                record!(|s| {
                    s.max_inverse_bits = s.max_inverse_bits.max(inverse.max_bits()).max(d.bits());
                });
                let rhs: Vector = indices.iter().map(|&i| -&section.rows[i][n]).collect();
                let v: Vector = inverse.rows().map(|r| dot(r, &rhs)).chain([d.clone()]).collect();
                let outside = |(r, &strict): (&Vector, &bool)| dot(r, &v) < Int::from(strict);
                if section.rows.iter().zip(margins).any(outside) {
                    return Ok(None);
                }
                let corner = v[..n].iter().map(|a| (a.div_ceil(d), a.div_floor(d)));
                widen(&mut bounds, corner.collect());
                Ok(Some(v))
            },
            |v, sign, normals, rays| sum.insert(Term::rounded(v, normals, rays), sign),
        )?;
        if let Some(bounds) = bounds {
            sum.set_bounds(bounds);
        }
        if n == p.dim { Ok(sum) } else { sum.push(&map) }
    }
}
