//! Construct the hull from inside. Its facets supply the objectives needed
//! to prove containment of every lattice point of the original polyhedron.
use super::{Cone, Int, IntegerProgram, Optimum, Polyhedron, RayLimit, Vector, dot, negate};
use crate::runtime::{Traversal, Workspace, region};
use crate::{Error, Result};
use num_traits::{One, Signed, Zero};
use std::collections::BTreeSet;

impl Cone {
    // Every line in the dual supplies both signs of an equality.
    fn facets(&self) -> impl Iterator<Item = Vec<Int>> {
        self.rays.iter().cloned().chain(self.lines.iter().flat_map(|v| [v.clone(), negate(v)]))
    }
}

impl Polyhedron {
    /// Closed convex hull of all integer points, including for unbounded
    /// polyhedra. An interrupted request never returns the intermediate
    /// inner approximation.
    pub fn integer_hull(&self) -> Result<Self> {
        Ok(self.lattice_hull_with(RayLimit::Ordinary)?.0)
    }

    // Projection commutes with closed convex hull for these rational polyhedra.
    // Keep the homogeneous coordinate when dropping the witness columns.
    // A witness-only direction projects to zero and contributes no constraint.
    pub(crate) fn projected_hull(
        visible: usize,
        clauses: impl ExactSizeIterator<Item = Result<Vec<Self>>>,
    ) -> Result<Self> {
        let single = clauses.len() == 1;
        let mut rows = BTreeSet::new();
        let mut batch = 64;
        let mut visits = Traversal::default();
        for clause in clauses {
            let pieces = clause?;
            if single
                && let [piece] = &pieces[..]
                && piece.dim == visible
            {
                return Ok(piece.lattice_hull_with(RayLimit::Ordinary)?.0);
            }
            for piece in pieces {
                visits.step()?;
                let (_, generators) = piece.lattice_hull_with(RayLimit::Ordinary)?;
                for mut row in generators {
                    visits.add(row.len())?;
                    row.swap(visible, piece.dim);
                    row.truncate(visible + 1);
                    if row.iter().any(|x| !x.is_zero()) {
                        row.shrink_to_fit();
                        rows.insert(row);
                    }
                }
                // Reduce only between complete pieces, so directions always
                // have a base point. Grow the batch if most points are extreme.
                if rows.len() >= batch {
                    let hull = Self::dual(visible, &rows.into_iter().collect::<Vec<_>>())?;
                    rows = hull.cone()?.into_rows().into_iter().collect();
                    batch = 64.max(2 * rows.len());
                }
            }
        }
        Self::dual(visible, &rows.into_iter().collect::<Vec<_>>())
    }

    // Return the generating points and directions with the certified facets. `Request` asks
    // each support objective of a fresh program and reserves workspace for the generators.
    pub(super) fn lattice_hull_with(&self, limit: RayLimit) -> Result<(Self, Vec<Vector>)> {
        let n = self.dim;
        let (fractional, mut generators): (Vec<_>, Vec<_>) =
            self.cone_with(limit)?.into_rows().into_iter().partition(|r| r[n] > Int::one());
        if fractional.is_empty() {
            return Ok((self.clone(), generators));
        }

        let fresh = || IntegerProgram::new(n, self.rows.clone());
        let mut shared = match limit {
            RayLimit::Ordinary => Some(fresh()?),
            RayLimit::Request => None,
        };
        let mut support = |objective: &[Int]| {
            region()?;
            match &mut shared {
                Some(program) => program.minimum(objective),
                None => fresh()?.minimum(objective),
            }
        };
        let mut storage = match limit {
            RayLimit::Ordinary => Workspace::default(),
            RayLimit::Request => Workspace::for_model(0)?,
        };
        let mut reserve = |count: usize| {
            let vectors = count.checked_add(fractional.len());
            storage.resize(vectors.and_then(|v| v.checked_mul(n + 1)).ok_or(Error::ALLOCATION)?)
        };
        reserve(generators.len())?;
        // Directions of a rational polyhedron can be scaled to integral
        // steps, but they belong to the integer hull only if it has a base.
        if !generators.iter().any(|r| r[n].is_one()) {
            let Optimum::Finite { mut point, .. } = support(&vec![Int::ZERO; n])? else {
                return Ok((Self::dual(n, &[])?, vec![]));
            };
            point.push(Int::one());
            reserve(generators.len() + 1)?;
            generators.push(point);
        }

        let mut dual = Cone::from_rows_with(n + 1, &generators, limit)?;
        let mut proven = BTreeSet::new();
        loop {
            let old = generators.len();
            for facet in dual.facets() {
                if proven.contains(&facet)
                    || generators[old..].iter().any(|v| dot(&facet, v).is_negative())
                {
                    continue;
                }
                if fractional.iter().any(|v| dot(&facet, v).is_negative()) {
                    let Optimum::Finite { value, mut point } = support(&facet[..n])? else {
                        return Err(crate::invalid("inconsistent hull support"));
                    };
                    if (value + &facet[n]).is_negative() {
                        point.push(Int::one());
                        reserve(generators.len() + 1)?;
                        generators.push(point);
                        continue;
                    }
                }
                proven.insert(facet);
            }
            if old == generators.len() {
                let mut rows = dual.into_rows();
                rows.retain(|r| r[..n].iter().any(|x| !x.is_zero()));
                return Ok((Self::new(n, rows)?, generators));
            }
            for i in old..generators.len() {
                dual.clip(&generators[i], &generators[..i])?;
            }
        }
    }
}
