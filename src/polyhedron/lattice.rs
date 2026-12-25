//! Brion's vertex sum with signed decomposition in the dual. The polar of
//! each discarded lower-dimensional boundary contains a line and contributes
//! zero. Specialize the resulting generating functions only after splitting.
use super::{Int, Matrix, Polyhedron, Rational as Q, Vector, dot, negate, primitive};
use crate::runtime::region;
use crate::{Error, Result, Work, matrix::bases, runtime};
use num_integer::Integer;
use num_traits::{One, Signed, Zero};
use std::collections::{BTreeMap, btree_map::Entry};

// Triangulate the dual cone at a non-simple vertex. Relax each active
// inequality by a different infinitesimal. At basis B the first nonzero
// coefficient of epsilon_j - A_j B^-1 epsilon_B decides feasibility.
fn strict(row: &[Int], j: usize, basis: &[usize], columns: &Matrix) -> bool {
    for (i, _) in basis.iter().enumerate().take_while(|&(_, &k)| k < j) {
        let c = dot(row, &columns[i]);
        if !c.is_zero() {
            return c.is_positive();
        }
    }
    false
}

// A row of d B^-1 is a lattice vector in the coordinates of the
// current dual basis. LLL finds shorter combinations. Centered residues
// ensure every nonempty child has at most half the parent determinant.
fn split(basis: &Matrix, mut inverse: Matrix, d: &Int) -> Result<(Vector, Vector)> {
    let n = basis.shape().0;
    if d.bits() > 4 {
        inverse.reduce_basis()?;
    }
    let half: Int = d / 2;
    let mut weights = (0..n)
        .map(|i| inverse[i].iter().map(|x| (x + &half).mod_floor(d) - &half).collect::<Vector>())
        .filter(|v| v.iter().any(|x| !x.is_zero()))
        .min_by_key(|v| dot(v, v))
        .expect("non-unimodular inverse");
    if !weights.iter().any(Signed::is_positive) {
        weights = negate(&weights);
    }
    let normal = (0..n)
        .map(|j| {
            let v: Int = weights.iter().enumerate().map(|(i, c)| c * &basis[i][j]).sum();
            debug_assert!(v.is_multiple_of(d));
            v / d
        })
        .collect();
    Ok((weights, primitive(normal)))
}

// The integer points of a shifted unimodular cone start at the vector
// with coordinates ceil(B v) in the primal basis. Columns of B^-1 are
// its rays. The actual apex v stays fixed through all dual subdivisions.
// Only the apex depends on the caller's representation of parameters.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct Term<T> {
    pub(crate) offset: T,
    pub(crate) rays: Vec<Vector>,
}

impl Term<Vector> {
    // The last coordinate of the apex is its denominator. Round the others along
    // the rows of `normals`, the dual basis of the rays.
    pub(super) fn rounded(apex: &[Int], normals: &Matrix, rays: &Matrix) -> Self {
        let n = apex.len() - 1;
        let heights: Vector = normals.rows().map(|row| dot(row, apex).div_ceil(&apex[n])).collect();
        let offset = rays.combine(vec![Int::ZERO; n], &heights);
        Self { offset, rays: rays.rows().map(<[Int]>::to_vec).collect() }
    }
}

/// Visit the signed unimodular cones at the vertices. Each normal has `n` coefficients and
/// can have a constant after them. The caller supplies the feasible apex of each perturbed
/// basis, then rounds that same apex in the coordinates of every cone.
pub(crate) fn vertices<V>(
    n: usize,
    normals: &[Vector],
    mut select: impl FnMut(&[usize], &Matrix, &Int, &[bool]) -> Result<Option<V>>,
    mut emit: impl FnMut(&V, Q, &Matrix, &Matrix) -> Result<()>,
) -> Result<()> {
    let mut visits = runtime::Traversal::default();
    for indices in bases(normals.len(), n) {
        region()?;
        visits.add(normals.len().saturating_mul(n))?;
        let basis = Matrix::from_rows(n, indices.iter().map(|&k| &normals[k][..n]));
        let Some((inverse, d)) = basis.scaled_inverse()? else { continue };
        let mut margins = vec![false; normals.len()];
        if normals.len() > n {
            let columns = inverse.transpose();
            for (j, row) in normals.iter().enumerate() {
                margins[j] = strict(row, j, &indices, &columns);
            }
        }
        let Some(vertex) = select(&indices, &inverse, &d, &margins)? else { continue };
        decompose(basis, inverse, d, |sign, b, rays| emit(&vertex, sign, b, rays))?;
    }
    Ok(())
}

fn decompose(
    basis: Matrix,
    inverse: Matrix,
    d: Int,
    mut emit: impl FnMut(Q, &Matrix, &Matrix) -> Result<()>,
) -> Result<()> {
    region()?;
    let mut stack = vec![(1_i32, basis, inverse, d)];
    while let Some((sign, b, inverse, d)) = stack.pop() {
        if d.is_one() {
            emit(Q::from_integer(sign.into()), &b, &inverse.transpose())?;
            continue;
        }
        let (weights, normal) = split(&b, inverse, &d)?;
        for (i, c) in weights.iter().enumerate().filter(|(_, c)| !c.is_zero()) {
            region()?;
            let mut child = b.clone();
            child[i].clone_from_slice(&normal);
            let (inv, scale) = child.scaled_inverse()?.expect("nonsingular cone");
            stack.push((if c.is_positive() { sign } else { -sign }, child, inv, scale));
        }
    }
    Ok(())
}

/// The value of a polynomial with coefficients by descending powers.
pub(super) fn evaluate(poly: &[Q], x: &Int) -> Q {
    poly.iter().fold(Q::zero(), |sum, c| sum * x + c)
}

/// Add a nonzero weight to the term `key`, and drop the term when the sum is zero.
pub(crate) fn add_term<K: Ord>(terms: &mut BTreeMap<K, Q>, key: K, weight: Q) {
    match terms.entry(key) {
        Entry::Vacant(slot) => {
            slot.insert(weight);
        }
        Entry::Occupied(mut slot) => {
            *slot.get_mut() += weight;
            if slot.get().is_zero() {
                slot.remove();
            }
        }
    }
}

// Coefficient of t^degree in weight * exp(h t) / product(1-exp(r t)),
// as a polynomial in h. Each denominator contributes one pole.
pub(super) fn coefficients(weight: Q, rays: &[Int], degree: usize) -> Vec<Q> {
    let n = rays.len() + degree;
    let mut series = vec![Q::zero(); n + 1];
    series[0] = weight;
    for r in rays {
        let mut denom = vec![Q::one()];
        for i in 1..=n {
            denom.push(&denom[i - 1] * Q::new(r.clone(), (i + 1).into()));
        }
        for i in 0..=n {
            let prior: Q = (1..=i).map(|j| &series[i - j] * &denom[j]).sum();
            series[i] = -&series[i] / r - prior;
        }
    }
    let mut factorial = Int::one();
    for (i, c) in series.iter_mut().rev().enumerate().skip(1) {
        factorial *= i;
        *c /= &factorial;
    }
    series
}

// In degree k the exponential gives (c.x)^k/k!. Taking k forward
// differences in the requested coordinate directions leaves exactly
// their product, including repeated axes. Combine equal shifts first.
fn differences(n: usize, axes: &[usize]) -> Result<BTreeMap<Vector, Int>> {
    let mut shifts = BTreeMap::from([(vec![Int::ZERO; n], Int::one())]);
    for &axis in axes {
        let mut next = BTreeMap::new();
        for (mut v, scale) in shifts {
            region()?;
            *next.entry(v.clone()).or_insert(Int::ZERO) -= &scale;
            v[axis] += 1;
            *next.entry(v).or_insert(Int::ZERO) += scale;
        }
        shifts = next;
    }
    Ok(shifts)
}

// The moment-curve direction (1, q, q², …) for the least q ≥ 1 such that
// no ray is orthogonal to it plus any shift. A nonzero ray rules out
// finitely many q. All terms and shifts need the same base direction for
// cancellation.
pub(super) fn direction(n: usize, shifts: &[&Vector], rays: &[&Vector]) -> Result<Vector> {
    let mut visits = runtime::Traversal::default();
    let mut q = Int::ZERO;
    'retry: loop {
        runtime::charge(Work::Direction, 1)?;
        q += 1;
        let base: Vector =
            std::iter::successors(Some(Int::one()), |x| Some(x * &q)).take(n).collect();
        for shift in shifts {
            let v: Vector = base.iter().zip(*shift).map(|(x, y)| x + y).collect();
            for ray in rays {
                visits.step()?;
                if dot(ray, &v).is_zero() {
                    continue 'retry;
                }
            }
        }
        return Ok(base);
    }
}

/// Evaluate a coordinate product on weighted cones in `n` dimensions, all along
/// one direction. Each visit gets an apex, that direction, the rays along it and a
/// polynomial in the height of the apex, by descending powers.
pub(crate) fn specialize<'t, T: 't>(
    n: usize,
    terms: &(impl Iterator<Item = (&'t Term<T>, &'t Q)> + Clone),
    axes: &[usize],
    mut visit: impl FnMut(&T, &[Int], Vector, Vec<Q>) -> Result<()>,
) -> Result<()> {
    if terms.clone().next().is_none() {
        return Ok(());
    }
    let shifts = differences(n, axes)?;
    let cone_rays: Vec<_> = terms.clone().flat_map(|(term, _)| &term.rays).collect();
    let base = direction(n, &shifts.keys().collect::<Vec<_>>(), &cone_rays)?;
    let mut visits = runtime::Traversal::default();
    for (shift, scale) in &shifts {
        let dir: Vector = base.iter().zip(shift).map(|(a, b)| a + b).collect();
        for (term, weight) in terms.clone() {
            if !axes.is_empty() {
                region()?;
            }
            let rays: Vector = term.rays.iter().map(|ray| dot(ray, &dir)).collect();
            let order = rays.len() + axes.len();
            visits.add(rays.len().saturating_mul(order).saturating_mul(order).max(1))?;
            let poly = coefficients(weight * scale, &rays, axes.len());
            visit(&term.offset, &dir, rays, poly)?;
        }
    }
    Ok(())
}

/// The moment of weighted cones with constant apexes.
pub(super) fn moment<'t>(
    n: usize,
    terms: &(impl Iterator<Item = (&'t Term<Vector>, &'t Q)> + Clone),
    axes: &[usize],
) -> Result<Int> {
    let mut total = Q::zero();
    specialize(n, terms, axes, |offset, direction, _, poly| {
        total += evaluate(&poly, &dot(offset, direction));
        Ok(())
    })?;
    if !total.is_integer() {
        return Err(Error::Internal("nonintegral lattice moment"));
    }
    Ok(total.to_integer())
}

impl Polyhedron {
    /// Count integer points by signed cone decomposition. The work counts
    /// candidate vertex bases and signed cones, independent of volume.
    pub fn lattice_count(&self) -> Result<Int> {
        let unused = Matrix::zeros(0, self.dim + 1);
        let Some((section, _)) = self.restrict(&unused)? else { return Ok(Int::ZERO) };
        let n = section.dim;
        let Some(apexes) = section.cone()?.bounded_vertices(n) else {
            return if section.integer_point()?.is_some() {
                Err(Error::Unbounded)
            } else {
                Ok(Int::ZERO)
            };
        };
        let mut cones = Vec::new();
        for v in apexes {
            let active: Vec<_> =
                section.rows.iter().filter(|row| dot(row, &v).is_zero()).cloned().collect();
            vertices(
                n,
                &active,
                |_, _, _, strict| Ok((!strict.contains(&true)).then_some(())),
                |(), sign, normals, rays| {
                    cones.push((Term::rounded(&v, normals, rays), sign));
                    Ok(())
                },
            )?;
        }
        let count = moment(n, &cones.iter().map(|(cone, sign)| (cone, sign)), &[])?;
        if count.is_negative() {
            return Err(Error::Internal("negative lattice count"));
        }
        Ok(count)
    }
}
