//! Affine upper bounds on hidden lattice widths of bounded real fibers.
#[cfg(icosa_diagnostics)]
mod dyadic;

use super::{
    Cone, Int, Matrix, Polyhedron, RayLimit, Vector, bounded, dot, negate, phase, primitive,
};
use crate::runtime::region;
use crate::{
    Result, invalid,
    matrix::{bases, unit},
    runtime,
};
use num_integer::Integer;
use num_traits::{One, Signed, Zero};
use std::collections::BTreeMap;

#[cfg(icosa_diagnostics)]
pub(super) fn occupied(rays: &Matrix) -> Result<usize> {
    let (n, k) = rays.shape();
    if k == 0 || k > n {
        return Err(invalid("expected independent columns"));
    }
    let columns = rays.transpose().rows().map(<[_]>::to_vec).collect();
    phase("dyadic cells", dyadic::representatives(columns))
}

/// A basis B of hidden normals, one per column, as `inverse` / `denominator`.
/// It certifies one endpoint of w when B⁻¹ w ≥ 0. The slack on each normal
/// keeps its fixed part.
pub(crate) struct Dual<'a, T: ?Sized> {
    pub(crate) inverse: Matrix,
    pub(crate) denominator: Int,
    pub(crate) slacks: Vec<&'a T>,
}

/// Every basis among the rows of `normals`, which belong to `slacks`.
pub(crate) fn duals<'a, T: ?Sized>(normals: &Matrix, slacks: &[&'a T]) -> Result<Vec<Dual<'a, T>>> {
    let (m, r) = normals.shape();
    let mut result = Vec::new();
    for indices in bases(m, r) {
        region()?;
        record!(|s| s.bases += 1);
        let basis = Matrix::from_rows(r, indices.iter().map(|&i| &normals[i]));
        if let Some((inverse, denominator)) = basis.scaled_inverse()? {
            runtime::expansion(r.saturating_mul(r))?;
            let slacks = indices.iter().map(|&i| slacks[i]).collect();
            result.push(Dual { inverse: inverse.transpose(), denominator, slacks });
        }
    }
    Ok(result)
}

/// The pairs that certify the lower and the upper endpoint of coordinate `j`.
pub(crate) fn opposite<'d, 'a, T: ?Sized>(
    dual: &'d [Dual<'a, T>],
    j: usize,
) -> impl Iterator<Item = (&'d Dual<'a, T>, &'d Dual<'a, T>)> {
    let lower = dual.iter().filter(move |b| b.inverse.rows().all(|v| !v[j].is_negative()));
    lower.flat_map(move |lo| {
        let upper = dual.iter().filter(move |b| b.inverse.rows().all(|v| !v[j].is_positive()));
        upper.map(move |hi| (lo, hi))
    })
}

/// The cone of all w whose lower endpoint `lo` certifies and whose upper endpoint `hi` certifies.
pub(crate) fn common_cone<T: ?Sized>(lo: &Dual<'_, T>, hi: &Dual<'_, T>) -> Vec<Vector> {
    let lower = lo.inverse.rows().map(<[Int]>::to_vec);
    let mut rows: Vec<_> = lower.chain(hi.inverse.rows().map(negate)).collect();
    for row in &mut rows {
        row.push(Int::ZERO);
    }
    rows
}

fn hidden_duals(p: &Polyhedron, visible: usize) -> Result<Vec<Dual<'_, [Int]>>> {
    let active: Vec<_> = p
        .rows
        .iter()
        .filter(|row| row[visible..p.dim].iter().any(|a| !a.is_zero()))
        .map(Vec::as_slice)
        .collect();
    record!(|s| {
        s.searches += 1;
        s.hidden_rows += active.len();
    });
    let normals = active.iter().map(|row| &row[visible..p.dim]);
    duals(&Matrix::from_rows(p.dim - visible, normals), &active)
}

#[derive(PartialEq, Eq, PartialOrd, Ord)]
struct Score {
    numerator: Vector,
    denominator: Int,
}

impl Score {
    fn new(lo: &Dual<'_, [Int]>, hi: &Dual<'_, [Int]>, axis: &[Int], visible: usize) -> Self {
        let mut bound = vec![Int::ZERO; visible + 1];
        for (basis, scale) in [(lo, hi.denominator.clone()), (hi, -&lo.denominator)] {
            for (v, row) in basis.inverse.rows().zip(&basis.slacks) {
                let c = dot(v, axis) * &scale;
                for (a, x) in bound.iter_mut().zip(row[..visible].iter().chain(row.last())) {
                    *a += &c * x;
                }
            }
        }
        bound.push(&lo.denominator * &hi.denominator);
        let mut numerator = primitive(bound);
        let denominator = numerator.pop().unwrap();
        Self { numerator, denominator }
    }

    fn thin(&self) -> bool {
        let (offset, coefficients) = self.numerator.split_last().unwrap();
        coefficients.iter().all(Zero::is_zero) && offset < &self.denominator
    }

    // self ≤ other, with integer ties awarded to the earlier score.
    fn guard(&self, other: &Self) -> (Vector, Int) {
        let mut row: Vector = self
            .numerator
            .iter()
            .zip(&other.numerator)
            .map(|(a, b)| b * &self.denominator - a * &other.denominator)
            .collect();
        let mut offset = row.pop().unwrap();
        if other < self {
            offset -= 1;
        }
        let g = row.iter().fold(Int::ZERO, |g, x| g.gcd(x));
        if g > Int::one() {
            for x in &mut row {
                *x /= &g;
            }
            offset = offset.div_floor(&g);
        }
        (row, offset)
    }

    // Only the tightest bound for each primitive key normal can affect
    // membership. Reject conflicting bounds before enumerating bases.
    fn chamber(
        &self,
        p: &Polyhedron,
        table: &BTreeMap<Self, Vector>,
    ) -> Result<Option<Polyhedron>> {
        let mut guards = BTreeMap::<Vector, Int>::new();
        for other in table.keys().filter(|&s| s != self) {
            region()?;
            record!(|s| s.guards += 1);
            let (normal, offset) = self.guard(other);
            if normal.iter().all(Zero::is_zero) {
                if offset.is_negative() {
                    return Ok(None);
                }
                continue;
            }
            if guards.get(&negate(&normal)).is_some_and(|c| (c + &offset).is_negative()) {
                return Ok(None);
            }
            let bound = guards.entry(normal).or_insert_with(|| offset.clone());
            if offset < *bound {
                *bound = offset;
            }
        }
        let mut child = p.clone();
        child.rows.extend(guards.into_iter().map(|(mut row, offset)| {
            row.resize(p.dim, Int::ZERO);
            row.push(offset);
            row
        }));
        Ok(Some(child))
    }
}

fn thin_axis(dual: &[Dual<'_, [Int]>], visible: usize, r: usize) -> Result<Option<Vector>> {
    for j in 0..r {
        let axis = unit(r, j);
        for (lo, hi) in opposite(dual, j) {
            region()?;
            if Score::new(lo, hi, &axis, visible).thin() {
                return Ok(Some(axis));
            }
        }
    }
    Ok(None)
}

// The planar integer hull is the chain of primitive directions between
// the two rays. Consecutive directions have determinant one. Skip a
// collinear run in one division since only its endpoints can minimize.
fn planar(mut rays: Vec<Vector>) -> Result<Vec<Vector>> {
    let det = |a: &[Int], b: &[Int]| &a[0] * &b[1] - &a[1] * &b[0];
    let mut u = rays.pop().unwrap();
    let mut v = rays.pop().unwrap();
    if det(&u, &v).is_negative() {
        std::mem::swap(&mut u, &mut v);
    }
    while u != v {
        region()?;
        rays.push(u.clone());
        let d = det(&u, &v);
        let eg = u[0].extended_gcd(&u[1]);
        let step = [-eg.y, eg.x];
        // Choose delta with det(u,delta)=1 and -d <= det(delta,v) < 0.
        let q = det(&step, &v).div_floor(&d) + Int::one();
        let delta = [&step[0] - &q * &u[0], &step[1] - &q * &u[1]];
        let run = d / -det(&delta, &v);
        for (x, a) in u.iter_mut().zip(delta) {
            *x += &run * a;
        }
    }
    rays.push(v);
    Ok(rays)
}

/// The primitive integral directions that minimize every width bound linear on the common
/// cone of `lo` and `hi`, sorted. These are its extreme rays and the integral vertices of its
/// slice `1 <= g·w <= b`, where `g` sums the rows of `lo` and `b` sums `g` over the rays.
pub(crate) fn directions<T: ?Sized>(lo: &Dual<'_, T>, hi: &Dual<'_, T>) -> Result<Vec<Vector>> {
    region()?;
    let n = lo.slacks.len();
    let mut rows = common_cone(lo, hi);
    let linear: Vec<_> = rows.iter().map(|row| row[..n].to_vec()).collect();
    let rays = Cone::from_rows_with(n, &linear, RayLimit::Request)?.rays;
    let mut result = if rays.len() < 2 {
        rays
    } else if n == 2 {
        planar(rays)?
    } else {
        let g: Vector = (0..n).map(|j| lo.inverse.rows().map(|v| &v[j]).sum::<Int>()).collect();
        let b: Int = rays.iter().map(|v| dot(&g, v)).sum();
        rows.push(g.iter().cloned().chain([-Int::one()]).collect());
        rows.push(negate(&g).into_iter().chain([b]).collect());
        let (_, points) = Polyhedron::new(n, rows)?.lattice_hull_with(RayLimit::Request)?;
        points.into_iter().filter_map(|mut p| p.pop()?.is_one().then(|| primitive(p))).collect()
    };
    result.sort_unstable();
    result.dedup();
    Ok(result)
}

fn scores(dual: &[Dual<'_, [Int]>], visible: usize) -> Result<BTreeMap<Score, Vector>> {
    let mut result = BTreeMap::new();
    for (i, lo) in dual.iter().enumerate() {
        for hi in &dual[..i] {
            region()?;
            record!(|s| s.pairs += 1);
            for axis in directions(lo, hi)? {
                region()?;
                let score = Score::new(lo, hi, &axis, visible);
                result.entry(score).or_insert(axis);
            }
        }
    }
    record!(|s| s.scores += result.len());
    Ok(result)
}

// For primitive w, row Hermite gives U w = e₁. Thus putting u = Uᵀ t
// exposes w·u as t₁ and keeps all prior keys unchanged.
fn expose(p: &Polyhedron, visible: usize, axis: &[Int]) -> Result<Polyhedron> {
    let (h, u) = Matrix::from_rows(axis.len(), [axis]).transpose().hermite()?;
    if !h[0][0].is_one() {
        return Err(invalid("expected primitive height"));
    }
    let mut map = Matrix::identity(p.dim);
    for (i, row) in u.transpose().rows().enumerate() {
        map[visible + i][visible..].clone_from_slice(row);
    }
    map.insert_column(p.dim);
    p.preimage(&map)
}

pub(super) fn chambers(
    p: &Polyhedron,
    visible: usize,
    mut visit: impl FnMut(&Polyhedron, usize) -> Result<()>,
) -> Result<()> {
    let r = p.dim - visible;
    let dual = phase("dual bases", hidden_duals(p, visible))?;
    if let Some(axis) = phase("thin axis", thin_axis(&dual, visible, r))? {
        record!(|s| {
            s.thin += 1;
            s.chambers += 1;
        });
        return visit(&expose(p, visible, &axis)?, 0);
    }
    let table = phase("width candidates", scores(&dual, visible))?;
    if table.is_empty() {
        return Err(invalid("bounded fiber missing width certificate"));
    }
    for (score, axis) in &table {
        let Some(child) = phase("chamber guards", score.chamber(p, &table))? else {
            continue;
        };
        if !phase("chamber feasibility", bounded::feasible(&child))? {
            continue;
        }
        record!(|s| s.chambers += 1);
        let limit = if score.thin() { 0 } else { r * r };
        visit(&expose(&child, visible, axis)?, limit)?;
    }
    Ok(())
}
