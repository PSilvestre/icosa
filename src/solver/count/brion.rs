//! Count a chamber without expanding its residue classes. For every
//! candidate vertex, derive the parameter guard of its perturbed basis.
//! All vertex terms share one specialization so their poles cancel.
use super::{Affine, Formula, Int, Output, Polynomial, Result};
use crate::name::Var;
use crate::polyhedron::lattice::{self, Term};
use crate::solver::{Atom, linear::lower};
use crate::{Error, Polyhedron, Rational};

// Separate the visible coordinate product from its parameter weight.
// A remaining floor depending on an axis still needs the slicing path.
pub(super) fn moments(axes: &[Var], weight: &Polynomial) -> Option<Vec<(Vec<usize>, Polynomial)>> {
    weight
        .terms()
        .map(|(c, factors)| {
            let mut powers = vec![];
            let mut params = vec![];
            for (f, d) in factors {
                if let Some(i) = axes.iter().position(|&x| f.contains(x)) {
                    if *d != Int::from(1) || *f != Affine::variable(axes[i]) {
                        return None;
                    }
                    powers.push(i);
                } else {
                    params.push((f.clone(), d.clone()));
                }
            }
            Some((powers, Polynomial::monomial(params, c.clone())))
        })
        .collect()
}

pub(super) fn integrate(
    f: &Formula,
    axes: &[Var],
    moments: &[(Vec<usize>, Polynomial)],
    out: &mut Output,
) -> Result<()> {
    let mut vars = axes.to_vec();
    vars.extend(f.names().into_iter().filter(|x| !axes.contains(x)));
    let params = &vars[axes.len()..];
    // Each division introduced by lower has exactly one quotient. The two
    // halves of a disequality are disjoint, so we can sum them directly.
    for poly in lower(&f.0[0], &vars)? {
        if params.is_empty()
            && let [(powers, weight)] = moments
            && powers.is_empty()
        {
            let count = poly.lattice_count()?;
            out.push((Formula::all([]), weight.clone().scaled(&Rational::from_integer(count))));
            continue;
        }
        let n = poly.dimension() - params.len();
        let mut normals = Vec::new();
        let mut offsets = Vec::new();
        for row in poly.rows() {
            normals.push([&row[..axes.len()], &row[vars.len()..poly.dimension()]].concat());
            let terms = params.iter().zip(&row[axes.len()..]).map(|(&x, a)| (x, a.clone()));
            offsets.push(Affine::from_coefficients(row[poly.dimension()].clone(), terms));
        }
        let recession = normals.iter().map(|a| [a.as_slice(), &[Int::ZERO]].concat()).collect();
        if !Polyhedron::new(n, recession)?.is_bounded()? {
            if poly.integer_point()?.is_some() {
                return Err(Error::Unbounded);
            }
            continue;
        }
        vertices(&normals, &offsets, n, moments, out)?;
    }
    Ok(())
}

fn vertices(
    normals: &[Vec<Int>],
    offsets: &[Affine],
    n: usize,
    moments: &[(Vec<usize>, Polynomial)],
    out: &mut Output,
) -> Result<()> {
    let mut cones = Vec::new();
    lattice::vertices(
        n,
        normals,
        |indices, inverse, d, strict| {
            let rhs: Vec<_> = indices.iter().map(|&k| -offsets[k].clone()).collect();
            let vertex: Vec<_> = inverse.rows().map(|r| Affine::combination(r, &rhs)).collect();
            let guard = Formula::all(normals.iter().enumerate().map(|(j, row)| {
                Atom::ge(
                    Affine::combination(row, &vertex) + offsets[j].clone() * d.clone()
                        - Affine::constant(i32::from(strict[j])),
                )
            }));
            if guard.sample()?.is_none() {
                return Ok(None);
            }
            let index = out.len();
            out.push((guard, Polynomial::default()));
            Ok(Some((index, vertex, d.clone())))
        },
        |(index, vertex, d), sign, m, rays| {
            let rays = rays.rows().map(<[Int]>::to_vec).collect();
            let ceil: Vec<_> = m
                .rows()
                .map(|r| {
                    Polynomial::floor(Affine::combination(r, vertex) + Affine::constant(d - 1), d)
                })
                .collect();
            cones.push((Term { offset: (*index, ceil), rays }, sign));
            Ok(())
        },
    )?;
    let cones = cones.iter().map(|(cone, sign)| (cone, sign));
    for (powers, weight) in moments {
        lattice::specialize(n, &cones, powers, |(index, ceil), _, rays, coeffs| {
            let mut h = Polynomial::default();
            for (p, c) in ceil.iter().cloned().zip(rays) {
                h = h.add(p.scaled(&Rational::from_integer(c)))?;
            }
            let mut p = Polynomial::default();
            for c in coeffs {
                p = p.product(&h)?.add(weight.clone().scaled(&c))?;
            }
            let result = &mut out[*index].1;
            *result = std::mem::take(result).add(p)?;
            Ok(())
        })?;
    }
    Ok(())
}
