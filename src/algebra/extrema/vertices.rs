//! Rational vertices as functions of the parameters. Each basis of facets
//! gives one candidate. Substituting it into every test gives its domain.
use crate::algebra::{Pieces, Set, Side, bind};
use crate::name::Var;
use crate::solver::{Atom, Formula, Test};
use crate::{Affine, Error, Int, Matrix, Rational, Result, Values, matrix::bases};
use num_integer::Integer;
use std::collections::BTreeSet;

/// One rational vertex and the parameters for which it exists.
#[derive(Clone, Debug)]
pub struct ParametricVertex {
    pub domain: Set,
    numerators: Vec<Affine>,
    denominator: Int,
}

impl ParametricVertex {
    /// The rational vertices of each space, a single conjunction of affine
    /// inequalities. Unbounded polyhedra may have vertices. No recession rays
    /// or integer hull are inferred. Use a [`crate::Request`] to limit the work.
    pub fn enumerate(set: &Set) -> Result<Vec<Self>> {
        let mut out = vec![];
        for (space, f) in &set.0 {
            let row = match f.clauses() {
                [] => continue,
                [row] => row,
                _ => return Err(Error::Unsupported("nonconvex vertices")),
            };
            let flat = |Atom(f, test): &Atom| {
                matches!(test, Test::Nonnegative | Test::Equal) && !f.variables().any(Var::is_local)
            };
            if space.parts().is_some() || !row.iter().all(flat) {
                return Err(Error::Unsupported("vertices require flat affine halfspaces"));
            }
            let n = space.arity();
            // Each test as its normal over the axes and an offset over the parameters.
            let mut halves = vec![];
            for Atom(f, _) in row {
                let (mut normal, mut offset) = (vec![], f.clone());
                for x in Side::Input.vars(n) {
                    let (a, rest) = offset.split(x);
                    normal.push(a);
                    offset = rest;
                }
                halves.push((normal, offset));
            }
            let facets: Vec<_> = halves
                .iter()
                .filter(|(normal, _)| normal.iter().any(|a| *a != Int::ZERO))
                .collect();
            let mut seen = BTreeSet::new();
            for indices in bases(facets.len(), n) {
                crate::runtime::region()?;
                let normals = Matrix::from_rows(n, indices.iter().map(|&i| &facets[i].0));
                let Some((inverse, scale)) = normals.scaled_inverse()? else { continue };
                let offsets: Vec<_> = indices.iter().map(|&i| -facets[i].1.clone()).collect();
                let mut numerators: Vec<_> =
                    inverse.rows().map(|row| Affine::combination(row, &offsets)).collect();
                let entries =
                    numerators.iter().flat_map(|f| f.iter().map(|t| t.1).chain([f.intercept()]));
                let common = entries.fold(scale.clone(), |g, c| g.gcd(c));
                for f in &mut numerators {
                    f.divide_floor(&common);
                }
                let denominator = scale / common;
                if !seen.insert((numerators.clone(), denominator.clone())) {
                    continue;
                }
                let guard = Formula::all(halves.iter().zip(row).map(|((normal, offset), atom)| {
                    let value = Affine::combination(normal, &numerators);
                    Atom(value + offset.clone() * denominator.clone(), atom.1.clone())
                }));
                if guard.sample()?.is_some() {
                    let domain = set.with_pieces(Pieces::from([(space.with_arity(0)?, guard)]));
                    out.push(Self { domain, numerators, denominator });
                }
            }
        }
        Ok(out)
    }

    /// Coordinate numerators and their positive common denominator.
    pub fn coordinates(&self) -> (&[Affine], &Int) {
        (&self.numerators, &self.denominator)
    }

    /// The vertex at one parameter binding, or `None` outside its domain.
    pub fn evaluate(&self, params: &Values) -> Result<Option<Vec<Rational>>> {
        let Some(guard) = self.domain.0.values().next() else { return Ok(None) };
        if bind(guard, params)?.sample()?.is_none() {
            return Ok(None);
        }
        let ratio = |f: &Affine| Ok(Rational::new(f.evaluate(params)?, self.denominator.clone()));
        self.numerators.iter().map(ratio).collect::<Result<_>>().map(Some)
    }
}
