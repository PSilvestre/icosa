//! Reduce a polynomial maximum to lower-dimensional integer faces.
//! For a fixed assignment of the other parameters a quadratic attains
//! its maximum at an endpoint or next to its stationary point.
use super::super::{
    Affine, Clause, Error, Formula, Int, Polynomial, Result, Test,
    polynomial::{Factor, reduced},
    region,
};
use crate::name::{Assignment, Var};
use crate::solver::{Atom, envelope::sides};
use num_traits::{One, Signed, Zero};

// Each candidate denotes the floor of a rational affine function.
fn ceil((f, d): Factor) -> Factor {
    (f + Affine::constant(&d - 1), d)
}

impl Polynomial {
    // A positive monomial with a bounded factor sum has an upper bound
    // attained only at balanced integers. Require an actual witness.
    pub(super) fn balanced(&self, guard: &Formula, minimum: &Assignment) -> Result<Option<Int>> {
        let mut terms = self.terms();
        let Some((coefficient, factors)) = terms.next() else { return Ok(None) };
        if terms.next().is_some()
            || !coefficient.is_positive()
            || minimum.values().any(Signed::is_negative)
        {
            return Ok(None);
        }
        let sum = factors.iter().fold(Affine::default(), |v, (f, _)| v + f.clone());
        let Some(max) = guard.linear_bounds(&sum)?.and_then(|b| b.max) else { return Ok(None) };
        let lo = Affine::constant(&max / factors.len());
        let mut constraints = vec![Atom::eq(sum - Affine::constant(max))];
        for (f, _) in factors {
            let diff = f.clone() - lo.clone();
            constraints.extend([Atom::ge(diff.clone()), Atom::ge(Affine::constant(1) - diff)]);
        }
        let Some(values) = guard.and(&Formula::all(constraints))?.sample()? else {
            return Ok(None);
        };
        Ok(Some(self.evaluate_at(&values)?.to_integer()))
    }

    // Write a positive multiple of P as a*x² + b*x + c. Terms independent
    // of x are unrestricted. A non-affine b still permits endpoint tests.
    fn quadratic(&self, x: Var) -> Option<(Int, Option<Affine>)> {
        let scale = self.coefficient_scale();
        let mut leading = Int::zero();
        let mut slope = Some(Affine::default());
        for (c, terms) in self.terms() {
            let power = terms.iter().filter(|(f, _)| f.contains(x)).count();
            let coefficient = (c * &scale).to_integer();
            match power {
                0 => (),
                1 if terms.len() <= 2 => {
                    let other = terms
                        .iter()
                        .find(|(f, _)| !f.contains(x))
                        .map_or_else(|| Affine::constant(1), |(f, _)| f.clone());
                    slope = slope.map(|s| s + other * coefficient);
                }
                1 => slope = None,
                2 if terms.len() == 2 => leading = coefficient,
                _ => return None,
            }
        }
        Some((leading, slope))
    }

    // Certify a global integer peak without enumerating the denominator
    // of a stationary point. For any integer displacement h, bound each
    // cross term by 2|hi hj| <= hi² + hj² and use |hi| <= hi².
    pub(super) fn peak(
        &self,
        guard: &Formula,
        axes: &std::collections::BTreeSet<Var>,
    ) -> Result<Option<Int>> {
        let mut conditions = vec![];
        for &x in axes {
            let Some((a, Some(b))) = self.quadratic(x) else { return Ok(None) };
            let cross: Int = b.iter().map(|(_, c)| c.abs()).sum();
            let margin: Int = -&a * 2 - cross;
            if margin.is_negative() {
                return Ok(None);
            }
            let grad = Affine::variable(x) * (a * 2) + b;
            let limit = Affine::constant(margin / 2);
            conditions.extend([Atom::ge(limit.clone() + grad.clone()), Atom::ge(limit - grad)]);
        }
        let Some(mut point) = guard.and(&Formula::all(conditions))?.sample()? else {
            return Ok(None);
        };
        for &x in axes {
            point.entry(x).or_default();
        }
        Ok(Some(self.evaluate_at(&point)?.to_integer()))
    }

    pub(super) fn candidates(&self, row: &Clause, x: Var) -> Result<Vec<Factor>> {
        if row.iter().any(|a| a.0.contains(x) && !matches!(a.1, Test::Nonnegative | Test::Equal)) {
            return Ok(vec![]);
        }
        let Some((leading, slope)) = self.quadratic(x) else { return Ok(vec![]) };
        let (lo, hi, _) = sides(row, x);
        let mut candidates = Vec::new();
        if leading.is_negative() {
            let Some(slope) = slope else { return Ok(vec![]) };
            let center: Factor = (slope, -leading * 2);
            let upper = ceil(center.clone());
            candidates.push(reduced(upper.0, &upper.1));
            candidates.push(reduced(center.0, &center.1));
        } else if lo.is_empty() || hi.is_empty() {
            if leading.is_positive() {
                return Err(Error::Unbounded);
            }
            let Some(slope) = slope else { return Ok(vec![]) };
            let guard = Formula(vec![row.clone()]);
            for (open, growth) in [(lo.is_empty(), -slope.clone()), (hi.is_empty(), slope)] {
                let growing = Formula::all([Atom::ge(growth - Affine::constant(1))]);
                if open && guard.and(&growing)?.sample()?.is_some() {
                    return Err(Error::Unbounded);
                }
            }
        }
        candidates.extend(lo.into_iter().map(ceil));
        candidates.extend(hi);
        candidates.sort_unstable();
        candidates.dedup();
        Ok(candidates)
    }

    // Each feasible residue gives an affine equality d*x=f. Keep its
    // divisibility test on the reduced domain and divide exactly.
    pub(super) fn on_face(
        &self,
        row: &Clause,
        x: Var,
        f: &Affine,
        d: &Int,
    ) -> Result<Option<(Self, Formula)>> {
        region()?;
        let equality = Atom(f.clone(), Test::Divisible(d.clone(), true));
        let domain = Formula::all(row.iter().map(|a| a.substitute(x, f, d)).chain([equality]));
        if domain.sample()?.is_none() {
            return Ok(None);
        }
        let mut scaled = self.clone();
        if !d.is_one() {
            scaled = Self::default();
            for (c, terms) in self.terms() {
                let coeff =
                    terms.iter().filter(|(f, _)| f.contains(x)).fold(c.clone(), |v, _| v / d);
                scaled.insert(terms.to_vec(), coeff);
            }
        }
        Ok(Some((scaled.replace(x, f)?, domain)))
    }
}
