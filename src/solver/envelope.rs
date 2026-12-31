//! Project equalities and congruences onto one coordinate.
//! Fourier-Motzkin supplies a safe interval for the remaining constraints.
use super::{Affine, Atom, Bounds, Clause, Test, check_size, substitute};
use crate::name::Var;
use crate::{Int, Result};
use num_integer::Integer;
use num_traits::{One, Signed};
use std::borrow::Cow;

pub(super) type Bound = (Affine, Int);

pub(super) fn sides(row: &[Atom], x: Var) -> (Vec<Bound>, Vec<Bound>, Vec<Atom>) {
    let (mut lo, mut hi, mut independent) = (vec![], vec![], vec![]);
    for atom in row {
        let Some((a, b)) = atom.0.split_term(x) else {
            independent.push(atom.clone());
            continue;
        };
        if !matches!(atom.1, Test::Equal | Test::Nonnegative) {
            continue;
        }
        let bound = (b * -a.signum(), a.abs());
        if a.is_positive() || atom.1 == Test::Equal {
            lo.push(bound.clone());
        }
        if a.is_negative() || atom.1 == Test::Equal {
            hi.push(bound);
        }
    }
    (lo, hi, independent)
}

// Fourier-Motzkin is exact on integers if one endpoint is integral,
// or the gap covers every rounding residue. The second case includes
// the defining pair of a floor division with a large denominator.
pub(super) fn eliminate(row: &[Atom], x: Var, exact: bool) -> Result<Option<Vec<Atom>>> {
    if exact && row.iter().any(|a| a.0.contains(x) && a.1 != Test::Nonnegative) {
        return Ok(None);
    }
    let (lo, hi, mut next) = sides(row, x);
    check_size(lo.len(), hi.len())?;
    for (l, d) in lo {
        for (h, e) in &hi {
            let gap = h.clone() * d.clone() - l.clone() * e.clone();
            if exact && !d.is_one() && !e.is_one() {
                // The gap may depend on parameters. An existing inequality
                // can certify enough room to round the lower endpoint up.
                let mut room = Atom::ge(gap.clone() - Affine::constant((&d - 1) * e));
                room.normalize();
                if room.0.value().is_none_or(Signed::is_negative)
                    && !super::implies(&next, std::slice::from_ref(&room))
                {
                    return Ok(None);
                }
            }
            next.push(Atom::ge(gap));
        }
    }
    Ok(Some(next))
}

// Generalized CRT. Substitute x = start + step*t and solve for t.
// If divisibility depends on a prefix value, keep the weaker stride and
// let the leaf guard decide. On fixed fibers the result is exact.
pub(super) fn progression(row: &[Atom], x: Var) -> Option<Bound> {
    let (mut start, mut step) = (Affine::default(), Int::one());
    for Atom(expr, test) in row {
        let Test::Divisible(d, true) = test else { continue };
        let Some((a, b)) = expr.split_term(x) else { continue };
        let eg = (&a * &step).extended_gcd(d);
        let mut rhs = -(b + start.clone() * a);
        if let Some(n) = rhs.value()
            && !n.is_multiple_of(&eg.gcd)
        {
            return None;
        }
        if !rhs.intercept().is_multiple_of(&eg.gcd)
            || rhs.iter().any(|(_, c)| !c.is_multiple_of(&eg.gcd))
        {
            continue;
        }
        rhs.divide_floor(&eg.gcd);
        start = start + rhs * (&step * eg.x);
        step *= d / eg.gcd;
        start.reduce_mod(&step, false);
    }
    Some((start, step))
}

// A normalized univariate conjunction without exclusions is an interval
// on one lattice. All its nonzero bound coefficients are already ±1.
pub(super) fn interval(row: &[Atom], x: Var) -> Option<(Int, Int, Bounds)> {
    let (start, step) = progression(row, x)?;
    let start = start.into_linear().0;
    let (lo, hi, _) = sides(row, x);
    let ends = |side: Vec<Bound>| side.into_iter().map(|(f, _)| f.into_linear().0);
    let min = ends(lo).max().map(|n| &n + (&start - &n).mod_floor(&step));
    let max = ends(hi).min().map(|n| &n - (&n - &start).mod_floor(&step));
    if min.as_ref().zip(max.as_ref()).is_some_and(|(l, h)| l > h) {
        return None;
    }
    Some((start, step, Bounds { min, max }))
}

// Substitute x = start + step*t before exact elimination, reusing x for t.
// Keep every predicate, including congruences skipped by progression.
pub(super) fn rescale(row: &Clause, x: Var) -> Option<(Cow<'_, Clause>, Option<Affine>)> {
    let (start, step) = progression(row, x)?;
    if step.is_one() {
        return Some((Cow::Borrowed(row), None));
    }
    let expr = start + Affine::variable(x) * step;
    Some((Cow::Owned(substitute(row, x, &expr)?), Some(expr)))
}
