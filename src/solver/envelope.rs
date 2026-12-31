//! Project equalities and congruences onto one coordinate.
//! Fourier-Motzkin supplies a safe interval for the remaining constraints.
use super::{
    Affine, Atom, Bounds, Clause, Formula, Test, check_size, simplify, solve_equality, substitute,
};
use crate::name::Var;
use crate::{Int, Result};
use num_integer::Integer;
use num_traits::{One, Signed};
use std::borrow::Cow;

type Bound = (Affine, Int);

/// Values of an axis: `max(ceil(lower)) <= x <= min(floor(upper))` on the lattice `residue`,
/// a start and a step, where the axis does not occur in `rest`.
pub(crate) struct Span {
    pub(crate) lower: Vec<Bound>,
    pub(crate) upper: Vec<Bound>,
    pub(crate) residue: Bound,
    pub(crate) rest: Clause,
}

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

/// `row` with an equality in place of each two opposite bounds that leave one value.
fn tightened(row: &Clause, x: Var) -> Cow<'_, Clause> {
    let is_bound = |a: &&Atom| a.1 == Test::Nonnegative && a.0.contains(x);
    let opposite = |a: &Atom| {
        let closes =
            |b: &Atom| b.0.cmp_opposite(&a.0).is_eq() && *b.0.intercept() == -a.0.intercept();
        row.iter().any(|b| b.1 == a.1 && closes(b))
    };
    let equal: Vec<&Atom> = row.iter().filter(is_bound).filter(|a| opposite(a)).collect();
    if equal.is_empty() {
        return Cow::Borrowed(row);
    }
    let atoms =
        row.iter().map(|a| if equal.contains(&a) { Atom::eq(a.0.clone()) } else { a.clone() });
    Cow::Owned(atoms.collect())
}

fn project(row: &Clause, x: Var) -> Result<Option<Vec<Atom>>> {
    let row = &*tightened(row, x);
    if row.iter().any(|a| a.1 == Test::Equal && a.0.contains(x)) {
        return Ok(solve_equality(row, x)?.map(|(row, ..)| row));
    }
    Ok(eliminate(row, x, false)?.and_then(simplify))
}

/// The bound of a span that holds exactly one point with divisor one, if possible one that
/// reads a `preferred` variable.
fn point<'b>(lo: &'b [Bound], hi: &[Bound], preferred: impl Fn(Var) -> bool) -> Option<&'b Bound> {
    let unit = |b: &&Bound| b.1.is_one() && hi.contains(b);
    let first = |b: &&Bound| b.0.variables().any(&preferred);
    lo.iter().filter(unit).find(first).or_else(|| lo.iter().find(unit))
}

impl Formula {
    /// Spans that cover the values of `axis` in each clause, for all values of the `inner`
    /// variables. A side without a bound is empty.
    pub(crate) fn spans(&self, axis: Var, inner: &[Var]) -> Result<Vec<Span>> {
        let mut pieces = Vec::new();
        'piece: for clause in self.clauses() {
            let mut row = clause.clone();
            for x in inner.iter().copied().chain(super::locals(clause)) {
                let Some(reduced) = project(&row, x)? else { continue 'piece };
                row = reduced;
            }
            if let Some(residue) = progression(&row, axis) {
                let (lower, upper, rest) = sides(&row, axis);
                pieces.push(Span { lower, upper, residue, rest });
            }
        }
        Ok(pieces)
    }

    /// [`Self::spans`] for a scan, whose leaf checks the exact conditions. Without inner variables
    /// a single point has one bound, which reads a `preferred` variable if one of its equal bounds
    /// does.
    pub(crate) fn envelope(
        &self,
        axis: Var,
        inner: &[Var],
        preferred: impl Fn(Var) -> bool,
    ) -> Result<Vec<Span>> {
        let mut spans = self.spans(axis, inner)?;
        if inner.is_empty() {
            for Span { lower, upper, .. } in &mut spans {
                if let Some(v) = point(lower, upper, &preferred).cloned() {
                    *lower = vec![v.clone()];
                    *upper = vec![v];
                }
            }
        }
        Ok(spans)
    }
}
