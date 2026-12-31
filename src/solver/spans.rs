//! The values of one coordinate as intervals on lattices.
use super::envelope::{Bound, eliminate, progression, sides};
use super::{Atom, Clause, Formula, Test, simplify, solve_equality};
use crate::Result;
use crate::name::Var;
use num_traits::One;
use std::borrow::Cow;
use std::collections::BTreeMap;

/// From this many tests on, an elimination also drops the tests that the others prove. Without
/// that, each elimination can square their number.
const CROWDED: usize = 32;

/// Values of an axis: `max(ceil(lower)) <= x <= min(floor(upper))` on the lattice `residue`,
/// a start and a step, where the axis does not occur in `rest`.
pub(crate) struct Span {
    pub(crate) lower: Vec<Bound>,
    pub(crate) upper: Vec<Bound>,
    pub(crate) residue: Bound,
    pub(crate) rest: Clause,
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
                if row.len() > CROWDED {
                    let Some(needed) = Self::all([]).prune(&row, &BTreeMap::new())? else {
                        continue 'piece;
                    };
                    row = needed;
                }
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
