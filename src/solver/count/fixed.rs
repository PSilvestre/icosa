//! Sums over a closed formula, where each variable is counted or hidden.
use super::{Affine, Atom, Clause, Error, Formula, Int, LimitReason, MAX_SCAN, Result, Test};
use super::{Output, Proof, holes, intervals, project, race, specialize};
use crate::name::{Values, Var};
use crate::runtime::region;
use crate::solver::envelope::{interval, progression};
use num_integer::Integer;
use num_traits::{One, ToPrimitive, Zero};

type Sum = fn(&Formula, &[Var], &[Var]) -> Result<Int>;

/// The sum of the product of `powers` over the points of a closed formula.
pub(super) fn total(f: &Formula, axes: &[Var], powers: &[Var]) -> Result<Int> {
    #[cfg(icosa_diagnostics)]
    let outer = crate::projection_reference::enter();
    #[cfg(icosa_diagnostics)]
    if outer.is_some()
        && let Some(n) = forced(f, axes, powers)?
    {
        return Ok(n);
    }
    let domain = project::residues(f);
    let f = domain.as_ref().unwrap_or(f);
    let lines = || {
        let applies = powers.is_empty() && f.has_locals();
        if applies { intervals::count(f, axes) } else { Ok(None) }
    };
    let sections = || -> Result<_> {
        let mut terms = Vec::new();
        specialize(f, axes, powers, &mut terms)?;
        value(&terms).map(Some)
    };
    let lift = || match Lift::new(f, axes, powers) {
        Some(lift) => lift.integrate(axes.len()),
        None => Ok(None),
    };
    let points = || scan(f, axes, powers).map(Some);
    race(
        8192,
        vec![
            Proof::new(2, lines),
            Proof::new(2, sections),
            Proof::new(1, lift),
            Proof::new(1, points),
        ],
    )
}

// A closed formula leaves no variable to the guards, so each guard here holds.
fn value(terms: &Output) -> Result<Int> {
    let values = terms.iter().map(|(_, p)| p.evaluate(&Values::new()));
    super::integer(&values.sum::<Result<crate::Rational>>()?)
}

/// The bounded projection that a trial forces on its outermost sum.
#[cfg(icosa_diagnostics)]
fn forced(f: &Formula, axes: &[Var], powers: &[Var]) -> Result<Option<Int>> {
    match Lift::new(f, axes, powers) {
        Some(lift) => lift.integrate(axes.len()),
        None if f.0.is_empty() => Ok(Some(Int::ZERO)),
        None => {
            crate::projection_reference::record(|s| s.excluded += 1);
            Ok(None)
        }
    }
}

/// A closed conjunction as an integral lift of its image, and the output
/// position of each power. Splitting disequalities would overlap images.
struct Lift<'a> {
    clause: &'a Clause,
    vars: Vec<Var>,
    moment: Vec<usize>,
}

impl<'a> Lift<'a> {
    fn new(f: &'a Formula, axes: &[Var], powers: &[Var]) -> Option<Self> {
        let [clause] = f.0.as_slice() else { return None };
        if clause.iter().any(|a| a.1 == Test::Unequal) {
            return None;
        }
        let vars: Vec<_> = axes.iter().copied().chain(crate::solver::locals(clause)).collect();
        let moment = powers.iter().map(|x| axes.iter().position(|v| v == x)).collect::<Option<_>>();
        f.variables().all(|v| vars.contains(&v)).then_some(Self { clause, vars, moment: moment? })
    }

    /// The moment by bounded projection, or `None` for an unbounded or oversized lift.
    /// Congruences become quotient coordinates.
    fn integrate(&self, outputs: usize) -> Result<Option<Int>> {
        let Self { clause, vars, moment } = self;
        let congruences = clause.iter().filter(|a| matches!(a.1, Test::Divisible(..))).count();
        let dim = vars.len() + congruences;
        let cells = (dim + 1).saturating_mul(2 * clause.len() + outputs);
        if cells > crate::solver::MAX_PIECES {
            return Ok(None);
        }
        crate::runtime::expansion(cells)?;
        let p = crate::solver::lower(clause, vars)?.pop().expect("single conjunction");
        let mut map = crate::Matrix::zeros(outputs, p.dimension() + 1);
        for i in 0..outputs {
            map[i][i] = Int::one();
        }
        let value = crate::polyhedron::projected_moment(&p, &map, moment)?;
        #[cfg(icosa_diagnostics)]
        crate::projection_reference::record(|s| {
            *(if value.is_some() { &mut s.bounded } else { &mut s.unbounded }) += 1;
        });
        Ok(value)
    }
}

// Enumerate the visible points, with closed forms once no coordinate is hidden.
fn scan(f: &Formula, axes: &[Var], powers: &[Var]) -> Result<Int> {
    if !f.has_locals()
        && let Some(n) = kernel(f, axes, powers)?
    {
        return Ok(n);
    }
    slice(f, axes, powers, scan)
}

/// Sum over the values of the first axis, with `inner` for the other axes. A projected local
/// may have several witnesses. Slice visible coordinates only and ask feasibility at the leaf
/// so witnesses never add multiplicity.
pub(super) fn slice(f: &Formula, axes: &[Var], powers: &[Var], inner: Sum) -> Result<Int> {
    region()?;
    let Some((&x, rest)) = axes.split_first() else {
        return Ok(Int::from(f.sample()?.is_some()));
    };
    let projected = f.clone().project(rest.iter().copied())?;
    let Some(bounds) = projected.image_bounds(&Affine::variable(x))? else {
        return Ok(Int::zero());
    };
    let (Some(lo), Some(hi)) = (bounds.min, bounds.max) else { return Err(Error::Unbounded) };
    let step = projected.stride(x);
    let size = ((hi - &lo) / &step + Int::one()).to_usize();
    let size = size.ok_or(Error::Limit(LimitReason::ScanRange))?;
    // Reject a scan beyond the allowance before starting it.
    crate::runtime::charge_many(crate::Work::Region, size)?;
    let others: Vec<_> = powers.iter().copied().filter(|&y| y != x).collect();
    let mut result = Int::zero();
    for i in 0..size {
        let v = &lo + &step * i;
        let fixed = f.substitute(x, &Affine::constant(v.clone()));
        let weight: Int = powers.iter().filter(|&&y| y == x).map(|_| &v).product();
        result += inner(&fixed, rest, &others)? * weight;
    }
    Ok(result)
}

impl Formula {
    /// The count and the sum of `x` in a clause on `x` alone.
    pub(super) fn univariate(row: &Clause, x: Var) -> Result<(Int, Int)> {
        region()?;
        if let Some((mut rest, holes)) = holes(row, x) {
            let mut total = Self::univariate(&rest, x)?;
            for hole in holes {
                rest.push(hole);
                let (count, sum) = Self::univariate(&rest, x)?;
                rest.pop();
                total.0 -= count;
                total.1 -= sum;
            }
            return Ok(total);
        }
        let Some((_, step, bounds)) = interval(row, x) else { return Ok((Int::ZERO, Int::ZERO)) };
        let (Some(first), Some(last)) = (bounds.min, bounds.max) else {
            return Err(Error::Unbounded);
        };
        let count = (&last - &first) / step + Int::one();
        let sum = (&first + &last) * &count / 2;
        Ok((count, sum))
    }

    pub(crate) fn stride(&self, x: Var) -> Int {
        if let [row] = self.0.as_slice()
            && let Some((start, step)) = progression(row, x)
        {
            // A local may change the residue. All differences are still
            // multiples of the gcd of its coefficients and the period.
            return start.iter().fold(step, |d, (_, a)| d.gcd(a));
        }
        Int::one()
    }
}

// For a short axis, scan the progression and sum whole intervals on
// the other axis. Ignore coupled bounds only when choosing the scan.
// The full row is checked at every slice.
pub(super) fn short_range(row: &Clause, x: Var) -> Option<(usize, Int, Int)> {
    let bounds: Clause =
        row.iter().filter(|a| a.0.terms().len() == 1 && a.0.contains(x)).cloned().collect();
    let (_, step, b) = interval(&bounds, x)?;
    let (lo, hi) = b.min.zip(b.max)?;
    let len = ((hi - &lo) / &step + Int::one()).to_usize()?;
    (len <= row.len().saturating_mul(row.len()).min(MAX_SCAN)).then_some((len, lo, step))
}

fn scan_plane(row: &Clause, axes: [Var; 2], sum: Option<Var>) -> Result<Option<Int>> {
    if row.iter().any(|a| matches!(a.1, Test::Unequal | Test::Divisible(_, false))) {
        return Ok(None);
    }
    let plan =
        axes.iter().enumerate().filter_map(|(i, &x)| short_range(row, x).map(|r| (r, i))).min();
    let Some(((len, lo, step), i)) = plan else { return Ok(None) };
    let (x, y) = (axes[i], axes[1 - i]);
    let mut result = Int::zero();
    for k in 0..len {
        let v = &lo + &step * k;
        let Some(line) = crate::solver::substitute(row, x, &Affine::constant(v.clone())) else {
            region()?;
            continue;
        };
        let (count, moment) = Formula::univariate(&line, y)?;
        result += match sum {
            None => count,
            Some(coord) if coord == x => count * v,
            Some(_) => moment,
        };
    }
    Ok(Some(result))
}

/// The sum over a closed clause without hidden coordinates, if its tests are independent or
/// it is a plane with a short axis. Without coupled constraints it is a product over the axes.
pub(super) fn kernel(f: &Formula, axes: &[Var], powers: &[Var]) -> Result<Option<Int>> {
    let ([row], [] | [_]) = (f.0.as_slice(), powers) else { return Ok(None) };
    let sum = powers.first().copied();
    if row.iter().any(|a| a.0.terms().len() != 1) {
        let &[a, b] = axes else { return Ok(None) };
        return scan_plane(row, [a, b], sum);
    }
    region()?;
    if f.sample()?.is_none() {
        return Ok(Some(Int::zero()));
    }
    let mut value = Int::one();
    for &axis in axes {
        let atoms = row.iter().filter(|a: &&Atom| a.0.contains(axis)).cloned().collect();
        let (n, s) = Formula::univariate(&atoms, axis)?;
        value *= if sum == Some(axis) { s } else { n };
    }
    Ok(Some(value))
}
