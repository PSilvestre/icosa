//! Exact discrete sums over visible coordinates, with optional parameters.
mod brion;
mod cones;
mod critical;
mod intervals;
mod maximum;
mod partition;
mod polynomial;
mod products;
mod project;
mod quasi;
mod section;
mod symbolic;
use super::{
    Affine, Atom, Clause, Formula, Test,
    envelope::{interval, progression},
};
use crate::name::{Values, Var};
use crate::runtime::{region, with_budget};
use crate::{Error, Int, LimitReason, Result};
use num_integer::Integer;
use num_traits::{One, ToPrimitive, Zero};
pub(crate) use partition::partition;
pub use polynomial::Polynomial;

type Total = (Int, Int);

/// The most points that a scan visits in place of a symbolic proof.
const MAX_SCAN: usize = 65_536;

// Distinct values of one form, or distinct residues at one modulus,
// exclude disjoint sets. Subtract each from the same domain once.
fn exclusions(row: &[Atom], x: Var) -> Option<(Clause, Clause)> {
    let Atom(base, test) = row
        .iter()
        .find(|a| matches!(a.1, Test::Unequal | Test::Divisible(_, false)) && a.0.contains(x))?;
    let mut seen = std::collections::BTreeSet::new();
    let mut rest = Vec::new();
    let mut holes = Vec::new();
    for atom in row {
        if atom.1 != *test || atom.0.terms() != base.terms() {
            rest.push(atom.clone());
            continue;
        }
        let value = atom.0.intercept();
        let key = match test {
            Test::Divisible(d, _) => value.mod_floor(d),
            _ => value.clone(),
        };
        if seen.insert(key) {
            holes.push(atom.clone().negate());
        }
    }
    Some((rest, holes))
}

impl Formula {
    fn univariate(row: &Clause, x: Var) -> Result<Total> {
        region()?;
        if let Some((mut rest, holes)) = exclusions(row, x) {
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
        let Some((_, step, bounds)) = interval(row, x) else { return Ok(Total::default()) };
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

type Output = Vec<(Formula, Polynomial)>;

fn constant(n: Int, out: &mut Output) {
    if !n.is_zero() {
        let value = Polynomial::monomial(vec![], crate::Rational::from_integer(n));
        out.push((Formula::all([]), value));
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
        let vars: Vec<_> = axes.iter().copied().chain(super::locals(clause)).collect();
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
        if cells > super::MAX_PIECES {
            return Ok(None);
        }
        crate::runtime::expansion(cells)?;
        let p = super::lower(clause, vars)?.pop().expect("single conjunction");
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

// Fixed counts, moments and relation weights all sum a coordinate product.
// The fixed kernels can finish a scalar sum before symbolic elimination.
pub(crate) fn integrate(f: &Formula, axes: &[Var], powers: &[Var], out: &mut Output) -> Result<()> {
    let lift = Lift::new(f, axes, powers);
    #[cfg(icosa_diagnostics)]
    let outer = crate::projection_reference::enter();
    #[cfg(icosa_diagnostics)]
    if outer.is_some() {
        let value = match &lift {
            Some(lift) => lift.integrate(axes.len())?,
            None if f.0.is_empty() => Some(Int::ZERO),
            None => {
                crate::projection_reference::record(|s| s.excluded += 1);
                None
            }
        };
        if let Some(n) = value {
            constant(n, out);
            return Ok(());
        }
    }
    let Some(lift) = lift.filter(|_| f.has_locals()) else {
        return specialize(f, axes, powers, out);
    };
    // Alternate two proofs with growing allowances. The total work stays within
    // a constant factor of the cheaper proof, and a short direct sum runs once.
    let mut failure = None;
    let mut allowance = 16_384usize;
    loop {
        if failure.is_none() {
            let mut sum = Vec::new();
            match with_budget(allowance, || specialize(f, axes, powers, &mut sum)) {
                Ok(Some(())) => {
                    out.append(&mut sum);
                    return Ok(());
                }
                Ok(None) => (),
                Err(error) if inconclusive(&error) => failure = Some(error),
                Err(error) => return Err(error),
            }
        }
        match with_budget(allowance / 2, || lift.integrate(axes.len())) {
            Ok(Some(Some(n))) => {
                constant(n, out);
                return Ok(());
            }
            Ok(None) => allowance = allowance.saturating_mul(8),
            Err(error) if !inconclusive(&error) => return Err(error),
            _ => return failure.map_or_else(|| specialize(f, axes, powers, out), Err),
        }
    }
}

/// Whether another proof may still succeed.
fn inconclusive(error: &Error) -> bool {
    match error {
        Error::Unsupported(_) => true,
        Error::Limit(reason) => !reason.is_request_resource(),
        _ => false,
    }
}

fn specialize(f: &Formula, axes: &[Var], powers: &[Var], out: &mut Output) -> Result<()> {
    let scalar = powers.len() <= 1 && !f.variables().any(|x| matches!(x, Var::Parameter(_)));
    let sum = powers.first().copied();
    if f.has_locals() {
        if let Some(domain) = project::residues(f) {
            return integrate(&domain, axes, powers, out);
        }
        if scalar
            && sum.is_none()
            && let Some(n) = intervals::count(f, axes)?
        {
            constant(n, out);
            return Ok(());
        }
        let sections = match project::sections(f, axes)? {
            Some(sections) => sections,
            None if scalar => {
                constant(slice(f, axes, sum)?, out);
                return Ok(());
            }
            None => project::sections(&f.defined()?, axes)?
                .ok_or_else(|| crate::invalid("undefined counting witness"))?,
        };
        for section in sections {
            let start = out.len();
            integrate(&section.domain, &section.axes, powers, out)?;
            if !section.coefficient.is_one() {
                let scale = crate::Rational::from_integer(section.coefficient);
                for (_, value) in &mut out[start..] {
                    *value = std::mem::take(value).scaled(&scale);
                }
            }
        }
        return Ok(());
    }
    if scalar && let Some(value) = fixed(f, axes, sum)? {
        constant(value, out);
        return Ok(());
    }
    symbolic::integrate(f, axes, &Polynomial::weight(powers), out)
}

// For a short axis, scan the progression and sum whole intervals on
// the other axis. Ignore coupled bounds only when choosing the scan.
// The full row is checked at every slice.
fn short_range(row: &Clause, x: Var) -> Option<(usize, Int, Int)> {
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
        let slice = super::simplify(
            row.iter()
                .map(|a| {
                    let mut atom = a.clone();
                    if let Some(scale) = atom.0.remove(x) {
                        atom.0.shift(scale * &v);
                    }
                    atom
                })
                .collect(),
        );
        let Some(slice) = slice else {
            region()?;
            continue;
        };
        let (count, moment) = Formula::univariate(&slice, y)?;
        result += match sum {
            None => count,
            Some(coord) if coord == x => count * v,
            Some(_) => moment,
        };
    }
    Ok(Some(result))
}

// Without coupled constraints the sum is a product over the axes.
fn fixed(f: &Formula, axes: &[Var], sum: Option<Var>) -> Result<Option<Int>> {
    let [row] = f.0.as_slice() else { return Ok(None) };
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
        let atoms = row.iter().filter(|a| a.0.contains(axis)).cloned().collect();
        let (n, s) = Formula::univariate(&atoms, axis)?;
        value *= if sum == Some(axis) { s } else { n };
    }
    Ok(Some(value))
}

pub(crate) fn integer(value: &crate::Rational) -> Result<Int> {
    if !value.is_integer() {
        return Err(crate::invalid("non-integral lattice sum"));
    }
    Ok(value.to_integer())
}

pub(crate) fn total(f: &Formula, axes: &[Var], sum: Option<Var>) -> Result<Int> {
    let mut terms = Vec::new();
    integrate(f, axes, sum.as_slice(), &mut terms)?;
    let values = terms.iter().map(|(_, p)| p.evaluate(&Values::new()));
    integer(&values.sum::<Result<crate::Rational>>()?)
}

// The fallback for a fixed sum when no proof selects one witness per point.
// A projected local may have several witnesses. Slice visible coordinates
// only and ask feasibility at the leaf so witnesses never add multiplicity.
fn slice(f: &Formula, axes: &[Var], sum: Option<Var>) -> Result<Int> {
    region()?;
    let Some((&x, inner)) = axes.split_first() else {
        return Ok(Int::from(f.sample()?.is_some()));
    };
    let projected = f.clone().project(inner.iter().copied())?;
    let Some(bounds) = projected.image_bounds(&Affine::variable(x))? else {
        return Ok(Int::zero());
    };
    let (Some(lo), Some(hi)) = (bounds.min, bounds.max) else { return Err(Error::Unbounded) };
    let step = projected.stride(x);
    let size = ((hi - &lo) / &step + Int::one()).to_usize();
    let size = size.ok_or(Error::Limit(LimitReason::ScanRange))?;
    // Reject a scan beyond the allowance before starting it.
    crate::runtime::charge_many(crate::Work::Region, size)?;
    let mut result = Int::zero();
    for i in 0..size {
        let v = &lo + &step * i;
        let fixed = f.substitute(x, &Affine::constant(v.clone()));
        if sum == Some(x) {
            result += v * total(&fixed, inner, None)?;
        } else {
            result += total(&fixed, inner, sum)?;
        }
    }
    Ok(result)
}
