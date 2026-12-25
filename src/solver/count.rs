//! Exact discrete sums over visible coordinates, with optional parameters.
//!
//! Each method is exact, so the first one that finishes gives the sum. A race runs its methods
//! in turn under growing allowances. The rows state when a method applies, in the order tried.
//!
//! | Sum | Method | Applies to |
//! |---|---|---|
//! | [`integrate`] of a closed formula | [`fixed::total`] | A race of the next four |
//! | | [`intervals`] | Counts with hidden coordinates and few lines |
//! | | [`specialize`] | Any formula |
//! | | bounded projection | One clause without `!=` |
//! | | visible scan | Any formula, at a cost of its box |
//! | [`specialize`] | [`fixed::kernel`] | A closed clause without hidden coordinates |
//! | | [`project::sections`] | Hidden coordinates with one witness per point |
//! | | [`symbolic`] | Any formula without hidden coordinates |
//! | [`symbolic::integrate`], one clause | equality | A counted coordinate with a value |
//! | | [`products`] | Coordinates that do not interact |
//! | | [`congruences`] | Coupled congruences on three or more axes |
//! | | slices, [`brion`] | A race for three or more axes. Otherwise slices. |
//! | Slices | [`cones`] | A long period without a product of two floors |
//! | | one sum per residue | Any period |
mod brion;
mod cones;
mod congruences;
mod fixed;
mod intervals;
mod maximum;
mod partition;
mod periodic;
mod polynomial;
mod products;
mod project;
mod symbolic;
use super::{
    Affine, Atom, Clause, Formula, PROOF_CAPS, Test,
    envelope::{interval, progression},
};
use crate::name::Var;
use crate::runtime::{Limit, region, with_budget};
use crate::{Cap, Error, Int, Result};
use num_integer::Integer;
use num_traits::{One, Zero};
pub(crate) use partition::partition;
pub use polynomial::Polynomial;

/// The most lines or parameter values that a method visits in place of a symbolic proof.
const MAX_SCAN: usize = 65_536;

// Distinct values of one form, or distinct residues at one modulus,
// exclude disjoint sets. Subtract each from the same domain once.
fn holes(row: &[Atom], x: Var) -> Option<(Clause, Clause)> {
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

type Output = Vec<(Formula, Polynomial)>;

fn constant(n: Int, out: &mut Output) {
    if !n.is_zero() {
        let value = Polynomial::monomial(vec![], crate::Rational::from_integer(n));
        out.push((Formula::all([]), value));
    }
}

/// An exact way to one value, or `None` where it does not apply. Its allowance is `share` times
/// the common one.
struct Proof<'a, T> {
    share: usize,
    run: Box<dyn Fn() -> Result<Option<T>> + 'a>,
}

impl<'a, T> Proof<'a, T> {
    fn new(share: usize, run: impl Fn() -> Result<Option<T>> + 'a) -> Self {
        Self { share, run: Box::new(run) }
    }
}

/// Run the proofs in turn under growing allowances. The total work stays within a constant
/// factor of the cheapest proof, and a short first proof runs once. A proof that needs more
/// memory than the request allows ends alone, and its error stands if no other proof finishes.
fn race<T>(mut allowance: usize, mut proofs: Vec<Proof<'_, T>>) -> Result<T> {
    let mut failure = None;
    loop {
        let mut open = Vec::new();
        for proof in proofs {
            match with_budget(allowance.saturating_mul(proof.share), &proof.run) {
                Ok(Some(Some(value))) => return Ok(value),
                Ok(Some(None)) => (),
                Ok(None) => open.push(proof),
                Err(error @ Error::Limit(Limit::Workspace { .. } | Limit::Allocation)) => {
                    failure = Some(error);
                }
                Err(error) if inconclusive(&error) => failure = failure.or(Some(error)),
                Err(error) => return Err(error),
            }
        }
        proofs = open;
        allowance = match proofs.len() {
            0 => return Err(failure.unwrap_or(Error::Unsupported("sum without a method"))),
            // The last proof has no rival to save work for.
            1 => usize::MAX,
            _ => allowance.saturating_mul(8),
        };
    }
}

/// The fixed caps of a sum besides those of any proof.
const SUM_CAPS: &[Cap] = &[Cap::ConstantSize, Cap::CountingResidues, Cap::ScanRange];

/// Whether another proof may still succeed.
fn inconclusive(error: &Error) -> bool {
    matches!(error, Error::Unsupported(_)) || error.hit_cap(PROOF_CAPS) || error.hit_cap(SUM_CAPS)
}

/// Whether each variable is counted or hidden.
fn closed(f: &Formula, axes: &[Var]) -> bool {
    f.variables().all(|x| x.is_local() || axes.contains(&x))
}

/// Add the sum of the product of `powers` over the points of `f`, as guarded terms.
pub(crate) fn integrate(f: &Formula, axes: &[Var], powers: &[Var], out: &mut Output) -> Result<()> {
    if closed(f, axes) {
        constant(fixed::total(f, axes, powers)?, out);
        return Ok(());
    }
    #[cfg(icosa_diagnostics)]
    let outer = crate::projection_reference::enter();
    #[cfg(icosa_diagnostics)]
    if outer.is_some() {
        crate::projection_reference::record(|s| s.excluded += 1);
    }
    specialize(f, axes, powers, out)
}

fn specialize(f: &Formula, axes: &[Var], powers: &[Var], out: &mut Output) -> Result<()> {
    let closed = closed(f, axes);
    if !f.has_locals() {
        if closed && let Some(n) = fixed::kernel(f, axes, powers)? {
            constant(n, out);
            return Ok(());
        }
        return symbolic::integrate(f, axes, &Polynomial::weight(powers), out);
    }
    if let Some(domain) = project::residues(f) {
        return specialize(&domain, axes, powers, out);
    }
    let sections = match project::sections(f, axes)? {
        Some(sections) => sections,
        None if closed => {
            constant(fixed::slice(f, axes, powers, fixed::total)?, out);
            return Ok(());
        }
        None => project::sections(&f.defined()?, axes)?
            .ok_or(Error::Unsupported("projection without one witness per point"))?,
    };
    for section in sections {
        let start = out.len();
        specialize(&section.domain, &section.axes, powers, out)?;
        if !section.coefficient.is_one() {
            let scale = crate::Rational::from_integer(section.coefficient);
            for (_, value) in &mut out[start..] {
                *value = std::mem::take(value).scaled(&scale);
            }
        }
    }
    Ok(())
}

pub(crate) fn integer(value: &crate::Rational) -> Result<Int> {
    if !value.is_integer() {
        return Err(Error::Internal("non-integral lattice sum"));
    }
    Ok(value.to_integer())
}

/// The count of a closed formula, or the sum of one axis over it.
pub(crate) fn total(f: &Formula, axes: &[Var], sum: Option<Var>) -> Result<Int> {
    fixed::total(f, axes, sum.as_slice())
}
