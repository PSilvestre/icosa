//! Parameterize a conjunction of congruences before choosing a summation method.
use super::{Affine, Clause, Formula, Int, Polynomial, Result, Test, region};
use crate::name::Var;
use crate::solver::{Atom, MAX_PIECES};
use crate::{Matrix, runtime};
use num_traits::{One, Zero};

pub(super) struct Basis {
    pub(super) matrix: Matrix,
    offsets: Vec<Affine>,
    _workspace: runtime::Workspace,
}

// Rows generate (A x + D q, C x), with zero diagonal entries of D
// for equalities. Rows vanishing on the first m outputs generate
// all changes to C x that preserve the tests.
pub(super) fn basis(
    tests: Clause,
    axes: &[Var],
    coordinates: impl IntoIterator<Item = Affine>,
) -> Result<Option<Basis>> {
    let m = tests.len();
    let n = m + axes.len();
    let coordinates: Vec<_> = coordinates.into_iter().map(Atom::eq).collect();
    let columns = m + coordinates.len();
    let size = n.max(columns);
    if size.saturating_mul(size) > MAX_PIECES {
        return Ok(None);
    }
    runtime::expansion(n * columns)?;
    let cells = n * (2 * columns + n);
    let mut workspace = runtime::Workspace::for_model(cells)?;
    workspace.resize(cells)?;

    let mut basis = Matrix::zeros(n, columns);
    let mut offsets = vec![Affine::default(); n];
    for (j, Atom(mut f, test)) in tests.into_iter().chain(coordinates).enumerate() {
        match test {
            Test::Divisible(d, true) => basis[j][j] = d,
            Test::Equal => (),
            _ => unreachable!(),
        }
        for (i, &x) in axes.iter().enumerate() {
            if let Some(c) = f.remove(x) {
                basis[m + i][j] = c;
            }
        }
        if j < m {
            offsets[j] = f;
        }
    }
    let (matrix, _) = basis.hermite()?;
    Ok(Some(Basis { matrix, offsets, _workspace: workspace }))
}

pub(super) fn reduce(
    row: &Clause,
    axes: &[Var],
    weight: &Polynomial,
) -> Result<Option<(Formula, Polynomial)>> {
    // One- and two-dimensional sums already have direct interval and wedge methods.
    if axes.len() < 3
        || !row.iter().any(|a| {
            matches!(a.1, Test::Divisible(_, true))
                && axes.iter().filter(|&&x| a.0.contains(x)).nth(1).is_some()
        })
    {
        return Ok(None);
    }
    let (tests, mut rest): (Clause, Clause) = row.iter().cloned().partition(|a| {
        matches!(a.1, Test::Divisible(_, true)) && axes.iter().any(|&x| a.0.contains(x))
    });
    let m = tests.len();
    let coordinates = axes.iter().copied().map(Affine::variable);
    let Some(Basis { matrix: h, mut offsets, _workspace }) = basis(tests, axes, coordinates)?
    else {
        return Ok(None);
    };
    let scale = solve(&h, m, &mut offsets, &mut rest)?;
    // Column i depends only on the new coordinates through i. Substitute
    // left to right so no new coordinate is substituted a second time.
    let mut value = weight.clone();
    for (i, &x) in axes.iter().enumerate() {
        let column = m + i;
        let terms = axes[..=i].iter().enumerate().map(|(j, &v)| (v, &h[m + j][column] * &scale));
        let numerator = offsets[column].clone() + Affine::from_coefficients(Int::ZERO, terms);
        for atom in &mut rest {
            if atom.0.contains(x) {
                *atom = atom.substitute(x, &numerator, &scale);
            }
        }
        value = value.substitute(x, &numerator, &scale)?;
    }
    Ok(Some((Formula::all(rest), value)))
}

// Forward substitution with a common positive denominator. A pivot
// must divide its right-hand side for the lattice fiber to exist.
fn solve(h: &Matrix, m: usize, offsets: &mut [Affine], guards: &mut Clause) -> Result<Int> {
    let mut scale = Int::one();
    for i in 0..m {
        region()?;
        let rhs = std::mem::take(&mut offsets[i]);
        if rhs.value().is_some_and(Zero::is_zero) {
            continue;
        }
        let pivot = &h[i][i];
        scale *= pivot;
        if !scale.is_one() {
            guards.push(Atom(rhs.clone(), Test::Divisible(scale.clone(), true)));
        }
        for j in i + 1..offsets.len() {
            offsets[j] =
                std::mem::take(&mut offsets[j]) * pivot.clone() - rhs.clone() * h[i][j].clone();
        }
    }
    Ok(scale)
}
