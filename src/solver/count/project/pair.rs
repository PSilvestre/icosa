//! Select one lattice point in each triangular fiber.
use super::super::congruences;
use super::{Affine, Atom, Clause, Formula, Result, Var, region};
use crate::Int;
use crate::solver::Test;
use num_integer::Integer;
use num_traits::{Signed, Zero};

// For three nonnegative affine forms, the signed minors give a linear
// combination independent of both locals. Equal signs mean a triangle.
// Use the two slacks with the smallest lattice index as coordinates.
pub(super) fn select(row: &Clause, x: Var, y: Var) -> Result<Option<Formula>> {
    let mut bounds = Vec::new();
    let mut tests = Clause::new();
    for atom in row {
        match atom.1 {
            Test::Nonnegative => bounds.push(&atom.0),
            Test::Divisible(_, true) => tests.push(atom.clone()),
            _ => return Ok(None),
        }
    }
    let &[first, second, third] = bounds.as_slice() else { return Ok(None) };
    let coeff = |f: &Affine, axis| f.coefficient(axis).cloned().unwrap_or_default();
    let det = |f, g| coeff(f, x) * coeff(g, y) - coeff(f, y) * coeff(g, x);
    let mut edges =
        [(det(second, third), first), (det(third, first), second), (det(first, second), third)];
    let sign = edges[0].0.signum();
    if sign.is_zero() || edges.iter().any(|(cost, _)| cost.signum() != sign) {
        return Ok(None);
    }
    edges.sort_by_key(|(cost, _)| cost.abs());
    let [_, (cx, left), (cy, right)] = edges;
    let m = tests.len();
    let Some(basis) = congruences::basis(tests, &[x, y], [left.clone(), right.clone()])? else {
        return Ok(None);
    };
    let h = &basis.matrix;
    let width = h[m][m].clone();
    let period = &h[m + 1][m + 1];
    let drop_y = (-&h[m][m + 1]).mod_floor(period);
    let (width, height, dx, dy) = staircase(&cx.abs(), &cy.abs(), width, drop_y, period)?;
    let below = |f: &Affine, n: &Int| Atom::ge(Affine::constant(n - 1) - f.clone());
    let mut domain = Formula::default();
    let mut rectangle = |bounds: Vec<Atom>| {
        let mut part = row.clone();
        part.extend(bounds);
        domain.push_clause(part);
    };
    if dx == width || dy == height {
        rectangle(vec![below(left, &width), below(right, &height)]);
    } else {
        rectangle(vec![below(left, &dx), below(right, &height)]);
        rectangle(vec![
            Atom::ge(left.clone() - Affine::constant(dx)),
            below(left, &width),
            below(right, &dy),
        ]);
    }
    Ok(Some(domain))
}

// Maintain a basis U=(width,-s), D=(dx,dy) of slack moves.
// Stop when subtracting U improves (cost_x*X + cost_y*Y, X)
// lexicographically. D-U still strictly reduces cost. These two moves
// and D cut off the right edge, top edge and upper right corner.
// The remaining area is det(U,D), one point per lattice coset.
fn staircase(
    cost_x: &Int,
    cost_y: &Int,
    mut width: Int,
    mut s: Int,
    period: &Int,
) -> Result<(Int, Int, Int, Int)> {
    let (mut dx, mut dy) = (width.clone(), period - &s);
    loop {
        region()?;
        let gap = cost_y * &s - cost_x * &width;
        if gap <= Int::zero() {
            return Ok((width, &s + &dy, dx, dy));
        }
        // Add U to D until 0 < dy <= s. Then add D to U up to
        // the cost crossing or the next Euclidean remainder.
        let steps = (&dy - 1) / &s;
        dx += &steps * &width;
        dy -= steps * &s;
        let jumps = (&s / &dy).min(gap.div_ceil(&(cost_x * &dx + cost_y * &dy)));
        width += &jumps * &dx;
        s -= jumps * &dy;
    }
}
