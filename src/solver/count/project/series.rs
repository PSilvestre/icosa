//! A disjoint sum of products z^lo (1 - z^(hi-lo)) / (1 - z).
//! An open end omits the numerator factor. All operations act on support.
use super::{Affine, Atom, Clause, Formula, Result, Terms, region};
use crate::matrix::{dot, negate};
use crate::{Int, Matrix, Optimum, Polyhedron};
use num_traits::{One, Signed, ToPrimitive, Zero};

#[derive(Clone)]
struct Interval {
    lo: Int,
    stop: Option<Int>,
}

type Product = Vec<Interval>;

// Every point of the translated orthant admits the same improvement.
// The first axis missing the orthant owns the residual monomial.
fn subtract(mut term: Product, shift: &[Int], pending: &mut Vec<Product>) {
    for (i, bound) in shift.iter().enumerate() {
        if term[i].lo < *bound {
            let mut slab = term.clone();
            slab[i].stop = Some(bound.clone());
            pending.push(slab);
            term[i].lo.clone_from(bound);
        }
    }
}

// A pivot improves by at least its Hermite step, even in a reduced
// basis. Minimize the total positive part to discard a maximal orthant.
// The bounds on each move use the box's upper corner. Its lower
// corner only matters when subtracting the translated orthant.
fn predecessor(
    moves: &Matrix,
    direction: (usize, &Int),
    term: &Product,
) -> Result<Option<Vec<Int>>> {
    let n = moves.shape().0;
    let dim = n + term.len();
    let mut objective = vec![Int::ZERO; dim];
    let mut rows = Vec::new();
    let mut improve = vec![Int::ZERO; dim + 1];
    let (pivot, step) = direction;
    let sign = step.signum();
    for (c, v) in improve.iter_mut().zip(moves.rows()) {
        *c = &v[pivot] * &sign;
    }
    improve[dim] = -step.abs();
    rows.push(improve);
    for (i, range) in term.iter().enumerate() {
        let mut slack = vec![Int::ZERO; dim + 1];
        slack[n + i] = Int::one();
        objective[n + i] = Int::one();
        rows.push(slack.clone());
        for (c, v) in slack.iter_mut().zip(moves.rows()) {
            *c = -&v[i];
        }
        if let Some(stop) = &range.stop {
            let mut cap = slack.clone();
            cap[n + i] = Int::ZERO;
            cap[dim] = stop - 1;
            rows.push(cap);
        }
        rows.push(slack);
    }
    let mut best = None;
    search(&mut rows, &objective, dim, &mut best)?;
    Ok(best.map(|(_, mut point)| point.split_off(n)))
}

// Even a small fraction of a long basis vector can hide a large
// integer gap. Branch first on the last fractional coefficient in the
// reduced basis, then delegate deeper searches to the integer solver.
fn search(
    rows: &mut Vec<Vec<Int>>,
    cost: &[Int],
    depth: usize,
    best: &mut Option<(Int, Vec<Int>)>,
) -> Result<()> {
    region()?;
    let dim = cost.len();
    let mut lp = Polyhedron::new(dim, rows.clone())?.simplex();
    let objective = negate(cost);
    let Optimum::Finite { point, value } = lp.maximize(&objective)? else { return Ok(()) };
    let bound = -value.floor().to_integer();
    if best.as_ref().is_some_and(|(v, _)| v <= &bound) {
        return Ok(());
    }
    let Some(i) = point.iter().zip(cost).rposition(|(v, c)| c.is_zero() && !v.is_integer()) else {
        *best = Some((bound, point.iter().map(crate::Rational::to_integer).collect()));
        return Ok(());
    };
    if depth == 0 {
        if let Some(z) = lp.lex_min(&[cost.to_vec()])? {
            let total = dot(cost, &z);
            if best.as_ref().is_none_or(|(v, _)| v > &total) {
                *best = Some((total, z));
            }
        }
        return Ok(());
    }
    drop(lp);
    let below = point[i].floor().to_integer();
    let mut choices = [(-1, below.clone()), (1, -&below - 1)];
    if point[i].round().to_integer() != below {
        choices.reverse();
    }
    for (c, b) in choices {
        let mut row = vec![Int::ZERO; dim + 1];
        row[i] = c.into();
        row[dim] = b;
        rows.push(row);
        search(rows, cost, depth - 1, best)?;
        rows.pop();
        if best.as_ref().is_some_and(|(v, _)| v <= &bound) {
            break;
        }
    }
    Ok(())
}

fn constraints(row: &Clause, slacks: &[&Affine], term: &Product) -> Clause {
    let mut part = row.clone();
    for (interval, &slack) in term.iter().zip(slacks) {
        let lower = slack.clone() - Affine::constant(interval.lo.clone());
        if let Some(stop) = &interval.stop {
            if *stop == &interval.lo + 1 {
                part.push(Atom::eq(lower));
                continue;
            }
            part.push(Atom::ge(Affine::constant(stop - 1) - slack.clone()));
        }
        if interval.lo.is_positive() {
            part.push(Atom::ge(lower));
        }
    }
    part
}

// A translated box may contradict a relation among slacks. Reject it
// before searching for further predecessors in an empty orthant.
fn impossible(row: &Clause, slacks: &[&Affine], term: &Product) -> Result<bool> {
    let Some(part) = crate::solver::simplify(constraints(row, slacks, term)) else {
        return Ok(true);
    };
    let vars: Vec<_> = Formula(vec![part.clone()]).names().into_iter().collect();
    for poly in crate::solver::lower(&part, &vars)? {
        if !matches!(
            poly.relaxation()?.maximize(&vec![Int::ZERO; poly.dimension()])?,
            Optimum::Empty
        ) {
            return Ok(false);
        }
    }
    Ok(true)
}

fn representatives(
    row: &Clause,
    slacks: &[&Affine],
    lattice: &Matrix,
    bounds: &Product,
) -> Result<Option<Vec<Product>>> {
    let n = lattice.shape().1;
    if lattice.shape().0 == 1 {
        region()?;
        let mut terms = Vec::new();
        if bounds.iter().zip(&lattice[0]).any(|(r, v)| r.stop.as_ref().is_some_and(|s| v >= s)) {
            return Ok(Some(vec![bounds.clone()]));
        }
        subtract(bounds.clone(), &lattice[0], &mut terms);
        return Ok(Some(terms));
    }
    let mut terms = vec![bounds.clone()];
    // Bound the fast path by input size. A fragmented staircase
    // switches to width decomposition before it dominates the query.
    let mut cuts = u64::try_from(n * n).unwrap().saturating_mul(1 + lattice.max_bits());
    // Remove later pivots first. Each step retains exactly one suffix
    // per prefix, even when the remaining pivot values have holes.
    for i in (0..lattice.shape().0).rev() {
        let pivot = lattice[i].iter().position(|v| !v.is_zero()).unwrap();
        let mut reduced = Matrix::from_rows(n, lattice.rows().skip(i));
        reduced.reduce_basis()?;
        let mut pending = std::mem::take(&mut terms);
        while let Some(term) = pending.pop() {
            region()?;
            if term.iter().any(|r| r.lo.is_positive()) && impossible(row, slacks, &term)? {
                continue;
            }
            if let Some(shift) = predecessor(&reduced, (pivot, &lattice[i][pivot]), &term)? {
                if cuts == 0 {
                    return Ok(None);
                }
                cuts -= 1;
                subtract(term, &shift, &mut pending);
            } else {
                terms.push(term);
            }
        }
    }
    Ok(Some(terms))
}

/// One witness per fiber, on disjoint boxes of slacks. `None` when the boxes fragment.
pub(super) fn restrict(
    row: &Clause,
    slacks: &[&Affine],
    lattice: &Matrix,
) -> Result<Option<Terms>> {
    // Opposite slacks bound one another. A translation requiring
    // more room can never improve a point of the original fiber.
    let bounds = slacks
        .iter()
        .map(|f| Interval {
            lo: Int::ZERO,
            stop: slacks.iter().filter_map(|g| f.bound_width(g)).min().map(|w| w + 1),
        })
        .collect();
    let Some(terms) = representatives(row, slacks, lattice, &bounds)? else {
        return Ok(None);
    };
    let mut selected = Terms::new();
    for mut term in terms {
        for (r, cap) in term.iter_mut().zip(&bounds) {
            if r.stop == cap.stop {
                r.stop = None;
            }
        }
        for part in slice(term)? {
            let part = crate::solver::simplify(constraints(row, slacks, &part));
            selected.extend(part.map(|row| (Formula(vec![row]), Int::one())));
        }
    }
    Ok(Some(selected))
}

// Fix narrow slack directions before summation introduces their floor
// periods. Leave one interval to the univariate summation kernel and
// keep the number of slices per product at most the number of axes.
fn slice(term: Product) -> Result<Vec<Product>> {
    let n = term.len();
    let mut widths: Vec<_> = term
        .iter()
        .enumerate()
        .filter_map(|(i, r)| {
            let width = (r.stop.as_ref()? - &r.lo).to_usize().unwrap_or(usize::MAX);
            (width > 1).then_some((width, i))
        })
        .collect();
    widths.sort_unstable();
    widths.pop();
    let mut terms = vec![term];
    for (width, i) in widths {
        if width > n / terms.len() {
            break;
        }
        let mut split = Vec::new();
        for term in terms {
            for j in 0..width {
                region()?;
                let mut part = term.clone();
                part[i].lo += j;
                part[i].stop = Some(&part[i].lo + 1);
                split.push(part);
            }
        }
        terms = split;
    }
    Ok(terms)
}
