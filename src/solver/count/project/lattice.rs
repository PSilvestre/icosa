//! Differences of witnesses with fixed visible coordinates and parameters.
use super::super::section;
use super::{Affine, Atom, Clause, Formula, Result, Terms, Var, region, series, width};
use crate::solver::Test;
use crate::{Int, Matrix, Polyhedron, Work, matrix::negate, runtime};
use num_integer::Integer;
use num_traits::{One, Signed, Zero};

pub(super) fn select(row: &Clause, axes: &[Var]) -> Result<Option<Terms>> {
    let mut fixed = Vec::new();
    let mut slacks = Vec::new();
    for atom @ Atom(f, test) in row {
        match test {
            Test::Nonnegative => slacks.push(f),
            Test::Divisible(_, true) | Test::Equal => fixed.push(atom.clone()),
            _ => return Ok(None),
        }
    }
    // Prefer simple normals for the pivots. A slack left by substituting
    // an equality can carry the full determinant of the substitution.
    slacks.sort_by_key(|s| s.iter().map(|(_, a)| a.bits()).sum::<u64>());
    // The trailing identity records the original coordinates of each
    // move. Rows whose only pivots are there generate the lineality.
    let m = fixed.len();
    let start = m + slacks.len();
    let coordinates =
        slacks.iter().copied().cloned().chain(axes.iter().copied().map(Affine::variable));
    let Some(basis) = section::basis(fixed, axes, coordinates)? else { return Ok(None) };
    let cells = 3 * (start + axes.len()).pow(2);
    let mut workspace = runtime::Workspace::for_model(cells)?;
    workspace.resize(cells)?;
    let mut bounded = row.clone();
    let mut moves = Matrix::zeros(0, slacks.len());
    for v in basis.matrix.rows() {
        let Some(pivot) = v.iter().position(|c| !c.is_zero()) else { continue };
        if pivot >= start {
            bounded.extend(Atom::remainder_bounds(
                Affine::variable(axes[pivot - start]),
                v[pivot].clone(),
            ));
        } else if pivot >= m {
            moves.push_row(v[m..start].iter().cloned());
        }
    }
    let rank = moves.shape().0;
    let simplex = rank >= 2 && rank + 1 == slacks.len();
    if simplex && let Some(terms) = boxes(&bounded, &slacks, &moves)? {
        return Ok(Some(terms));
    }
    if rank >= 2 {
        let reduced = reduce(&moves)?;
        let tests = row.iter().filter(|a| a.1 != Test::Nonnegative).cloned();
        if let Some(projected) = eliminate(&slacks, &reduced) {
            region()?;
            let Some(next) = crate::solver::simplify(tests.chain(projected).collect()) else {
                return Ok(Some(Vec::new()));
            };
            let Some(clean) = crate::solver::definitions::canonical(next) else {
                return Ok(Some(Vec::new()));
            };
            let locals: Vec<_> = crate::solver::locals(&clean).into_iter().collect();
            return select(&clean, &locals);
        }
        if slacks.len() > rank + 1
            && let Some(keep) = essential(&slacks, &reduced)?
        {
            return select(&tests.chain(keep).collect(), axes);
        }
    }
    if simplex {
        return layers(&bounded, &slacks, &moves, false).map(Some);
    }
    project(&bounded, &slacks, &moves).map(Some)
}

// Reduce in units of each column's lattice step. Restore the original
// units before testing integer endpoints or comparing slack margins.
fn reduce(moves: &Matrix) -> Result<Matrix> {
    let (n, m) = moves.shape();
    let scales: Vec<_> =
        (0..m).map(|j| moves.rows().fold(Int::ZERO, |g, v| g.gcd(&v[j])).max(Int::one())).collect();
    let mut b = moves.clone();
    for i in 0..n {
        for (c, d) in b[i].iter_mut().zip(&scales) {
            *c /= d;
        }
    }
    b.reduce_basis()?;
    for i in 0..n {
        for (c, d) in b[i].iter_mut().zip(&scales) {
            *c *= d;
        }
    }
    Ok(b)
}

// On the line s + t v, unit positive entries make the greatest lower
// bound on t integral. Pair it with every upper bound and choose the
// representative whose first unit slack is zero. Its own slacks need
// not be feasible. Only the projected inequalities constrain it.
fn eliminate(slacks: &[&Affine], basis: &Matrix) -> Option<Clause> {
    for v in basis.rows() {
        for sign in [Int::one(), -Int::one()] {
            let mut lower = Vec::new();
            let mut upper = Vec::new();
            let mut atoms = Clause::new();
            for (&f, c) in slacks.iter().zip(v) {
                let a = c * &sign;
                if a.is_zero() {
                    atoms.push(Atom::ge(f.clone()));
                } else if a.is_negative() {
                    upper.push((f, -a));
                } else if a.is_one() {
                    lower.push(f);
                } else {
                    lower.clear();
                    break;
                }
            }
            let Some(first) = lower.first() else { continue };
            if lower.len() * upper.len() > lower.len() + upper.len() {
                continue;
            }
            atoms.push(Atom::eq((*first).clone()));
            for lo in lower {
                for &(hi, ref a) in &upper {
                    atoms.push(Atom::ge(hi.clone() + lo.clone() * a.clone()));
                }
            }
            return Some(atoms);
        }
    }
    None
}

// Slacks outside all nonnegative dependencies can grow together along
// an integer recession direction. For the others, rounding a real point
// in the reduced basis loses at most half the absolute column sum.
// Farkas multipliers certify whether this margin fits in every fiber.
fn essential(slacks: &[&Affine], basis: &Matrix) -> Result<Option<Clause>> {
    let n = slacks.len();
    let mut rows: Vec<_> = Matrix::identity(n + 1).rows().take(n).map(<[Int]>::to_vec).collect();
    for v in basis.rows() {
        let row = [v, &[Int::ZERO]].concat();
        rows.push(negate(&row));
        rows.push(row);
    }
    let margin: Vec<_> = slacks
        .iter()
        .enumerate()
        .map(|(i, &s)| {
            let r: Int = basis.rows().map(|v| v[i].abs()).sum();
            s.clone() * Int::from(2) - Affine::constant(r)
        })
        .collect();
    let mut needed = vec![false; n];
    let mut covered = true;
    for ray in Polyhedron::new(n, rows)?.generators()?.rays {
        region()?;
        for (used, c) in needed.iter_mut().zip(&ray) {
            *used |= !c.is_zero();
        }
        let gap = Affine::combination(&ray, &margin);
        if gap.value().is_none_or(Signed::is_negative) {
            covered = false;
        }
    }
    if covered {
        return Ok(Some(Vec::new()));
    }
    if needed.iter().all(|&b| b) {
        return Ok(None);
    }
    Ok(Some(
        slacks
            .iter()
            .zip(needed)
            .filter(|(_, keep)| *keep)
            .map(|(&s, _)| Atom::ge(s.clone()))
            .collect(),
    ))
}

fn project(row: &Clause, slacks: &[&Affine], moves: &Matrix) -> Result<Terms> {
    // In the plane the Euclidean algorithm makes a width certificate
    // cheap. Try it before searching for translations on bounded boxes.
    let planar = moves.shape().0 == 2
        && slacks.iter().any(|a| slacks.iter().any(|b| a.bound_width(b).is_some()));
    if !planar && let Some(terms) = boxes(row, slacks, moves)? {
        return Ok(terms);
    }
    layers(row, slacks, moves, planar)
}

fn boxes(row: &Clause, slacks: &[&Affine], moves: &Matrix) -> Result<Option<Terms>> {
    let mut moves = moves.clone();
    let mut slacks = slacks.to_vec();
    orient(&mut moves, &mut slacks)?;
    series::restrict(row, &slacks, &moves)
}

fn orient(moves: &mut Matrix, slacks: &mut [&Affine]) -> Result<()> {
    let (rank, n) = moves.shape();
    if rank >= 2 && n > rank + 1 {
        // A coarse slack has fewer attainable levels. Fix it before
        // a finer coordinate can turn its stride into many small cuts.
        let step = |j| moves.rows().fold(Int::ZERO, |g, v| g.gcd(&v[j]));
        let first = (0..n).min_by_key(|&j| std::cmp::Reverse(step(j))).unwrap();
        if first != 0 {
            slacks[..=first].rotate_right(1);
            for i in 0..rank {
                moves[i][..=first].rotate_right(1);
            }
            *moves = moves.hermite()?.0;
        }
    }
    // A positive dependence bounds every slack in the fiber. Maximize
    // the one with least weight, then minimize the remaining slacks.
    if rank + 1 == slacks.len() {
        let weights = moves.kernel()?;
        if weights.rows().all(|r| r[0].is_positive()) || weights.rows().all(|r| r[0].is_negative())
        {
            let first = (0..slacks.len()).min_by_key(|&j| weights[j][0].abs()).unwrap();
            slacks.swap(0, first);
            for i in 0..rank {
                moves[i].swap(0, first);
            }
            *moves = moves.hermite()?.0;
            if rank > 0 {
                let descending = negate(&moves[0]);
                moves[0].clone_from_slice(&descending);
            }
        }
    }
    Ok(())
}

// Each term has one witness per point of its support. Separate every
// product before lifting the locals, since simplification can drop an
// entire group of witnesses from a conjunction.
fn union(sum: &mut Terms, part: Terms) -> Result<()> {
    let mut delta = Vec::new();
    for (left, c) in sum.iter() {
        for (right, d) in &part {
            runtime::charge_many(Work::Region, left.0.len() * right.0.len())?;
            delta.extend(left.and(right)?.0.into_iter().map(|row| (Formula(vec![row]), -c * d)));
        }
    }
    sum.extend(delta);
    sum.extend(part);
    Ok(())
}

fn layers(row: &Clause, slacks: &[&Affine], moves: &Matrix, try_boxes: bool) -> Result<Terms> {
    let mut basis = moves.clone();
    basis.reduce_basis()?;
    let widths = width::candidates(slacks, &basis)?;
    if try_boxes
        && !widths.keys().any(|(s, d)| s.value().is_some_and(|v| v < d))
        && let Some(terms) = boxes(row, slacks, moves)?
    {
        return Ok(terms);
    }
    if widths.is_empty() {
        // With no finite width a recession direction strictly increases
        // all moving slacks. Keep one point per orbit and every invariant.
        let mut part = row.clone();
        for (i, &s) in slacks.iter().enumerate() {
            if moves.rows().any(|v| !v[i].is_zero()) {
                part.retain(|a| a.1 != Test::Nonnegative || &a.0 != s);
            }
        }
        for v in moves.rows() {
            let i = v.iter().position(|v| !v.is_zero()).unwrap();
            part.extend(Atom::remainder_bounds(slacks[i].clone(), v[i].abs()));
        }
        return Ok(vec![(Formula::all(part), Int::one())]);
    }
    let mut result = Vec::new();
    let rank = moves.shape().0;
    for (width @ (span, d), layer) in &widths {
        let mut chamber = row.clone();
        for other @ (f, e) in widths.keys() {
            if other != width {
                region()?;
                let gap = f.clone() * d.clone() - span.clone() * e.clone();
                let strict = other < width;
                chamber.push(Atom::ge(gap - Affine::constant(i32::from(strict))));
            }
        }
        let Some(chamber) = crate::solver::simplify(chamber) else { continue };
        let direction = Matrix::from_rows(rank, [&layer.axis]);
        let next = direction.kernel()?.transpose().multiply(&basis)?.hermite()?.0;
        if span.value().is_some_and(|v| v < d) {
            result.extend(project(&chamber, slacks, &next)?);
            continue;
        }
        // A cap of width r² contains a homothetic copy with minimum
        // width r². John's ellipsoid and Euclidean transference ensure
        // a lattice point there. A thinner fiber uses every layer.
        let mut sum = Vec::new();
        for i in 0..=rank * rank {
            region()?;
            if span.value().is_some_and(|v| v < &(d * i)) {
                break;
            }
            let mut section = chamber.clone();
            let offset = layer.height.clone() - Affine::constant(&layer.step * i);
            section.extend(Atom::remainder_bounds(offset, layer.step.clone()));
            let Some(section) = crate::solver::simplify(section) else { continue };
            let part = project(&section, slacks, &next)?;
            union(&mut sum, part)?;
        }
        result.extend(sum);
    }
    Ok(result)
}
