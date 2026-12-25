//! Exact paths for convex translations, their unions and monotone unit moves.
use super::{Relation, distance};
use crate::algebra::{Pieces, Side, Space, rename};
use crate::matrix::dot;
use crate::name::Var;
use crate::solver::{Atom, Clause, Formula, Test, reduce};
use crate::{Affine, Int, Polyhedron, Result};
use num_traits::{One, Signed, Zero};
use std::collections::BTreeMap;

fn displacement(row: &Clause, arity: usize) -> Option<Vec<Int>> {
    let mut shift = vec![None; arity];
    for Atom(f, test) in row {
        if !matches!(test, Test::Equal | Test::Nonnegative) || f.variables().any(Var::is_local) {
            return None;
        }
        if *test != Test::Equal || f.iter().len() != 2 {
            continue;
        }
        let Some((Var::Output(axis), c)) = f.iter().find(|(x, _)| matches!(x, Var::Output(_)))
        else {
            continue;
        };
        if c.abs().is_one() && f.coefficient(Var::Input(axis)) == Some(&-c) {
            shift[usize::from(axis)] = Some(-f.intercept() * c);
        }
    }
    shift.into_iter().collect()
}

/// `f` with each coordinate of `from` read at the other end of a step of `sign * delta`.
fn across(f: &Affine, from: Side, delta: &[Int], sign: i32) -> Affine {
    f.replace(&|x| {
        let Some(axis) = from.index(x) else { return Affine::variable(x) };
        let end = Affine::variable(from.opposite().var(axis));
        end + Affine::constant(&delta[axis] * Int::from(sign))
    })
}

// For a convex conjunction every test along a fixed displacement is
// affine in the step number. Its two endpoint values suffice. No such
// inference is valid across guards, holes or independent local witnesses.
pub(super) fn straight(row: &Clause, arity: usize) -> Option<Formula> {
    let delta = displacement(row, arity)?;
    let Some(pivot) = delta.iter().position(|d| d.abs().is_one()) else {
        return delta.iter().all(Zero::is_zero).then(|| Formula::all(row.clone()));
    };
    let count = distance(pivot) * delta[pivot].signum();
    let mut path = vec![Atom::ge(count.clone() - Affine::constant(1))];
    for (i, d) in delta.iter().enumerate() {
        if i != pivot {
            path.push(Atom::eq(distance(i) - count.clone() * d.clone()));
        }
    }
    for Atom(f, test) in row {
        for (from, sign) in [(Side::Output, 1), (Side::Input, -1)] {
            path.push(Atom(across(f, from, &delta, sign), test.clone()));
        }
    }
    Some(Formula::all(path))
}

// Unit moves on distinct axes inside one region. If every guard is
// monotone along all enabled directions, every ordering of the moves
// between two valid endpoints stays inside the region.
// Recover a region P such that this branch is exactly x -> x + d
// with both endpoints in P. For a source test g(x) >= 0, relax the
// bound by max(0, -g'(d)). Testing both endpoints restores the bound.
fn region(row: &Clause, delta: &[Int], axis: usize) -> Option<Formula> {
    let mut guards = Vec::new();
    let x = Side::Input.var(axis);
    for Atom(f, test) in row {
        let mut g = across(f, Side::Output, delta, 1);
        if let Some(k) = g.coefficient(x) {
            if *test == Test::Equal {
                return None;
            }
            let slope = k * &delta[axis];
            if slope.is_negative() {
                g = g - Affine::constant(slope);
            }
        }
        guards.push(Atom(g, test.clone()));
    }
    Some(Formula::all(guards))
}

fn monotone(f: &Affine, directions: &[Int]) -> bool {
    let mut increasing = None;
    for (x, k) in f.iter() {
        let Var::Input(axis) = x else { continue };
        let step = &directions[usize::from(axis)];
        if step.is_zero() {
            continue;
        }
        let up = k.sign() == step.sign();
        if increasing.replace(up).is_some_and(|old| old != up) {
            return false;
        }
    }
    true
}

fn paths(rows: &[Clause], arity: usize) -> Option<Formula> {
    let mut directions = vec![Int::ZERO; arity];
    let mut common: Option<Formula> = None;
    for row in rows {
        let d = displacement(row, arity)?;
        let mut changes = d.iter().enumerate().filter(|(_, v)| !v.is_zero());
        let (axis, step) = changes.next()?;
        if changes.next().is_some() || !step.abs().is_one() || !directions[axis].is_zero() {
            return None;
        }
        directions[axis].clone_from(step);
        let guard = region(row, &d, axis)?;
        if common.as_ref().is_some_and(|p| p.clauses() != guard.clauses()) {
            return None;
        }
        common = Some(guard);
    }
    let common = common?;
    let mut path = common.clauses().first()?.clone();
    if !path.iter().all(|a| monotone(&a.0, &directions)) {
        return None;
    }
    let targets = rename(&common, Side::Input, Side::Output);
    path.extend_from_slice(targets.clauses().first()?);
    let mut count = Affine::constant(-1);
    for (i, step) in directions.into_iter().enumerate() {
        if step.is_zero() {
            path.push(Atom::eq(distance(i)));
        } else {
            let moves = distance(i) * step;
            count = count + moves.clone();
            path.push(Atom::ge(moves));
        }
    }
    path.push(Atom::ge(count));
    Some(Formula::all(path))
}

/// `row` read at the end of a step that is not `from`.
fn endpoint(row: &Clause, from: Side, delta: &[Int], sign: i32) -> Formula {
    let atoms = row.iter().map(|Atom(f, test)| Atom(across(f, from, delta, sign), test.clone()));
    Formula::all(atoms)
}

/// The paths of branches that are uniform translations, as the pairs of a start and an end of
/// an edge whose difference is in the cone of the displacements. `None` without a proof that
/// each such pair is a path. One unit for each comparison of the proof.
///
/// Every path is such a pair. Conversely, some form grows along every displacement, so a pair
/// can take finitely many steps. It is a path if it is an edge, or if some edge leads from its
/// start to a pair with the same end.
pub(super) fn cone(edges: &Formula, space: &Space, units: &mut usize) -> Result<Option<Formula>> {
    let arity = space.arity();
    let mut moves = BTreeMap::<Vec<Int>, Formula>::new();
    let (mut starts, mut ends) = (Formula::default(), Formula::default());
    for row in edges.clauses() {
        let Some(delta) = displacement(row, arity) else { return Ok(None) };
        let start = endpoint(row, Side::Output, &delta, 1);
        starts.union(&start);
        ends.append(endpoint(row, Side::Input, &delta, -1));
        moves.entry(delta).or_default().append(start);
    }
    if moves.len() < 2 {
        return Ok(None);
    }
    let rows = moves.keys().map(|delta| [delta.as_slice(), &[Int::ZERO]].concat()).collect();
    let dual = Polyhedron::new(arity, rows)?.generators()?;
    let growth: Vec<Int> =
        (0..arity).map(|i| dual.rays.iter().map(|normal| normal[i].clone()).sum()).collect();
    if moves.keys().any(|delta| !dot(&growth, delta).is_positive()) {
        return Ok(None);
    }
    let along = |form: &[Int]| {
        let terms = form.iter().enumerate().map(|(i, k)| distance(i) * k.clone());
        terms.fold(Affine::constant(0), |sum, term| sum + term)
    };
    let facets = dual.rays.iter().map(|normal| Atom::ge(along(normal)));
    let span = dual.lines.iter().map(|normal| Atom::eq(along(normal)));
    let apart = Atom::ge(along(&growth) - Affine::constant(1));
    let everywhere = Formula::all([]);
    let paths = reduce(&starts, &everywhere)?
        .and(&Formula::all(facets.chain(span).chain([apart])))?
        .and(&reduce(&ends, &everywhere)?)?;
    // The displacements on most facets are extreme and cover most pairs, so they go first.
    let mut steps: Vec<_> = moves.iter().collect();
    steps.sort_by_key(|(delta, _)| {
        dual.rays.iter().filter(|normal| !dot(normal, delta).is_zero()).count()
    });
    let mut proved = Formula::default();
    for (delta, start) in steps {
        let onward = paths.translate(|x| Side::Input.index(x).map(|i| &delta[i]));
        proved.append(start.and(&onward)?);
    }
    proved.union(edges);
    let Some(unproved) = paths.without_bounded(&proved, units)? else { return Ok(None) };
    Ok((!unproved.feasible()?).then_some(paths))
}

pub(super) fn grid(edges: &Relation) -> Option<Relation> {
    let (key, f) = edges.0.first_key_value()?;
    if edges.0.len() != 1 || key.0 != key.1 || f.clauses().len() < 2 {
        return None;
    }
    let graph = paths(f.clauses(), key.0.arity())?;
    Some(edges.with_pieces(Pieces::from([(key.clone(), graph)])))
}
