//! Cycle existence only needs one return path, not all reachable pairs.
use super::{Closure, Relation, Side, eliminate, exact::Until};
use crate::Result;
use crate::algebra::{lex_less, swap};
use crate::runtime::Traversal;
use crate::solver::{Atom, Test, optional_proof};
use num_traits::{Signed, Zero};
use std::collections::BTreeSet;

// On a closed walk every linear form in (output - input) sums to zero.
// One shared equality or inequality forcing strict progress rules this out.
fn strict_progress(Atom(f, test): &Atom) -> bool {
    let strict = match test {
        Test::Equal => !f.intercept().is_zero(),
        Test::Nonnegative => f.intercept().is_negative(),
        _ => false,
    };
    // A variable that is not a coordinate is its own opposite and fails the test.
    strict && f.iter().all(|(x, k)| f.coefficient(swap(x)) == Some(&-k))
}

pub(super) fn strictly_ordered(edges: &Relation, visits: &mut Traversal) -> Result<bool> {
    'edge: for ((a, b), f) in &edges.0 {
        visits.step()?;
        let Some((first, rest)) = f.clauses().split_first() else { continue };
        if a != b {
            return Ok(false);
        }
        'candidate: for test in first {
            visits.step()?;
            if !strict_progress(test) {
                continue;
            }
            for row in rest {
                visits.step()?;
                if !row.contains(test) {
                    continue 'candidate;
                }
            }
            continue 'edge;
        }
        return Ok(false);
    }
    Ok(true)
}

/// The lexicographic order of each space if every edge increases in it. Every path then
/// increases too.
pub(super) fn increasing(edges: &Relation) -> Result<Option<Relation>> {
    if edges.0.keys().any(|(a, b)| a != b) {
        return Ok(None);
    }
    let later = |n| lex_less(Side::Input, Side::Output, n);
    let orders = edges.0.keys().map(|pair| (pair.clone(), later(pair.0.arity())));
    let order = edges.with_pieces(orders.collect());
    Ok(edges.is_subset(&order)?.then_some(order))
}

impl Closure {
    /// Is there a positive-length path back to the same instance under
    /// one parameter valuation? Returns `None` on search budget exhaustion.
    /// The budget counts input pieces, distinct compositions through
    /// eliminated spaces, copied output pieces and the remaining closure
    /// search. Edges that all increase lexicographically need no search.
    /// Solver errors and request limits propagate independently.
    pub fn try_has_cycle(input: &Relation, budget: usize) -> Result<Option<bool>> {
        let Some(mut left) = Self::allowance(input, budget)? else { return Ok(None) };
        let mut visits = Traversal::default();
        if strictly_ordered(input, &mut visits)? {
            return Ok(Some(false));
        }
        if input.has_fixed_point()? {
            return Ok(Some(true));
        }
        // Bypass spaces with no self edge. Each visit must enter and
        // immediately leave, so exact composition preserves cycles both ways.
        let mut edges = input.clone();
        visits.add(input.0.len())?;
        let spaces: BTreeSet<_> = input.0.keys().flat_map(|(a, b)| [a, b]).collect();
        for space in spaces {
            visits.step()?;
            if edges.0.contains_key(&(space.clone(), space.clone())) {
                continue;
            }
            let Some(paths) = Self::bypass(&mut edges, space, &mut left, &mut visits)? else {
                return Ok(None);
            };
            if paths.has_fixed_point()? {
                return Ok(Some(true));
            }
            eliminate::join(&mut edges, paths);
        }
        if strictly_ordered(&edges, &mut visits)? || optional_proof(increasing(&edges))?.is_some() {
            return Ok(Some(false));
        }
        let paths = Self::search(&edges, &mut left, Until::Cycle)?;
        paths.map(|paths| paths.has_fixed_point()).transpose()
    }
}
