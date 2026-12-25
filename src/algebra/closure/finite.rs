//! Small concrete unions can have far more symbolic fragments than pairs.
//! Traverse each reachable point once per source, including a return to it.
use super::Relation;
use crate::algebra::{Pieces, Side, coordinates};
use crate::runtime::Traversal;
use crate::solver::Formula;
use crate::{Error, LimitReason, Result, Values};
use std::collections::{BTreeMap, BTreeSet};

// Only attempt a small enumeration. Large or unbounded inputs can still
// have much cheaper symbolic closures, even when each pair is distinct.
pub(super) fn small(edges: &Relation, budget: &mut usize) -> Result<Option<Relation>> {
    let split = edges.0.values().any(|f| f.clauses().len() > 1);
    let scalar = edges.0.keys().all(|(a, b)| a.arity() == 0 && b.arity() == 0);
    if !edges.parameters().is_empty() || edges.piece_count() < 2 || !(split || scalar) {
        return Ok(None);
    }
    let limit = (*budget).min(64);
    let pairs = match edges.pairs(&Values::new(), limit) {
        Ok(pairs) => pairs,
        Err(Error::Limit(LimitReason::Points | LimitReason::ScanRange) | Error::Unbounded) => {
            return Ok(None);
        }
        Err(e) => return Err(e),
    };
    let mut next = BTreeMap::<_, Vec<_>>::new();
    for (a, b) in &pairs {
        next.entry(a).or_default().push(b);
    }
    // Each distinct source can visit each edge at most once. A return
    // to the source emits the diagonal pair but never seeds its edges again.
    if pairs.len() * next.len() > *budget {
        return Ok(None);
    }
    let mut reached = edges.with_pieces(Pieces::new());
    let mut visits = Traversal::default();
    for (&start, successors) in &next {
        let mut pending = successors.clone();
        let mut seen = BTreeSet::new();
        while let Some(end) = pending.pop() {
            // Repeated arrivals still traverse edges, even though only the
            // first arrival emits a point and incurs a scan charge.
            visits.step()?;
            *budget -= 1;
            if !seen.insert(end) {
                continue;
            }
            if end != start
                && let Some(more) = next.get(end)
            {
                pending.extend(more);
            }
            crate::runtime::charge(crate::Work::Scan, 1)?;
            let key = (start.space.clone(), end.space.clone());
            let point =
                Formula::all(coordinates(start, Side::Input).chain(coordinates(end, Side::Output)));
            reached.0.entry(key).or_default().union(&point);
        }
    }
    Ok(Some(reached))
}
