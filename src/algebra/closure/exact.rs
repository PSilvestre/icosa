//! Bounded saturation of positive paths. Every accelerated piece consists
//! of actual paths. Partial results never escape the search.
use super::{Closure, Relation, Space, convex, finite, translation};
use crate::Result;
use crate::algebra::Pieces;
use crate::runtime::Traversal;
use crate::solver::{Formula, optional_proof};
use std::collections::BTreeMap;

/// When a search ends, apart from a fixed point or a spent budget.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Until {
    /// Every path is known.
    Closed,
    /// Some new path returns to its start. The answer is then that frontier.
    Cycle,
}

// All paths inside one space, including those that switch between its branches. Only a
// completed proof spends units, so an attempt never takes them from the search.
fn joint(edges: &Formula, space: &Space, left: &mut usize) -> Result<Option<Formula>> {
    for proof in [translation, convex::cone] {
        let mut units = *left;
        if let Some(paths) = optional_proof(proof(edges, space, &mut units))? {
            *left = units;
            return Ok(Some(paths));
        }
    }
    Ok(None)
}

// Repeated use of any diagonal piece is safe, including a return path
// discovered after traversing several different tuple spaces. The flag tells
// whether the repetitions alone contain every path.
fn accelerate(
    edges: &Relation,
    left: &mut usize,
    visits: &mut Traversal,
) -> Result<(Relation, bool)> {
    let mut closed = true;
    let mut unlimited = usize::MAX;
    let mut steps = edges.with_pieces(Pieces::new());
    for ((a, b), f) in &edges.0 {
        visits.step()?;
        let several = f.clauses().len() > 1;
        if several
            && a == b
            && let Some(paths) = joint(f, a, left)?
        {
            steps.0.insert((a.clone(), b.clone()), paths);
            continue;
        }
        closed &= !several;
        let mut piece = Formula::default();
        for row in f.clauses() {
            visits.step()?;
            let step = Formula::all(row.clone());
            let paths = if a == b { translation(&step, a, &mut unlimited)? } else { None };
            closed &= paths.is_some();
            piece.union(&paths.unwrap_or(step));
        }
        if !piece.clauses().is_empty() {
            steps.0.insert((a.clone(), b.clone()), piece);
        }
    }
    Ok((steps, closed))
}

impl Closure {
    // The search budget counts pieces. A request also covers the work of
    // visiting space declarations, including those with no live pieces.
    pub(super) fn allowance(edges: &Relation, mut budget: usize) -> Result<Option<usize>> {
        let mut visits = Traversal::default();
        for f in edges.0.values() {
            let n = f.clauses().len();
            let Some(rest) = budget.checked_sub(n) else { return Ok(None) };
            visits.add(n.max(1))?;
            budget = rest;
        }
        Ok(Some(budget))
    }

    /// Exact positive-length closure, or `None` when the search budget runs out.
    /// The budget counts input and frontier pieces, matching pairs before
    /// composition, comparisons with known paths and those of a completed
    /// proof of a closed form. Small finite unions can instead spend the
    /// remaining budget on concrete edge visits.
    /// Use a [`crate::Request`] to limit nested solver work. Solver errors
    /// and cancellation propagate. An empty exact result is `Some` too.
    pub fn try_exact(edges: &Relation, budget: usize) -> Result<Option<Relation>> {
        let Some(mut left) = Self::allowance(edges, budget)? else { return Ok(None) };
        Self::search(edges, &mut left, Until::Closed)
    }

    // The caller has charged the input. Only a cycle query can finish on
    // a partial frontier. Full closure always runs to saturation.
    pub(super) fn search(
        edges: &Relation,
        left: &mut usize,
        until: Until,
    ) -> Result<Option<Relation>> {
        if let Some(paths) = convex::grid(edges) {
            return Ok(Some(paths));
        }
        if let Some(paths) = finite::small(edges, left)? {
            return Ok(Some(paths));
        }
        Self::saturate(edges, left, until)
    }

    // Extend the new paths by every accelerated step until none is new. Each
    // original edge can then extend any known path without leaving the result.
    fn saturate(edges: &Relation, left: &mut usize, until: Until) -> Result<Option<Relation>> {
        let mut visits = Traversal::default();
        let (steps, closed) = accelerate(edges, left, &mut visits)?;
        if closed {
            return Ok(Some(steps));
        }
        let mut degree = BTreeMap::<_, usize>::new();
        for ((a, _), f) in &steps.0 {
            *degree.entry(a).or_default() += f.clauses().len();
        }
        let mut reached = steps.clone();
        let mut frontier = steps.clone();
        loop {
            for ((_, mid), f) in &frontier.0 {
                visits.step()?;
                let cost = degree.get(mid).copied().unwrap_or(0).saturating_mul(f.clauses().len());
                let Some(rest) = left.checked_sub(cost) else { return Ok(None) };
                *left = rest;
            }
            let next = frontier.then(&steps)?;
            if until == Until::Cycle && next.has_fixed_point()? {
                return Ok(Some(next));
            }
            frontier.0.clear();
            for (pair, paths) in next.0 {
                visits.step()?;
                let known = reached.0.entry(pair.clone()).or_default();
                let Some(fresh) = paths.without_bounded(known, left)? else {
                    return Ok(None);
                };
                if fresh.sample()?.is_some() {
                    frontier.0.insert(pair, fresh);
                }
            }
            if frontier.0.is_empty() {
                return Ok(Some(reached));
            }
            let Some(rest) = left.checked_sub(frontier.piece_count()) else { return Ok(None) };
            *left = rest;
            (frontier, _) = accelerate(&frontier, left, &mut visits)?;
            reached = [reached, frontier.clone()].into_iter().collect();
        }
    }
}
