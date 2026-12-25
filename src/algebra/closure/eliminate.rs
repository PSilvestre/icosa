//! Eliminate tuple spaces while retaining exact paths through removed spaces.
mod index;
use super::{Closure, Relation, Space, exact::Until};
use crate::Result;
use crate::algebra::{Pair, Pieces};
use crate::runtime::Traversal;
use crate::solver::Formula;
use index::Index;
use std::collections::BTreeMap;

// At one elimination pivot the middle space and parameter declaration
// are fixed. Outer tuple names do not occur in the coordinate formulas.
struct Groups<'a> {
    unique: Relation,
    spaces: BTreeMap<&'a Space, Vec<&'a Space>>,
}

impl<'a> Groups<'a> {
    fn new(edges: &'a Relation, outer: fn(&Pair) -> &Space) -> Result<Self> {
        let mut visits = Traversal::default();
        let mut unique = edges.with_pieces(Pieces::new());
        let mut spaces = BTreeMap::<_, Vec<_>>::new();
        let mut first = BTreeMap::new();
        for (pair, f) in &edges.0 {
            visits.step()?;
            let space = outer(pair);
            let rep = first.entry((space.arity(), f.clauses())).or_insert_with(|| {
                unique.0.insert(pair.clone(), f.clone());
                space
            });
            spaces.entry(*rep).or_default().push(space);
        }
        Ok(Self { unique, spaces })
    }
}

fn product(a: &Relation, b: &Relation, left: &mut usize) -> Result<Option<Relation>> {
    let cost = a.piece_count().saturating_mul(b.piece_count());
    let Some(rest) = left.checked_sub(cost) else { return Ok(None) };
    *left = rest;
    a.then(b).map(Some)
}

fn compose(a: &Relation, b: &Relation, left: &mut usize) -> Result<Option<Relation>> {
    if a.0.len() <= 1 && b.0.len() <= 1 {
        return product(a, b, left);
    }
    let sources = Groups::new(a, |pair| &pair.0)?;
    let targets = Groups::new(b, |pair| &pair.1)?;
    let Some(paths) = product(&sources.unique, &targets.unique, left)? else { return Ok(None) };
    if sources.unique.0.len() == a.0.len() && targets.unique.0.len() == b.0.len() {
        return Ok(Some(paths));
    }
    let mut out = paths.with_pieces(Pieces::new());
    let mut visits = Traversal::default();
    for ((s, t), f) in paths.0 {
        let from = &sources.spaces[&s];
        let to = &targets.spaces[&t];
        // The first result is paid for by composition. Bound the expansion
        // before cloning any extra pieces, including empty declared spaces.
        let extra = from.len().saturating_mul(to.len()) - 1;
        let cost = extra.saturating_mul(f.clauses().len().max(1));
        let Some(rest) = left.checked_sub(cost) else { return Ok(None) };
        *left = rest;
        for &x in from {
            for &y in to {
                visits.step()?;
                out.0.insert((x.clone(), y.clone()), f.clone());
            }
        }
    }
    Ok(Some(out))
}

pub(super) fn join(edges: &mut Relation, paths: Relation) {
    for (key, f) in paths.0 {
        let known = edges.0.entry(key).or_default();
        known.union(&f);
        known.absorb();
    }
}

// Many named endpoints can share the same disjunction after elimination.
// Prove a compact representation once per distinct coordinate formula.
fn compact(mut paths: Relation, mut left: usize) -> Result<Relation> {
    let mut visits = Traversal::default();
    let mut groups = BTreeMap::<_, Vec<_>>::new();
    for (pair, f) in &paths.0 {
        visits.step()?;
        if (2..=left).contains(&f.clauses().len()) {
            groups.entry(f.clauses()).or_default().push(pair);
        }
    }
    let mut changes = Vec::new();
    for pairs in groups.into_values() {
        let f = &paths.0[pairs[0]];
        let mut merged = Formula::default();
        if merged.extend_merged(f, &mut left)? && merged.clauses().len() < f.clauses().len() {
            for pair in pairs {
                visits.step()?;
                changes.push((pair.clone(), merged.clone()));
            }
        }
    }
    paths.0.extend(changes);
    Ok(paths)
}

impl Closure {
    // Remove one space. A visit consists of an incoming edge, zero or more
    // traversals of the current self loop, then an outgoing edge.
    pub(super) fn bypass(
        edges: &mut Relation,
        space: &Space,
        left: &mut usize,
        visits: &mut Traversal,
    ) -> Result<Option<Relation>> {
        let diagonal = edges.0.remove_entry(&(space.clone(), space.clone()));
        let mut before = edges.with_pieces(Pieces::new());
        let mut after = edges.with_pieces(Pieces::new());
        // Cycle queries search the remaining graph. Retained paths pass
        // only the incident edges detached by the adjacency index.
        visits.add(edges.0.len())?;
        before.0.extend(edges.0.extract_if(.., |(_, b), _| b == space));
        visits.add(edges.0.len())?;
        after.0.extend(edges.0.extract_if(.., |(a, _), _| a == space));
        if before.0.is_empty() || after.0.is_empty() {
            return Ok(Some(edges.with_pieces(Pieces::new())));
        }
        if let Some(pair) = diagonal {
            let step = edges.with_pieces(Pieces::from([pair]));
            let Some(paths) = Self::search(&step, left, Until::Closed)? else { return Ok(None) };
            let Some(repeated) = compose(&before, &paths, left)? else { return Ok(None) };
            join(&mut before, repeated);
        }
        compose(&before, &after, left)
    }

    /// Positive paths with both endpoints retained and every internal
    /// vertex outside the retained spaces. The selector receives each space.
    ///
    /// Input pieces, distinct compositions, copied output pieces and loop
    /// searches share one budget. Exhaustion returns `None`. Solver and
    /// request errors propagate. Spare search budget may coalesce the
    /// result. Running out during this optional step keeps the exact pieces.
    pub fn try_between(
        edges: &Relation,
        retain: impl Fn(&Space) -> bool,
        budget: usize,
    ) -> Result<Option<Relation>> {
        Self::eliminate(edges, retain, budget, false)
    }

    // Stop at each newly exposed loop. Its diagonal contains real return
    // paths even when closing the entire component would be too costly.
    pub(super) fn returns(
        edges: &Relation,
        pivot: &Space,
        budget: usize,
    ) -> Result<Option<Relation>> {
        Self::eliminate(edges, |s| s == pivot, budget, true)
    }

    fn eliminate(
        edges: &Relation,
        retain: impl Fn(&Space) -> bool,
        budget: usize,
        loops_only: bool,
    ) -> Result<Option<Relation>> {
        let Some(mut left) = Self::allowance(edges, budget)? else { return Ok(None) };
        let mut index = Index::new(edges, retain)?;
        let mut visits = Traversal::default();
        while let Some((space, mut local)) = index.detach()? {
            if loops_only && local.0.contains_key(&(space.clone(), space.clone())) {
                index.join(local)?;
                continue;
            }
            let Some(via) = Self::bypass(&mut local, &space, &mut left, &mut visits)? else {
                return Ok(None);
            };
            index.join(via)?;
        }
        let mut paths = index.into_paths();
        if loops_only {
            paths.0.retain(|(a, b), _| a == b);
        }
        compact(paths, left).map(Some)
    }
}
