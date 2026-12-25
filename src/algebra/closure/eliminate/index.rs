//! Sparse adjacency and deterministic elimination order for retained paths.
use super::{Relation, Space};
use crate::Result;
use crate::algebra::{Pair, Pieces};
use crate::runtime::Traversal;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

fn reachable<'a>(
    links: impl Iterator<Item = (&'a Space, &'a Space)>,
    kept: &HashSet<&'a Space>,
    visits: &mut Traversal,
) -> Result<HashSet<&'a Space>> {
    let mut next = HashMap::<_, Vec<_>>::new();
    for (a, b) in links {
        visits.step()?;
        next.entry(a).or_default().push(b);
    }
    let mut seen = kept.clone();
    let mut todo: Vec<_> = kept.iter().copied().collect();
    while let Some(a) = todo.pop() {
        visits.step()?;
        for b in next.remove(a).unwrap_or_default() {
            visits.step()?;
            if seen.insert(b) {
                todo.push(b);
            }
        }
    }
    Ok(seen)
}

#[derive(Default)]
struct Vertex {
    incident: BTreeSet<Pair>,
    degree: [usize; 2],
}

type Score = (usize, usize, Space);

impl Vertex {
    fn score(&self, space: &Space) -> Score {
        let [i, o] = self.degree;
        (i.saturating_mul(o), i + o, space.clone())
    }
}

#[derive(Default)]
pub(super) struct Index {
    paths: Relation,
    pending: BTreeMap<Space, Vertex>,
    order: BTreeSet<Score>,
    visits: Traversal,
}

impl Index {
    pub(super) fn new(edges: &Relation, keep: impl Fn(&Space) -> bool) -> Result<Self> {
        let mut index = Self { paths: edges.with_pieces(Pieces::new()), ..Self::default() };
        let mut seen = HashSet::new();
        let mut kept = HashSet::new();
        for space in edges.0.keys().flat_map(|(a, b)| [a, b]) {
            index.visits.step()?;
            if seen.insert(space) {
                if keep(space) {
                    kept.insert(space);
                }
                // A caller can cancel inside the selector.
                crate::runtime::check()?;
            }
        }
        drop(seen);
        if kept.is_empty() {
            return Ok(index);
        }

        // Ignoring guards can only add possible paths. Discard a space
        // only if no retained-to-retained walk could visit it.
        let forward = reachable(edges.0.keys().map(|(a, b)| (a, b)), &kept, &mut index.visits)?;
        let active = reachable(
            edges.0.keys().filter(|(a, _)| forward.contains(a)).map(|(a, b)| (b, a)),
            &kept,
            &mut index.visits,
        )?;
        for space in active.difference(&kept) {
            index.visits.step()?;
            index.pending.insert((*space).clone(), Vertex::default());
        }
        for (key, f) in &edges.0 {
            index.visits.step()?;
            if active.contains(&key.0) && active.contains(&key.1) {
                index.paths.0.insert(key.clone(), f.clone());
                index.update(key, 0, Some(f.clauses().len()));
            }
        }
        Ok(index)
    }

    // An edge may acquire or lose pieces when guards are absorbed. Only
    // the two endpoints change score. Self loops do not affect degree.
    fn update(&mut self, key: &Pair, old: usize, new: Option<usize>) {
        if key.0 == key.1 {
            return;
        }
        for (side, space) in [&key.0, &key.1].into_iter().enumerate() {
            let Some(v) = self.pending.get_mut(space) else { continue };
            self.order.remove(&v.score(space));
            v.degree[side] -= old;
            if let Some(n) = new {
                v.degree[side] += n;
                v.incident.insert(key.clone());
            } else {
                v.incident.remove(key);
            }
            self.order.insert(v.score(space));
        }
    }

    pub(super) fn detach(&mut self) -> Result<Option<(Space, Relation)>> {
        let Some((_, _, space)) = self.order.pop_first() else { return Ok(None) };
        let vertex = self.pending.remove(&space).unwrap();
        let mut local = self.paths.with_pieces(Pieces::new());
        for key in vertex.incident {
            self.visits.step()?;
            let f = self.paths.0.remove(&key).unwrap();
            self.update(&key, f.clauses().len(), None);
            local.0.insert(key, f);
        }
        if let Some((key, f)) = self.paths.0.remove_entry(&(space.clone(), space.clone())) {
            local.0.insert(key, f);
        }
        Ok(Some((space, local)))
    }

    pub(super) fn join(&mut self, via: Relation) -> Result<()> {
        for (key, f) in via.0 {
            self.visits.step()?;
            if let Some(known) = self.paths.0.get_mut(&key) {
                let old = known.clauses().len();
                known.union(&f);
                known.absorb();
                let new = known.clauses().len();
                self.update(&key, old, Some(new));
            } else {
                // Composition already absorbed redundant guards.
                self.update(&key, 0, Some(f.clauses().len()));
                self.paths.0.insert(key, f);
            }
        }
        Ok(())
    }

    pub(super) fn into_paths(self) -> Relation {
        self.paths
    }
}
