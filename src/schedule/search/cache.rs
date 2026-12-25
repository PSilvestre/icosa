//! The range depends only on a scoped formula and the projected expression.
//! Labels, statement ranks, preference weights and offset bounds are external.
use super::{Affine, Formula, Result, gap};
use crate::Relation;
use crate::algebra::{Identity, PairView, PieceMap, Space};
use crate::runtime;
use crate::solver::Bounds;
use std::collections::{BTreeMap, BTreeSet};

type Ranges = PieceMap<Option<Bounds>>;

/// Reuse distances only for identical scoped clauses and affine differences.
/// Empty and unbounded projections are exact results too. Only a checked solve
/// replaces the working set. Feasibility, scoring and ties are recomputed.
#[derive(Default)]
pub struct SharedCache {
    distances: BTreeMap<Affine, Ranges>,
}

impl SharedCache {
    fn get(&self, f: &Formula, d: &Affine) -> Option<&Option<Bounds>> {
        self.distances.get(d)?.get(f)
    }

    /// Whether the range is held here, copying it from `old` if needed.
    fn reuse(&mut self, old: &Self, f: &Formula, d: &Affine) -> bool {
        self.get(f, d).is_some()
            || old.distances.get(d).is_some_and(|known| {
                self.distances.entry(d.clone()).or_default().adopt(known, f).is_some()
            })
    }
}

#[derive(Default)]
pub(super) struct Projections<'a> {
    pub(super) previous: Option<&'a SharedCache>,
    pub(super) next: SharedCache,
}

pub(super) type Distance<'a> = (&'a Space, &'a Space, &'a Formula, Option<Bounds>, Affine);

impl Projections<'_> {
    pub(super) fn ranges<'a>(
        &mut self,
        pairs: &'a Relation,
        slope: &[i64],
    ) -> Result<Vec<Distance<'a>>> {
        let count = pairs.pair_views().len();
        // With a cache, prove each distinct distance once, including identical links
        // within one parallel batch. Results are consumed in statement order.
        let mut pending = BTreeSet::new();
        let mut jobs = Vec::with_capacity(count);
        for PairView { source: a, target: b, points: f } in pairs.pair_views() {
            let d = gap(slope, a, b);
            let known = self.previous.is_some_and(|old| {
                self.next.reuse(old, f, &d)
                    || (count > 1 && !pending.insert((d.clone(), Identity::of(f))))
            });
            jobs.push((a, b, f, d, known));
        }
        let proofs = runtime::map(jobs.into_iter(), |(a, b, f, d, known)| {
            let proved = (!known).then(|| f.image_bounds(&d)).transpose()?;
            Ok((a, b, f, d, proved))
        })?;
        let read = |(a, b, f, d, proved): (_, _, _, Affine, Option<Option<Bounds>>)| {
            let Some(bounds) = proved else {
                let bounds = self.next.get(f, &d).unwrap().clone();
                return (a, b, f, bounds, d);
            };
            if self.previous.is_some() {
                self.next.distances.entry(d.clone()).or_default().insert(f, bounds.clone());
            }
            (a, b, f, bounds, d)
        };
        Ok(proofs.into_iter().map(read).collect())
    }
}
