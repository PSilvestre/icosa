//! Prepare guards once for both ends of a collection of relations.
use crate::algebra::{COALESCE_PAIRS, Pieces, Relation, Set, Side, Space, rename};
use crate::runtime::Traversal;
use crate::solver::Formula;
use crate::{Result, invalid};
use std::borrow::Cow;
use std::sync::Arc;

/// Declared domains indexed by tuple space. An undeclared space has no points.
/// Each restriction keeps the parameters of both the scope and the operands.
#[derive(Clone, Debug)]
pub struct Scope {
    domains: Arc<Set>,
    outputs: Arc<Pieces<Space>>,
}

impl Scope {
    /// Prepare a union of tuple domains. A parameter-only context is not a tuple.
    pub fn new(domains: &Set) -> Result<Self> {
        domains.require_tuples()?;
        let mut visits = Traversal::default();
        let mut comparisons = COALESCE_PAIRS;
        let mut domains = domains.clone();
        let mut outputs = Pieces::new();
        for (space, points) in &mut domains.0 {
            visits.step()?;
            visits.add(points.clauses().len())?;
            // A branch inside another one would only split the operands.
            let mut branches = std::mem::take(points).canonical();
            branches.absorb_within(&mut comparisons);
            *points = branches.ordered();
            outputs.insert(space.clone(), rename(points, Side::Input, Side::Output));
        }
        visits.add(COALESCE_PAIRS - comparisons)?;
        Ok(Self { domains: Arc::new(domains), outputs: Arc::new(outputs) })
    }

    pub(crate) fn contains_space(&self, space: &Space) -> bool {
        self.domains.0.contains_key(space)
    }

    pub(super) fn spaces(&self) -> impl ExactSizeIterator<Item = &Space> {
        self.domains.spaces()
    }

    pub(super) fn covers(&self, candidates: &Set) -> Result<bool> {
        candidates.is_subset(&self.domains)
    }

    pub(super) fn selected(&self, retain: impl Fn(&Space) -> bool) -> Result<Self> {
        let mut domains = self.domains.with_pieces(Pieces::new());
        let mut outputs = Pieces::new();
        let mut visits = Traversal::default();
        for (space, f) in &self.domains.0 {
            visits.step()?;
            if retain(space) {
                domains.0.insert(space.clone(), f.clone());
                outputs.insert(space.clone(), self.outputs[space].clone());
            }
        }
        Ok(Self { domains: Arc::new(domains), outputs: Arc::new(outputs) })
    }

    pub(super) fn declared(&self, space: &Space) -> &Formula {
        &self.domains.0[space]
    }

    pub(super) fn scoped_reads(&self, reads: &Relation) -> Result<Relation> {
        if reads.0.keys().any(|(a, b)| !self.contains_space(a) || !self.contains_space(b)) {
            return Err(invalid("undeclared read endpoint"));
        }
        self.restrict(reads)
    }

    /// Keep only pairs whose two endpoints belong to the declared domains.
    pub fn restrict(&self, pairs: &Relation) -> Result<Relation> {
        pairs.restrict_with(&self.domains, &[], |b| self.outputs.get(b).map(Cow::Borrowed))
    }

    /// Outputs reached from `seeds` with both endpoints in scope. Apply output
    /// guards after eliminating the inputs, without constructing a restricted relation.
    pub fn image(&self, pairs: &Relation, seeds: &Set) -> Result<Set> {
        let active = self.intersect(seeds)?;
        let reached = pairs
            .project_endpoint(Side::Input, Some(&active), |target| self.contains_space(target))?;
        self.intersect(&reached)
    }

    pub(super) fn intersect(&self, points: &Set) -> Result<Set> {
        points.transform(&self.domains.1, |space, f| {
            let guard = self.domains.0.get(space)?;
            let mut budget = COALESCE_PAIRS;
            Some(f.clip(&[guard], &mut budget))
        })
    }
}
