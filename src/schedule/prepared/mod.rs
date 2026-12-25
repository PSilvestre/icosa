//! Orders from external clocks, and the questions about storage that they answer.
mod donation;
mod storage;
use super::{Entry, OrderFailure, OrderWitness, Times};
use crate::algebra::{PairView, aligned};
use crate::runtime::Traversal;
use crate::solver::Formula;
use crate::{Relation, Result, Set, Space, invalid};
pub use donation::{Donation, DonationCheck, StorageAnalysis};
use std::borrow::Cow;
use std::collections::BTreeMap;
pub use storage::{Reuse, ReuseCheck, last_reader_orders};

// A physical version can have at most one owner. With an independent
// inventory every declared version must also have an owner.
pub(super) fn bijection(access: &Relation, versions: Option<&Set>) -> Result<bool> {
    if !access.is_single_valued()? || !access.is_injective()? {
        return Ok(false);
    }
    match versions {
        Some(required) => access.range()?.is_equal(required),
        None => Ok(true),
    }
}

impl Times {
    /// The lexicographic order of clocks with one common clock space. Equal times give no
    /// order. Restrict the clocks to the scheduled instances first.
    ///
    /// Several maps can give times to one statement. [`Error::Invalid`](crate::Error::Invalid)
    /// if they give an instance two different times.
    ///
    /// ```
    /// use icosa::schedule::{Fork, Times};
    /// let children = vec![vec!["A".into()], vec!["B".into()]];
    /// let fork = Fork { depth: 1, unordered: true, children };
    /// let clock = "{ A[i] -> [i,0]; B[i] -> [i,1] }".parse()?;
    /// let times = Times::from_maps([&clock])?.forked(&[fork])?;
    /// assert!(!times.guarantees(&"{ A[0] -> B[0] }".parse()?)?);
    /// assert!(times.guarantees(&"{ B[0] -> A[1] }".parse()?)?);
    /// # Ok::<(), icosa::Error>(())
    /// ```
    pub fn from_maps<'a>(maps: impl IntoIterator<Item = &'a Relation>) -> Result<Self> {
        let mut time = None;
        let mut parameters = Vec::new();
        let mut visits = Traversal::default();
        let mut clocks = BTreeMap::<&Space, Cow<'_, Formula>>::new();
        for map in maps {
            if map.pair_views().next().is_none() {
                visits.step()?;
            }
            visits.add(map.parameters().len())?;
            parameters = aligned(&parameters, map.parameters());
            for PairView { source, target, points } in map.pair_views() {
                visits.step()?;
                if *time.get_or_insert(target) != target {
                    return Err(invalid("expected one common clock space"));
                }
                if let Some(clock) = clocks.get_mut(source) {
                    visits.add(points.clauses().len())?;
                    clock.to_mut().union(points);
                } else {
                    clocks.insert(source, Cow::Borrowed(points));
                }
            }
        }
        let arity = time.map_or(0, Space::arity);
        let mut entries = Vec::with_capacity(clocks.len());
        for (space, clock) in clocks {
            visits.add(arity.saturating_add(clock.clauses().len().max(1)))?;
            entries.push(Entry::pinned(space.clone(), &clock, arity)?);
        }
        Ok(Self::new(entries)?.declare(&parameters))
    }
}
