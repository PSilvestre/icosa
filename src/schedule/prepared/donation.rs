//! Index reads by physical version space, retaining distinct access identities.
use super::{OrderFailure, OrderWitness, Times};
use crate::algebra::Identity;
use crate::runtime::Traversal;
use crate::solver::Formula;
use crate::{Name, Relation, Result, Set, Space, invalid};
use std::collections::{BTreeMap, BTreeSet};

// A read is exempt only if it belongs exclusively to the selected port.
// None means at least two ports read identical pairs.
type Readers<'a, Id> = BTreeMap<(&'a Space, Identity<'a>), (Option<Id>, &'a Formula)>;

/// A complete inventory of reads of physical versions. An access ID identifies
/// one reader port, including all its guarded alternatives. Distinct ports must
/// have distinct IDs even if their relations are identical. Resolve aliases and
/// asynchronous completion events before constructing the inventory.
///
/// ```
/// use icosa::schedule::{DonationCheck, StorageAnalysis, Times};
/// let versions = "{ Buffer[i] : 0<=i<8 }".parse()?;
/// let update = "{ U[i] -> Buffer[i] : 0<=i<8 }".parse()?;
/// let view = "{ V[i] -> Buffer[i] : 0<=i<8 }".parse()?;
/// let storage = StorageAnalysis::new(&versions, [(0, &update), (1, &view)])?;
/// let donation = storage.donation(0)?.unwrap();
/// let direct = "{ V[i] -> U[i] : 0<=i<4 }".parse()?;
/// let remaining = donation.required_orders(&direct)?;
/// assert!(remaining.is_equal(&"{ V[i] -> U[i] : 4<=i<8 }".parse()?)?);
/// let times = Times::from_maps([&"{ V[i] -> [i,0]; U[i] -> [i,1] }".parse()?])?;
/// assert_eq!(donation.check(&times)?, DonationCheck::Safe);
/// # Ok::<(), icosa::Error>(())
/// ```
pub struct StorageAnalysis<'a, Id> {
    accesses: BTreeMap<Id, &'a Relation>,
    readers: BTreeMap<&'a Space, Readers<'a, Id>>,
    parameters: Vec<Name>,
}

/// A nonempty one-to-one access and the orders needed to make it the final
/// reader of each version it touches. Reuse this across proposed schedules.
#[derive(Debug)]
pub struct Donation<'a> {
    candidate: &'a Relation,
    orders: Relation,
}

/// Whether this schedule permits overwriting the donated versions.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DonationCheck {
    /// Every other read finishes before the corresponding overwrite.
    Safe,
    /// An overwrite or competing use has no scheduled time.
    MissingClock,
    /// A competing read is late, tied or unordered with the overwrite.
    Conflict(OrderWitness),
}

impl<'a, Id: Copy + Ord> StorageAnalysis<'a, Id> {
    /// Check every access against the declared versions. A donation may
    /// consume a subset of this inventory. Use [`last_reader_orders`](crate::schedule::last_reader_orders)
    /// to require coverage of a specific, independently supplied set.
    pub fn new(
        versions: &Set,
        reads: impl IntoIterator<Item = (Id, &'a Relation)>,
    ) -> Result<Self> {
        let mut storage = Self::from_reads(reads)?;
        if !versions.covers_ranges(storage.accesses.values().copied(), &mut Traversal::default())? {
            return Err(invalid("read of an undeclared physical version"));
        }
        storage.parameters = crate::algebra::aligned(&storage.parameters, versions.parameters());
        Ok(storage)
    }

    /// Use the versions named by the reads when no independent inventory is
    /// required. No range projection is needed. Duplicate IDs are invalid.
    pub fn from_reads(reads: impl IntoIterator<Item = (Id, &'a Relation)>) -> Result<Self> {
        let mut accesses = BTreeMap::new();
        let mut readers = BTreeMap::<_, Readers<Id>>::new();
        let mut parameters = BTreeSet::new();
        let mut visits = Traversal::default();
        for (id, read) in reads {
            visits.step()?;
            if accesses.insert(id, read).is_some() {
                return Err(invalid("duplicate storage access ID"));
            }
            parameters.extend(read.parameters().iter().copied());
            for pair in read.pair_views() {
                visits.add(1 + pair.points.clauses().len())?;
                readers
                    .entry(pair.target)
                    .or_default()
                    .entry((pair.source, Identity::of(pair.points)))
                    .and_modify(|(owner, _)| *owner = None)
                    .or_insert((Some(id), pair.points));
            }
        }
        Ok(Self { accesses, readers, parameters: parameters.into_iter().collect() })
    }

    /// Exclude only the selected port. An empty, multivalued or noninjective
    /// candidate yields `None`. Unknown IDs and solver failures are errors.
    pub fn donation(&self, id: Id) -> Result<Option<Donation<'a>>> {
        let &candidate = self.accesses.get(&id).ok_or_else(|| invalid("unknown storage access"))?;
        if candidate.is_empty()? || !super::bijection(candidate, None)? {
            return Ok(None);
        }
        let targets = candidate.pair_views().map(|p| p.target).collect::<BTreeSet<_>>();
        let mut pieces = BTreeMap::<_, Formula>::new();
        let mut visits = Traversal::default();
        for space in targets {
            for (&(reader, _), &(owner, points)) in &self.readers[space] {
                visits.step()?;
                if owner != Some(id) {
                    pieces.entry((reader.clone(), space.clone())).or_default().union(points);
                }
            }
        }
        let competing = Relation::derived(pieces, &self.parameters);
        let orders = competing.then(&candidate.reverse())?;
        Ok(Some(Donation { candidate, orders }))
    }
}

impl Donation<'_> {
    /// Strict orders still needed before scheduling. Supply only pairs already
    /// guaranteed by the program. No transitive closure is assumed.
    pub fn required_orders(&self, guaranteed: &Relation) -> Result<Relation> {
        self.orders.difference(guaranteed)
    }

    /// Check the full obligations independently of any previous subtraction.
    /// Even an overwrite with no competitors needs a clock. The original
    /// dependences and backend eligibility must already hold.
    pub fn check(&self, order: &Times) -> Result<DonationCheck> {
        let writers = self.candidate.pair_views().map(|p| (p.source, p.points));
        if !order.covers(writers)? {
            return Ok(DonationCheck::MissingClock);
        }
        match order.counterexample(&self.orders)? {
            None => Ok(DonationCheck::Safe),
            Some(w) if w.reason == OrderFailure::MissingClock => Ok(DonationCheck::MissingClock),
            Some(w) => Ok(DonationCheck::Conflict(w)),
        }
    }
}
