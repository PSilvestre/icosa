//! Storage reuse and last-use questions under an accepted order.
//!
//! The caller has already checked the original data and lifecycle
//! dependences. These checks add only the obligations created by sharing a
//! cell or by donating a physical version.
use super::{OrderWitness, Times};
use crate::algebra::{PairView, aligned};
use crate::runtime::Traversal;
use crate::{Relation, Result, Set, invalid};
use std::collections::BTreeSet;

/// A proposed storage layout. Composition follows data from left to right.
///
/// Every query checks these preconditions and returns
/// [`Error::Invalid`](crate::Error::Invalid) on failure. `cells` is
/// single-valued and defined exactly on `writes`. Every read and cleanup
/// target is in `writes`. `in_place` is a subset of `reads`. Cleanup IDs are
/// unique.
#[derive(Clone, Copy, Debug)]
pub struct Reuse<'a> {
    /// Write instances that occupy a cell.
    pub writes: &'a Set,
    /// The single cell of each write.
    pub cells: &'a Relation,
    /// Each read mapped to the writes whose values it consumes.
    pub reads: &'a Relation,
    /// Read pairs performed by the overwriting instruction itself, which its
    /// semantics guarantee to happen before its own write. Only the
    /// obligation from that instruction to itself is waived.
    pub in_place: &'a Relation,
    /// Cleanup occurrences keyed by caller ID. Each maps releases to the
    /// writes whose values they release. Cleanups have no exemptions.
    pub cleanups: &'a [(usize, Relation)],
}

/// The outcome of [`Times::check_reuse`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ReuseCheck {
    /// The layout is safe. Lists the eligible cleanup IDs in caller order.
    Safe { cleanups: Vec<usize> },
    /// Some write has no clock.
    MissingClock,
    /// Two distinct writes share a cell without a guaranteed order.
    UnorderedWrites(OrderWitness),
    /// A read is not guaranteed to precede a later overwrite of its value.
    ReadConflict(OrderWitness),
}

impl Reuse<'_> {
    // Charge every cleanup to `visits`, including empty ones, so long lists
    // stay within the request budget.
    fn validate(&self, visits: &mut Traversal) -> Result<()> {
        if !self.cells.is_single_valued()? || !self.cells.domain()?.is_equal(self.writes)? {
            return Err(invalid("expected exactly one cell for each write"));
        }
        let accesses = std::iter::once(self.reads).chain(self.cleanups.iter().map(|(_, c)| c));
        if !self.writes.covers_ranges(accesses, visits)? {
            return Err(invalid("access to an unknown write"));
        }
        if !self.in_place.is_subset(self.reads)? {
            return Err(invalid("in-place reads must be reads"));
        }
        let mut ids = BTreeSet::new();
        for (id, _) in self.cleanups {
            visits.step()?;
            if !ids.insert(*id) {
                return Err(invalid("duplicate cleanup ID"));
            }
        }
        Ok(())
    }

    /// Pairs of writes sharing a cell, with and without identical pairs.
    fn sharing(&self) -> Result<(Relation, Relation)> {
        let same = self.cells.then(&self.cells.reverse())?;
        let distinct = same.difference(&self.writes.identity()?)?;
        Ok((same, distinct))
    }

    // Each read precedes every later overwrite of its value. Remove in-place
    // pairs from ordinary reads first, so other self conflicts remain.
    fn read_obligations(&self, later: &Relation) -> Result<Relation> {
        let ordinary = self.reads.difference(self.in_place)?.then(later)?;
        let in_place = self.in_place.then(later)?;
        let in_place = in_place.difference(&self.in_place.domain()?.identity()?)?;
        Ok(ordinary.union(&in_place))
    }

    /// Orders needed for this layout, given the intended write order.
    ///
    /// `cell_order` restricted to writes sharing a cell must be a strict,
    /// transitive and total order within each cell. Otherwise this returns
    /// [`Error::Invalid`](crate::Error::Invalid). The result contains the
    /// writer edges and the reader-before-overwrite obligations. If every
    /// cell provably holds finitely many writes for each parameter valuation,
    /// only immediate successors are returned. Otherwise all later pairs are.
    pub fn required_orders(&self, cell_order: &Relation) -> Result<Relation> {
        self.validate(&mut Traversal::default())?;
        let (same, distinct) = self.sharing()?;
        let order = cell_order.intersection(&same)?;
        order.check_strict_order()?;
        if !distinct.is_subset(&order.union(&order.reverse()))? {
            return Err(invalid("cell order leaves two writes to one cell unordered"));
        }
        let later = if same.infinite_fibers()?.is_empty()? {
            order.difference(&order.then(&order)?)?
        } else {
            order
        };
        Ok(later.union(&self.read_obligations(&later)?))
    }
}

impl Times {
    /// The first read that is not in order before a later overwrite of its value.
    fn read_conflict(&self, reads: &Relation, later: &Relation) -> Result<Option<OrderWitness>> {
        let names = aligned(reads.parameters(), later.parameters());
        reads.first_composed(later, |source, target, points| {
            let pair = PairView { source, target, points: &points };
            Ok(self.report(pair, self.failure(pair)?, &names))
        })
    }

    fn precedes_overwrites(&self, release: &Relation, later: &Relation) -> Result<bool> {
        let late = release.first_composed(later, |source, target, points| {
            self.failure(PairView { source, target, points: &points })
        })?;
        Ok(late.is_none())
    }

    /// Check a storage layout under this order.
    ///
    /// Assumes the original data dependences already hold. Distinct writes
    /// sharing a cell must be strictly ordered. Each read must precede every
    /// later write to its cell, except for an explicit in-place read by that
    /// overwriting instruction. Each cleanup is eligible iff it precedes every
    /// later write to the cell it releases. An ineligible cleanup is only
    /// omitted from the result. Malformed input is an error, see [`Reuse`].
    ///
    /// Only writes must have clocks. A read or cleanup without a clock is
    /// reported only where a later overwrite of its cell exists. Elsewhere
    /// sharing adds no obligation, and the accepted order already satisfies
    /// the data dependences of that read.
    pub fn check_reuse(&self, reuse: &Reuse<'_>) -> Result<ReuseCheck> {
        let mut visits = Traversal::default();
        reuse.validate(&mut visits)?;
        if !self.covers(reuse.writes.space_views())? {
            return Ok(ReuseCheck::MissingClock);
        }
        let (same, distinct) = reuse.sharing()?;
        if let Some(witness) = self.incomparable(&distinct)? {
            return Ok(ReuseCheck::UnorderedWrites(witness));
        }
        // Writes are covered and distinct pairs comparable, so `later` and its
        // reverse partition them. Strict order already excludes identity.
        let later = self.ordered(&same, None)?;
        // Without exemptions we can stop at the first conflicting composition.
        // Even an empty exemption can declare parameters needed in a witness.
        let undeclared = reuse.in_place.pair_views().next().is_none();
        let conflict = if undeclared && reuse.in_place.parameters().is_empty() {
            self.read_conflict(reuse.reads, &later)?
        } else {
            self.counterexample(&reuse.read_obligations(&later)?)?
        };
        if let Some(witness) = conflict {
            return Ok(ReuseCheck::ReadConflict(witness));
        }
        let mut cleanups = Vec::new();
        for (id, release) in reuse.cleanups {
            visits.step()?;
            if self.precedes_overwrites(release, &later)? {
                cleanups.push(*id);
            }
        }
        Ok(ReuseCheck::Safe { cleanups })
    }
}

/// Orders that make `candidate` the last use of each physical version.
///
/// `candidate` maps the proposed final reader to `versions`. It must be
/// single-valued, injective and cover exactly `versions`. `competing` maps
/// every other use to its versions. The caller excludes the exact candidate
/// access by port identity, since coordinates cannot distinguish ports. A
/// use in another port of the same instance remains a competitor, even with
/// identical coordinates, and then yields a strict self-pair that no order
/// satisfies. Malformed input is an [`Error::Invalid`](crate::Error::Invalid).
///
/// ```
/// use icosa::{Relation, last_reader_orders};
/// let orders = last_reader_orders(
///     &"{ Update[0] -> Block[0] }".parse()?,
///     &"{ ViewRead[1] -> Block[0]; SendDone[2] -> Block[0] }".parse()?,
///     &"{ Block[0] }".parse()?,
/// )?;
/// let expected: Relation = "{ ViewRead[1] -> Update[0]; SendDone[2] -> Update[0] }".parse()?;
/// assert!(orders.is_equal(&expected)?);
/// # Ok::<(), icosa::Error>(())
/// ```
pub fn last_reader_orders(
    candidate: &Relation,
    competing: &Relation,
    versions: &Set,
) -> Result<Relation> {
    if !super::bijection(candidate, Some(versions))? {
        return Err(invalid("expected one candidate access for each version"));
    }
    competing.then(&candidate.reverse())
}
