//! Retain the accessed location until all intervening writes are resolved.
mod wrapped;

pub use wrapped::Wrapped;

use super::{Pieces, Relation, Set, Side, Union, aligned, swap};
use crate::runtime::Traversal;
use crate::solver::Formula;
use crate::{Result, invalid};

/// Last writers over all serializations and subsets of optional writes.
///
/// Sources are writer -> [reader -> location], or writer -> reader after
/// [`Self::projected`]. All other results are reader -> location. An absent
/// source can mean either an incoming value or a preceding kill, possibly
/// in different serializations.
#[derive(Clone, Debug, PartialEq)]
pub struct Flow {
    pub must: Relation,
    /// Includes definite sources.
    pub may: Relation,
    /// No earlier write can supply this access.
    pub no_source: Relation,
    /// Some serialization and optional-write selection leaves this access without a source.
    pub may_no_source: Relation,
    /// The access may need the value present on entry.
    pub incoming: Relation,
    /// A kill may be the last preceding effect at this location.
    pub killed: Relation,
}

impl Set {
    pub(crate) fn check_finite_events(&self) -> Result<()> {
        for (event, f) in &self.0 {
            let axes = Side::Input.vars(event.arity()).collect::<Vec<_>>();
            if f.infinite_fibers(&axes)?.sample()?.is_some() {
                return Err(crate::Error::Unbounded);
            }
        }
        Ok(())
    }
}

impl Relation {
    pub(crate) fn check_strict_order(&self) -> Result<()> {
        if self.has_fixed_point()? || !self.then(self)?.is_subset(self)? {
            return Err(invalid("expected a strict transitive order"));
        }
        Ok(())
    }
}

impl Flow {
    /// Last writers in a strict total order. Supply all transitive pairs.
    /// Every parameter binding must have finitely many events.
    pub fn compute(
        access: &Relation,
        must: &Relation,
        optional: &Relation,
        before: &Relation,
    ) -> Result<Self> {
        Self::external(access, must, optional, &Relation::default(), before, true)
    }

    /// Supply the complete strict partial order on the accessed events.
    /// Each parameter assignment must have finitely many events. Reads
    /// precede writes and kills at the same event.
    pub fn partial(
        access: &Relation,
        must: &Relation,
        optional: &Relation,
        kills: &Relation,
        before: &Relation,
    ) -> Result<Self> {
        Self::external(access, must, optional, kills, before, false)
    }

    fn external(
        access: &Relation,
        must: &Relation,
        optional: &Relation,
        kills: &Relation,
        before: &Relation,
        total: bool,
    ) -> Result<Self> {
        let effects = Relation::union_all([must, optional, kills]);
        let events = access.domain()?.union(&effects.domain()?);
        events.check_finite_events()?;
        let order = before.restrict(&events, &events)?;
        order.check_strict_order()?;
        let conflicts = ConflictOrder::new(&effects, access, |pairs| pairs.intersection(&order))?;
        if total && !conflicts.ambiguous.is_empty()? {
            return Err(invalid("expected a total order on conflicting accesses"));
        }
        conflicts.resolve(access, must, optional, kills)
    }

    /// Compare reaching definitions on the original read sites only.
    pub(crate) fn same_sources(&self, other: &Self, reads: &Relation) -> Result<bool> {
        let sites = Wrapped::new(reads)?;
        Ok(self.must.is_equal(&sites.sources(&other.must)?)?
            && self.may.is_equal(&sites.sources(&other.may)?)?)
    }

    /// Possible writer-to-reader edges without the location coordinate.
    pub(crate) fn read_after_write(&self) -> Result<Relation> {
        self.may.project_access(Side::Output)
    }

    /// The must and may sources without the location, as `writer -> reader` pairs.
    pub fn projected(&self) -> Result<(Relation, Relation)> {
        Ok((self.must.project_access(Side::Output)?, self.read_after_write()?))
    }
}

/// A strict order restricted to pairs that touch a common location.
pub(crate) struct ConflictOrder {
    before: Relation,
    pub(crate) ambiguous: Relation,
    pub(crate) visited_pairs: usize,
    possible: Option<Relation>,
}

impl ConflictOrder {
    pub(crate) fn new(
        writes: &Relation,
        reads: &Relation,
        compare: impl FnOnce(&Relation) -> Result<Relation>,
    ) -> Result<Self> {
        let pairs = conflicts(writes, reads)?;
        let mut before = compare(&pairs)?;
        before.0.retain(|_, f| !f.clauses().is_empty());
        let ambiguous = unordered(&pairs, &before)?;
        let possible = (!ambiguous.0.is_empty()).then(|| before.union(&ambiguous));
        Ok(Self { before, ambiguous, visited_pairs: pairs.0.len(), possible })
    }
}

// Filter each contribution before materializing the symmetric relation.
// A shared array name alone need not imply any overlapping locations.
fn conflicts(writes: &Relation, reads: &Relation) -> Result<Relation> {
    let identity = writes.domain()?.identity()?;
    let touches = writes.union(reads).reverse();
    let mut pairs = Union(Pieces::new(), touches.1.clone());
    writes.first_composed(&touches, |a, b, mut overlap| {
        let key = (a.clone(), b.clone());
        if let Some(same) = identity.0.get(&key) {
            overlap = overlap.minus(same)?;
        }
        if overlap.sample()?.is_some() {
            pairs.0.entry((b.clone(), a.clone())).or_default().append(overlap.rename(swap));
            pairs.0.entry(key).or_default().append(overlap);
        }
        Ok(None::<()>)
    })?;
    pairs.0.values_mut().for_each(Formula::absorb);
    Ok(pairs)
}

// Both directions are present. Take the complement once per pair of spaces
// without constructing a second copy of the complete conflict relation.
fn unordered(pairs: &Relation, before: &Relation) -> Result<Relation> {
    let mut out = Union(Pieces::new(), aligned(&pairs.1, &before.1));
    let mut visits = Traversal::default();
    let ordered = super::lookup(&before.0, pairs.0.len())?;
    for (key @ (a, b), both) in &pairs.0 {
        visits.step()?;
        if a > b {
            continue;
        }
        let reverse = (b.clone(), a.clone());
        let mut rest = both.clone();
        if let Some(ordered) = ordered(key) {
            rest = rest.minus(ordered)?;
        }
        if let Some(ordered) = ordered(&reverse) {
            rest = rest.minus(&ordered.rename(swap))?;
        }
        if !rest.clauses().is_empty() {
            if a != b {
                out.0.insert(reverse, rest.rename(swap));
            }
            out.0.insert(key.clone(), rest);
        }
    }
    Ok(out)
}

impl ConflictOrder {
    pub(crate) fn resolve(
        &self,
        access: &Relation,
        must: &Relation,
        optional: &Relation,
        kills: &Relation,
    ) -> Result<Flow> {
        let reads = Wrapped::new(access)?;
        let after = self.before.reverse();
        if self.ambiguous.0.is_empty() && optional.0.is_empty() && kills.0.is_empty() {
            return ordered_writes(&reads, access, must, &after);
        }

        let possibly_after = self.possible.as_ref().map(Relation::reverse);
        let possibly_after = possibly_after.as_ref().unwrap_or(&after);
        let writes = must.union(optional);
        if !kills.intersection(&writes)?.is_empty()? {
            return Err(invalid("kill and write at the same access"));
        }
        let effects = writes.union(kills).domain()?;
        let definite = reads.candidates(must, &after)?;
        let possible = reads.candidates(&writes, possibly_after)?;
        let erased = reads.candidates(kills, possibly_after)?;
        let forced = definite.union(&reads.candidates(kills, &after)?);
        // A guaranteed source admits no possible intervening effect. A
        // possible source only needs to exclude forced intervening effects.
        let threats =
            possible.union(&erased).then(&possibly_after.restrict(&effects, &effects)?)?;
        let shadowed = forced.then(&after.restrict(&effects, &effects)?)?;
        let potential = possible.difference(&shadowed)?;
        let lost = erased.difference(&shadowed)?;
        let incoming = reads.missing(access, &forced)?;
        let killed = reads.unwrap(&lost.domain()?)?;
        Ok(Flow {
            must: definite.difference(&threats)?.reverse(),
            may: potential.reverse(),
            no_source: reads.missing(access, &potential)?,
            may_no_source: incoming.union(&killed),
            incoming,
            killed,
        })
    }

    /// Mutations followed by a definite overwrite at an observed location.
    pub(crate) fn shadowed(&self, observed: &Relation) -> Result<Relation> {
        self.before.then(observed)
    }

    /// Anti and output dependences use the same last-writer query in
    /// reverse, treating kills as writes. Return reader -> next mutation.
    pub(crate) fn next_mutations(
        &self,
        access: &Relation,
        definite: &Relation,
        all: &Relation,
    ) -> Result<Relation> {
        let reads = Wrapped::new(access)?;
        let possible = reads.candidates(all, self.possible.as_ref().unwrap_or(&self.before))?;
        if possible.0.is_empty() {
            return Ok(possible);
        }
        let forced = reads.candidates(definite, &self.before)?;
        let blocked = forced.then(&self.before.restrict_range(&all.domain()?)?)?;
        possible.difference(&blocked)?.project_access(Side::Input)
    }
}

// With only definite writes and no unordered conflicts, each location
// has exactly one last writer or takes its value from entry. All legal
// serializations agree, even when unrelated events remain unordered.
fn ordered_writes(
    reads: &Wrapped,
    access: &Relation,
    writes: &Relation,
    after: &Relation,
) -> Result<Flow> {
    let candidates = reads.candidates(writes, after)?;
    let incoming = reads.missing(access, &candidates)?;
    let events = writes.domain()?;
    let mutations = after.restrict(&events, &events)?;
    let last = if mutations.0.is_empty() {
        candidates.reverse()
    } else {
        candidates.difference(&candidates.then(&mutations)?)?.reverse()
    };
    Ok(Flow {
        must: last.clone(),
        may: last,
        no_source: incoming.clone(),
        may_no_source: incoming.clone(),
        killed: Relation::default().align_params(incoming.parameters())?,
        incoming,
    })
}
