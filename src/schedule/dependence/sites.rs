use crate::schedule::Times;
use crate::{Relation, Result, Set, invalid};

/// A functional contraction from access sites to statement instances.
pub(super) struct Sites<'a>(Option<(&'a Relation, Times)>);

impl<'a> Sites<'a> {
    pub(super) fn new(
        sites: &'a Relation,
        phases: &Relation,
        domain: &Set,
        events: &Set,
    ) -> Result<Self> {
        if sites.pair_views().next().is_none() && phases.pair_views().next().is_none() {
            if !events.is_subset(domain)? {
                return Err(invalid("access outside program domain"));
            }
            return Ok(Self(None));
        }
        events.check_finite_events()?;
        if !sites.domain()?.is_equal(events)?
            || !sites.is_single_valued()?
            || !sites.range()?.is_subset(domain)?
            || !phases.domain()?.is_equal(events)?
        {
            return Err(invalid("expected one instance and one phase per access event"));
        }
        Ok(Self(Some((sites, Times::from_maps([phases])?))))
    }

    /// The pairs of distinct instances that own the events of `pairs`.
    pub(super) fn external(&self, pairs: Relation) -> Result<Relation> {
        let Some((sites, _)) = &self.0 else { return Ok(pairs) };
        let owners = sites.reverse().then(&pairs)?.then(sites)?;
        owners.difference(&owners.domain()?.identity()?)
    }

    pub(super) fn earlier(
        &self,
        pairs: &Relation,
        compare: impl FnOnce(&Relation) -> Result<Relation>,
    ) -> Result<Relation> {
        let Some((sites, phases)) = &self.0 else { return compare(pairs) };
        let outer = compare(&self.external(pairs.clone())?)?;
        // Restrict both sides of the pullback. Many independent access
        // sites can have a single owner.
        let owners = sites.by_source()?;
        let later = sites.then(&outer)?.by_source()?;
        let mut ordered = Vec::new();
        for (a, b, pair) in pairs.by_space() {
            let target = owners[b].reverse();
            let same = owners[a].then(&target)?.intersection(&pair)?;
            ordered.push(phases.ordered(&same, None)?);
            if let Some(after) = later.get(a) {
                ordered.push(after.then(&target)?.intersection(&pair)?);
            }
        }
        Ok(ordered.into_iter().collect())
    }
}
