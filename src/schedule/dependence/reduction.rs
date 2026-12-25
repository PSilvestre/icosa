//! Privatize an isolated fold with pure contributions. No algebraic law
//! follows from an operator's name, including floating-point addition.
use super::{Accesses, Problem, Rule, Schedule};
use crate::schedule::prepared::bijection;
use crate::{Name, Relation, Result, Set, invalid};

/// Permissions supplied by the owner of the statement bodies.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Law {
    /// Preserve the original expression, including its parentheses.
    #[default]
    Strict,
    /// Reassociate contiguous groups, preserving operand order.
    Associative,
    /// Also permit a permutation of the operands.
    CommutativeMonoid,
}

/// Original reduction. The seed can differ from the identity. Each update
/// folds one pure contribution into one accumulator. Only the final reads
/// may observe its value. Relations map statement instances to locations.
pub struct Reduction {
    pub operator: Name,
    pub identity: Name,
    pub law: Law,
    pub seed: Relation,
    pub updates: Relation,
    pub final_reads: Relation,
}

/// Private storage assignment. Reset writes the identity. Update instances
/// are unchanged except for their accumulator. Combine folds a completed
/// partial into the result determined by its contributing updates.
pub struct Partials {
    pub reset: Relation,
    pub updates: Relation,
    pub combine: Relation,
}

fn distinct_roles(roles: &[&Relation]) -> Result<Set> {
    let mut domain = Set::default();
    for role in roles {
        let added = role.domain()?;
        if !domain.intersection(&added)?.is_empty()? {
            return Err(invalid("overlapping reduction roles"));
        }
        domain = domain.union(&added);
    }
    Ok(domain)
}

impl Reduction {
    /// Derive a new scheduling problem from a checked original schedule map.
    /// Keep all explicit rules. Only the fold's implicit recurrence changes.
    /// Each partial follows source order. Combine in order of first use.
    /// The caller implements the indicated operator and identity at each site.
    pub fn privatize(
        &self,
        original: &Problem,
        schedule_map: &Relation,
        partials: &Partials,
    ) -> Result<Problem> {
        if self.law == Law::Strict
            || self.operator == Name::ANONYMOUS
            || self.identity == Name::ANONYMOUS
        {
            return Err(invalid(
                "privatization needs an operator, identity and permission to reassociate",
            ));
        }
        let source = self.check_source(original, schedule_map)?;
        let Partials { reset, updates, combine } = partials;
        let domain = distinct_roles(&[&self.seed, reset, updates, combine, &self.final_reads])?;
        let cells = updates.range()?;
        let updaters = updates.reverse();
        let destinations = updaters.then(&self.updates)?;
        if !updates.domain()?.is_equal(&self.updates.domain()?)?
            || !updates.is_single_valued()?
            || !destinations.is_single_valued()?
            || !cells.intersection(&self.seed.range()?)?.is_empty()?
            || !bijection(reset, Some(&cells))?
            || !bijection(combine, Some(&cells))?
        {
            return Err(invalid(
                "expected one private cell per group with one reset and one combine",
            ));
        }

        // Restrict the original order to each private accumulator.
        let same = self.updates.then(&self.updates.reverse())?;
        let earlier = source.times().ordered(&same, None)?;
        let local = earlier.intersection(&updates.then(&updaters)?)?;
        let members = combine.then(&updaters)?;
        let first = members.difference(&members.restrict_range(&local.range()?)?)?;
        let merges = first.then(&earlier)?.then(&first.reverse())?;
        if self.law == Law::Associative {
            let projected = members.then(&earlier)?.then(&members.reverse())?;
            if !projected.is_subset(&merges.union(&members.domain()?.identity()?))? {
                return Err(invalid("interleaved partials require permission to permute operands"));
            }
        }

        // Reference execution ordered by phase per result. Freeze only the
        // actual conflicting effects, so unrelated partials can overlap.
        let combines = combine.then(&destinations)?;
        let starts = self.seed.union(&reset.then(&destinations)?).union(&self.updates);
        let before = Relation::union_all([
            &local,
            &merges,
            &reset.then(&updaters)?,
            &starts.then(&combines.reverse())?,
            &starts.union(&combines).then(&self.final_reads.reverse())?,
        ]);
        let accesses = Accesses {
            reads: Relation::union_all([updates, combine, &combines, &self.final_reads]),
            must_writes: Relation::union_all([&self.seed, reset, updates, &combines]),
            exit: self.seed.range()?,
            ..Accesses::default()
        };
        let effects = accesses.analyze_order(&domain, &before)?.problem()?;
        let required = Rule::before("reduction", effects.channel(crate::Kind::Before));
        Problem::new(domain, original.rules().iter().cloned().chain([required]))
    }

    fn check_source(&self, original: &Problem, map: &Relation) -> Result<Schedule> {
        let source = Schedule::from_map(original.clone(), map)?;
        let order = source.times();
        let domain = distinct_roles(&[&self.seed, &self.updates, &self.final_reads])?;
        let outputs = self.final_reads.range()?;
        if !original.domain().is_equal(&domain)? {
            return Err(invalid("expected the original problem domain"));
        }
        if !bijection(&self.seed, Some(&outputs))?
            || !self.updates.is_single_valued()?
            || !self.updates.range()?.is_subset(&outputs)?
            || !order.guarantees(&self.seed.then(&self.updates.reverse())?)?
            || !order
                .guarantees(&self.seed.union(&self.updates).then(&self.final_reads.reverse())?)?
        {
            return Err(invalid(
                "expected initialization, accumulation and final reads in source order",
            ));
        }
        Ok(source)
    }
}
