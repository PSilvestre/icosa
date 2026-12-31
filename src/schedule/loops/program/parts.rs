//! The statements inside a node.
use super::context::Context;
use super::{LoopRange, all};
use crate::algebra::{Floor, Side};
use crate::name::Var;
use crate::schedule::loops::partial::{Fragment, is_quotient};
use crate::schedule::{Level, Schedule};
use crate::solver::{Atom, Clause, Formula, known};
use crate::{Affine, Int, Name, Result};
use num_integer::Integer;
use num_traits::One;
use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};

/// The instances of one statement that run at a node.
#[derive(Clone)]
pub(super) struct Part {
    pub(super) name: Name,
    pub(super) arity: usize,
    /// The instances, as tests of the coordinates and the enclosing indices.
    pub(super) guard: Formula,
    /// Every level, also those that enclosing nodes bind. Together they order all instances.
    pub(super) levels: Vec<Level>,
    /// The coordinates that no enclosing node binds, in order. Quotients of the levels come last.
    pub(super) free: Vec<Var>,
    /// The marks around it, each with the level where it starts.
    pub(super) marks: Vec<(usize, Name)>,
}

impl Part {
    /// Whether the enclosing nodes give the level one value.
    pub(super) fn is_fixed(&self, depth: usize) -> bool {
        self.levels
            .get(depth)
            .is_some_and(|level| level.value.variables().all(|x| !self.free.contains(&x)))
    }

    /// The free coordinate that equals the level. After the last level, the next free one.
    pub(super) fn coordinate(&self, depth: usize) -> Option<Var> {
        let Some(level) = self.levels.get(depth) else { return self.free.first().copied() };
        let equal = |x: &Var| {
            !is_quotient(*x, self.arity)
                && level.divisor.is_one()
                && level.value == Affine::variable(*x)
        };
        self.free.iter().copied().find(equal)
    }

    /// Whether both are parts of one statement whose levels are equal from `depth` on.
    pub(super) fn is_twin(&self, other: &Self, depth: usize) -> bool {
        (self.name, self.arity) == (other.name, other.arity)
            && self.levels.get(depth..) == other.levels.get(depth..)
            && self.marks == other.marks
    }

    /// The tests that a loop with the values in `tests` leaves to its body, for each clause that
    /// can hold there.
    pub(super) fn later(&self, tests: &Formula, context: &Context) -> Result<BTreeSet<Clause>> {
        let mut later = BTreeSet::new();
        for row in self.guard.clauses() {
            if !context.allows(&tests.and(&Formula::all(row.iter().cloned()))?)? {
                continue;
            }
            // The locals that depend on a free coordinate.
            let mut inner: BTreeSet<Var> = self.free.iter().copied().collect();
            let reads =
                |atom: &Atom, inner: &BTreeSet<Var>| atom.0.variables().any(|x| inner.contains(&x));
            loop {
                let known = inner.len();
                for atom in row.iter().filter(|atom| reads(atom, &inner)).collect::<Vec<_>>() {
                    inner.extend(atom.0.variables().filter(|x| x.is_local()));
                }
                if inner.len() == known {
                    break;
                }
            }
            let (mut body, outer): (Clause, Clause) =
                row.iter().cloned().partition(|atom| reads(atom, &inner));
            let has_local = |atom: &Atom| atom.0.variables().any(Var::is_local);
            let outer: Clause = outer.into_iter().filter(has_local).collect();
            if !outer.is_empty()
                && context.allows(&tests.minus(&Formula::all(outer.iter().cloned()))?)?
            {
                body.extend(outer);
            }
            later.insert(body);
        }
        Ok(later)
    }

    /// Whether a coordinate has no binding yet.
    pub(super) fn is_open(&self) -> bool {
        self.free.iter().any(|&x| !is_quotient(x, self.arity))
    }

    /// Bind `x`, the value of level `depth` or a coordinate. The coordinates determine the
    /// quotients, so after the last one only those that later levels read stay free.
    pub(super) fn bind(&mut self, x: Var, depth: usize) -> Result<()> {
        self.free.retain(|&y| y != x);
        if !self.is_open() {
            let later =
                self.levels.iter().skip(depth + 1).flat_map(|level| level.value.variables());
            let later: BTreeSet<_> = later.collect();
            let (read, unread): (_, Vec<_>) =
                std::mem::take(&mut self.free).into_iter().partition(|x| later.contains(x));
            self.free = read;
            if !unread.is_empty() {
                self.guard = std::mem::take(&mut self.guard).project(unread)?;
            }
        }
        Ok(())
    }

    /// Ranges of `x` that cover its values at the enclosing indices. The call tests the rest.
    pub(super) fn ranges(&self, x: Var) -> Result<Vec<LoopRange>> {
        let outer = |x: Var| Side::Temporary.index(x).is_some();
        let spans = self.guard.envelope(x, &self.free, outer)?.into_iter();
        spans.map(|s| LoopRange::new(s.lower, s.upper, s.residue, s.rest)).collect()
    }

    /// The enclosing indices where an instance exists whose index `x` passes `tests`.
    pub(super) fn present(&self, tests: &Formula, x: Option<Var>) -> Result<Cow<'_, Formula>> {
        let guard = if tests.clauses() == [Clause::new()] {
            Cow::Borrowed(&self.guard)
        } else {
            Cow::Owned(self.guard.and(tests)?)
        };
        let mut hidden = self.free.iter().copied().chain(x).peekable();
        if hidden.peek().is_none() {
            return Ok(guard);
        }
        guard.into_owned().project(hidden).map(Cow::Owned)
    }

    /// The same as conjunctions, each with its floors.
    pub(super) fn runs(
        &self,
        tests: &Formula,
        x: Option<Var>,
    ) -> Result<Vec<(Vec<Floor>, Formula)>> {
        let pieces = self.present(tests, x)?.explicit_pieces(&[], self.arity)?.into_iter();
        Ok(pieces.map(|p| (p.floors().to_vec(), all(p.guards()))).collect())
    }
}

/// The enclosing indices where one of `parts` has an instance whose index `x` passes `tests`.
pub(super) fn present(parts: &[Part], tests: &Formula, x: Option<Var>) -> Result<Formula> {
    let mut present = Formula::default();
    for part in parts {
        present.append(part.present(tests, x)?.into_owned());
    }
    Ok(present)
}

/// Join the parts of one statement whose levels are equal from `depth` on.
pub(super) fn joined(parts: &[Part], depth: usize) -> Cow<'_, [Part]> {
    let twins = |(i, part): (usize, &Part)| parts[..i].iter().any(|old| old.is_twin(part, depth));
    if !parts.iter().enumerate().any(twins) {
        return parts.into();
    }
    let mut out: Vec<Part> = Vec::with_capacity(parts.len());
    for part in parts {
        match out.iter_mut().find(|old| old.is_twin(part, depth)) {
            Some(twin) => {
                twin.guard.append(part.guard.clone());
                // The clauses of one part can read quotients that the other one does not have.
                let free: BTreeSet<_> = twin.free.iter().chain(&part.free).copied().collect();
                twin.free = free.into_iter().collect();
            }
            None => out.push(part.clone()),
        }
    }
    out.into()
}

/// The groups of parts that run one after another at `depth`. `None` if a level varies, and
/// for one part after its last level.
pub(super) fn groups(parts: &[Part], depth: usize) -> Option<Vec<Vec<Part>>> {
    // No two instances agree on all levels, so at most one of several parts runs there.
    if parts.len() > 1 && parts.iter().all(|part| part.levels.len() <= depth) {
        return Some(parts.iter().map(|part| vec![part.clone()]).collect());
    }
    let mut groups = BTreeMap::<Int, Vec<Part>>::new();
    for part in parts {
        let level = part.levels.get(depth)?;
        let value = level.value.value()?.div_floor(&level.divisor);
        groups.entry(value).or_default().push(part.clone());
    }
    Some(groups.into_values().collect())
}

impl Schedule {
    /// One part for each entry with instances where `facts` hold and the parameters in `fixed`
    /// have these values.
    pub(super) fn parts(
        &self,
        fixed: &BTreeMap<Var, Affine>,
        facts: &Formula,
    ) -> Result<Vec<Part>> {
        let mut parts = Vec::new();
        for Fragment { entry, marks, .. } in self.fragments()? {
            let guard = entry.guard().replace(known(fixed));
            if !guard.intersects(facts)? {
                continue;
            }
            let level = |l: &Level| Level { value: l.value.replace(&known(fixed)), ..l.clone() };
            let levels = entry.levels().iter().map(level).collect();
            let (name, arity) = (entry.space().name(), entry.space().arity());
            let quotients = guard.variables().filter(|&x| is_quotient(x, arity));
            let quotients: BTreeSet<_> = quotients.collect();
            let free = Side::Input.vars(arity).chain(quotients).collect();
            parts.push(Part { name, arity, guard, levels, free, marks });
        }
        Ok(parts)
    }
}
