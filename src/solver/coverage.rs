//! Subtraction, coverage and restriction to a scope. Guards without locals go first,
//! because they need no definitions.
use super::definitions::{known, pinned};
use super::{
    Affine, Atom, Clause, Formula, MAX_PIECES, Test, difference, implies, joint_feasible,
    optional_proof, quantified, simplify,
};
use crate::runtime::{Meter, Traversal};
use crate::{Cap, Error, Int, Result};
use num_traits::Signed;
use std::collections::{BTreeMap, BTreeSet};
use std::slice;

const MAX_GUARDS: usize = 64;

/// The floors that all clauses of a right side can share while it is subtracted.
const SHARED_FLOORS: usize = 16;

// A counterexample must fail at least one test of each covering clause.
// When only one test remains, propagate its negation without splitting.
// Opposite bounds can then force an equality throughout the remaining search.
fn forced(row: &Clause) -> Option<&Affine> {
    row.iter().find_map(|Atom(expr, test)| {
        (*test == Test::Equal
            || (*test == Test::Nonnegative && row.binary_search(&Atom::ge(-expr.clone())).is_ok()))
        .then_some(expr)
    })
}

fn propagate(mut prefix: Clause, mut guards: Vec<Clause>) -> bool {
    // Even after the last guard, the forced tests can contradict each other.
    for _ in 0..MAX_GUARDS {
        for guard in &mut guards {
            guard.retain(|a| prefix.binary_search(a).is_err());
            if guard.is_empty() {
                return true;
            }
        }
        if let Some(i) = guards.iter().position(|g| g.len() == 1) {
            prefix.push(guards.swap_remove(i).pop().unwrap().negate());
            let Some(row) = simplify(prefix) else { return true };
            prefix = row;
            continue;
        }
        let Some(eq) = forced(&prefix) else { return false };
        // Every true counterexample satisfies this equation. Dropping
        // divisibility of the solved coordinate weakens the test safely.
        let Some((x, a)) = eq.iter().min_by_key(|(_, c)| c.abs()) else { return false };
        let rhs = eq.split(x).1 * -a.signum();
        let d = a.abs();
        let reduce =
            |row: &Clause| simplify(row.iter().map(|atom| atom.substitute(x, &rhs, &d)).collect());
        guards = guards.iter().filter_map(reduce).collect();
        let Some(row) = reduce(&prefix) else { return true };
        prefix = row;
    }
    false
}

fn covered(prefix: &Clause, other: &[Clause]) -> bool {
    if !(2..=MAX_GUARDS).contains(&other.len()) {
        return false;
    }
    let simple: Vec<_> = other.iter().filter(|row| !quantified(row)).cloned().collect();
    simple.len() >= 2 && propagate(prefix.clone(), simple)
}

/// What each branch still asks of `row`, in the variables that `row` leaves free. A branch
/// without a point in `row` goes. `None`: `row` lies in the union.
fn open_branches(row: &Clause, branches: &[Clause]) -> Option<Vec<Clause>> {
    let free: Clause = row.iter().filter(|a| !a.quantified()).cloned().collect();
    let values = pinned(&free, free.iter().flat_map(|a| a.0.variables()).collect());
    let reduce = |row: &Clause| {
        if !row.iter().any(|a| a.0.variables().any(|x| values.contains_key(&x))) {
            return Some(row.clone());
        }
        let value = known(&values);
        simplify(row.iter().map(|Atom(f, t)| Atom(f.replace(&value), t.clone())).collect())
    };
    let Some(facts) = reduce(row) else { return Some(vec![]) };
    let mut open = Vec::new();
    for branch in branches {
        let Some(mut asked) = reduce(branch) else { continue };
        // One witness must satisfy all atoms on locals, so they go together or stay.
        let on_locals: Clause = asked.iter().filter(|a| a.quantified()).cloned().collect();
        let witnessed = implies(&facts, &on_locals);
        let stated =
            |a: &Atom| if a.quantified() { witnessed } else { implies(&facts, slice::from_ref(a)) };
        asked.retain(|a| !stated(a));
        if asked.is_empty() {
            return None;
        }
        // The locals of the two sides are independent, even when they have the same name.
        let visible: Option<Clause> =
            (!witnessed).then(|| asked.iter().filter(|a| !a.quantified()).cloned().collect());
        if difference::intersects(&facts, visible.as_deref().unwrap_or(&asked)) != Some(false) {
            open.push(asked);
        }
    }
    (!covered(&facts, &open)).then_some(open)
}

// A missing point must fail every branch. For single tests without
// locals, one conjunction describes all such points without splitting.
fn in_union(row: &Clause, branches: &[Clause]) -> Result<bool> {
    if branches.len() < 2 || branches.iter().any(|b| b.len() != 1 || quantified(b)) {
        return Ok(false);
    }
    let outside: Clause = branches.iter().map(|b| b[0].clone().negate()).collect();
    let proof = joint_feasible(row, &outside).map(|hit| Some(!hit));
    Ok(optional_proof(proof)?.unwrap_or(false))
}

// A shared affine form can have only one value in a joint witness. When
// the full product exceeds the limit, count only matching clause pairs.
// Local witnesses are independent, even when they have the same name.
pub(super) fn indexed_intersection<T>(
    left: &[Clause],
    right: &[Clause],
    mut probe: impl FnMut(&Clause, &Clause) -> Result<Option<T>>,
) -> Result<Option<T>> {
    let mut visits = Traversal::default();
    let mut forms: BTreeSet<_> = left[0]
        .iter()
        .filter(|a| a.1 == Test::Equal && !a.quantified())
        .map(|a| a.0.terms())
        .collect();
    for row in left.iter().chain(right) {
        visits.add(row.len() + 1)?;
        let keys: BTreeSet<_> =
            row.iter().filter(|a| a.1 == Test::Equal).map(|a| a.0.terms()).collect();
        forms.retain(|terms| keys.contains(terms));
        if forms.is_empty() {
            return Err(Error::cap(Cap::PresburgerExpansion));
        }
    }
    let key = |row: &Clause| {
        row.iter()
            .filter(|a| a.1 == Test::Equal && forms.contains(a.0.terms()))
            .map(|a| a.0.intercept().clone())
            .collect::<Vec<_>>()
    };
    let mut index = BTreeMap::<_, Vec<_>>::new();
    for row in right {
        index.entry(key(row)).or_default().push(row);
    }
    let mut remaining = MAX_PIECES;
    for row in left {
        let Some(matches) = index.get(&key(row)) else { continue };
        remaining =
            remaining.checked_sub(matches.len()).ok_or(Error::cap(Cap::PresburgerExpansion))?;
        for other in matches {
            if let Some(hit) = probe(row, other)? {
                return Ok(Some(hit));
            }
        }
    }
    Ok(None)
}

// Split off one equality, including a zero-width pair of opposite bounds.
// The returned offset uses the sign of the reference form.
fn level<'a>(
    row: &'a [Atom],
    axis: &Affine,
) -> Option<(Int, impl Iterator<Item = &'a Atom> + Clone)> {
    // A shared range can bound the same form as the varying equality.
    let equality = row.iter().position(|a| {
        a.1 == Test::Equal && (a.0.terms() == axis.terms() || a.0.cmp_opposite(axis).is_eq())
    });
    let (i, j) = if let Some(i) = equality {
        (i, i)
    } else {
        let i = row.iter().position(|a| a.1 == Test::Nonnegative && a.0.terms() == axis.terms())?;
        (i, row.binary_search(&Atom::ge(-row[i].0.clone())).ok()?)
    };
    let f = &row[i].0;
    let offset = if f.terms() == axis.terms() { f.intercept().clone() } else { -f.intercept() };
    let rest = row.iter().enumerate().filter_map(move |(k, a)| (k != i && k != j).then_some(a));
    Some((offset, rest))
}

impl Formula {
    /// Add the atoms without locals that all clauses of a scope share to each clause that does not
    /// state them. They let a clause imply one branch even when it lacks parameter bounds.
    fn with_shared(&self, scopes: &[&Self]) -> Result<Self> {
        let shared = scopes.iter().flat_map(|scope| {
            let (first, others) = scope.0.split_first().expect("a nonempty scope");
            first.iter().filter(move |atom| {
                !atom.quantified() && others.iter().all(|row| row.binary_search(atom).is_ok())
            })
        });
        let common = Self::all(shared.cloned());
        let Some(guard) = common.0.first() else { return Ok(Self::default()) };
        let (stated, rest) = self.0.iter().cloned().partition(|row| implies(row, guard));
        let mut out = Self(stated);
        out.append(Self(rest).and(&common)?);
        Ok(out)
    }

    /// The points of `self` inside every scope. A clause that provably lies in the union of a
    /// scope is not split. Past the budget the clauses are distributed as they are.
    pub(crate) fn clip(&self, scopes: &[&Self], comparisons: &mut usize) -> Result<Self> {
        if self.0.is_empty() || scopes.iter().any(|scope| scope.0.is_empty()) {
            return Ok(Self::default());
        }
        let mut meter = Meter::new(comparisons);
        let mut out = self.with_shared(scopes)?;
        for &scope in scopes {
            // The shared atoms state a single clause without locals in full.
            if out == *scope || (scope.0.len() == 1 && !scope.has_locals()) {
                continue;
            }
            let size = out.0.len();
            let mut next = Self::default();
            if meter.take(size.saturating_mul(scope.0.len()))? {
                for row in out.0 {
                    if scope.0.iter().any(|branch| implies(&row, branch)) {
                        next.0.push(row);
                    } else if let Some(open) = open_branches(&row, &scope.0)
                        && !in_union(&row, &open)?
                    {
                        next.append(Self(vec![row]).and(&Self(open))?);
                        super::check_size(1, next.0.len())?;
                    } else {
                        next.0.push(row);
                    }
                }
            } else {
                next = out.and(scope)?;
            }
            out = if next.0.len() > size { next.absorb_copies(&mut meter)? } else { next };
        }
        Ok(out.ordered())
    }

    // Copies of one witness must agree in name for containment tests.
    fn absorb_copies(self, meter: &mut Meter<'_>) -> Result<Self> {
        let mut out = self.canonical();
        out.absorb_metered(meter)?;
        Ok(out)
    }

    /// Drop each clause that another clause contains, comparing at most `pairs` clause pairs;
    /// past the budget the remaining clauses stay. The points do not change. A stopped request
    /// also leaves the remaining clauses, and reports the error itself.
    pub(crate) fn absorb_within(&mut self, pairs: &mut usize) {
        self.absorb_metered(&mut Meter::new(pairs)).ok();
    }

    // Every clause has its points in the result, also after an error.
    fn absorb_metered(&mut self, meter: &mut Meter<'_>) -> Result<()> {
        // A clause with fewer atoms can contain one with more, never the reverse.
        self.0.sort_by_key(Vec::len);
        let mut stopped = Ok(());
        self.keep_widest(|kept| {
            meter.take(kept).unwrap_or_else(|error| {
                stopped = Err(error);
                false
            })
        });
        stopped
    }

    // Limit pair comparisons on large unions. An unproved branch stays.
    pub(crate) fn absorb(&mut self) {
        self.keep_widest(|kept| kept < MAX_GUARDS);
    }

    // Drop each clause that another clause contains. A clause stays without a proof when
    // `compare` refuses to compare it with the given number of kept clauses.
    fn keep_widest(&mut self, mut compare: impl FnMut(usize) -> bool) {
        if self.0.len() < 2 {
            return;
        }
        let mut kept = Vec::<Clause>::with_capacity(self.0.len());
        for row in self.0.drain(..) {
            if !compare(kept.len()) {
                kept.push(row);
            } else if !kept.iter().any(|guard| implies(&row, guard)) {
                kept.retain(|old| !implies(old, &row));
                kept.push(row);
            }
        }
        self.0 = kept;
    }

    // A sufficient test for dropping a redundant conjunct. Matching locals
    // supply witnesses, even if the two formulas quantify independently.
    pub(crate) fn implies_guard(&self, other: &Self) -> bool {
        matches!(other.clauses(), [guard] if self.0.iter().all(|row| implies(row, guard)))
    }

    // A counterexample to a single unquantified guard need only fail one
    // atom. No fragments need to survive for subtraction of another guard.
    fn covered_by_guard(&self, guard: &[Atom]) -> Result<bool> {
        for row in &self.0 {
            if implies(row, guard) {
                continue;
            }
            for atom in guard {
                if row.binary_search(atom).is_err()
                    && joint_feasible(row, &[atom.negate_under(row)])?
                {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }

    // With the same remaining tests, consecutive integer values of one
    // affine form are an interval. Subtracting them separately can leave
    // one disequality per interior point.
    fn coalesced_equalities(&self) -> Result<Option<Self>> {
        let [first, rest @ ..] = self.clauses() else { return Ok(None) };
        let mut visits = Traversal::default();
        let mut rows = rest.iter();
        let next = loop {
            let Some(row) = rows.next() else { return Ok(None) };
            visits.add(first.len() + 1)?;
            if row != first {
                break row;
            }
        };
        let Some(Atom(axis, _)) = first.iter().find(|a| {
            matches!(a.1, Test::Equal | Test::Nonnegative) && next.binary_search(a).is_err()
        }) else {
            return Ok(None);
        };
        let Some((_, common)) = level(first, axis) else { return Ok(None) };
        let mut values = Vec::with_capacity(self.0.len());
        for row in &self.0 {
            visits.add(row.len() + 1)?;
            let Some((value, rest)) = level(row, axis) else { return Ok(None) };
            if rest.ne(common.clone()) {
                return Ok(None);
            }
            values.push(value);
        }
        visits.add(values.len().saturating_mul(values.len().ilog2() as usize))?;
        values.sort_unstable();
        let (_, linear) = axis.clone().into_linear();
        let at = |offset: &Int| linear.clone() + Affine::constant(offset.clone());
        let mut out = Self::default();
        for run in values.chunk_by(|a, b| b <= &(a + 1)) {
            let mut row: Clause = common.clone().cloned().collect();
            let (lo, hi) = (&run[0], &run[run.len() - 1]);
            if lo == hi {
                row.push(Atom::eq(at(lo)));
            } else {
                row.extend([Atom::ge(at(hi)), Atom::ge(-at(lo))]);
            }
            out.push_clause(row);
        }
        Ok(Some(out))
    }

    /// The points of `self` outside each guard, whose locals are floors in every clause of
    /// `self`. One unit for each pair of a clause and a guard. `None` without enough units or
    /// with more than `most` clauses after a guard.
    fn without_guards<'a>(
        mut self,
        guards: impl IntoIterator<Item = &'a Clause>,
        most: usize,
        meter: &mut Meter<'_>,
    ) -> Result<Option<Self>> {
        for guard in guards {
            if !meter.take(self.0.len())? {
                return Ok(None);
            }
            let mut next = Vec::with_capacity(self.0.len());
            for prefix in self.0 {
                if implies(&prefix, guard) {
                    continue;
                }
                match difference::intersects(&prefix, guard) {
                    Some(false) => next.push(prefix),
                    met => next.extend(Self::cut(prefix, guard, met.is_some())?.0),
                }
                if next.len() > most {
                    return Ok(None);
                }
            }
            self.0 = next;
        }
        Ok(Some(self))
    }

    /// Whether some point of `self` is outside each guard. No guard has a local.
    pub(super) fn escapes(&self, guards: &[&Clause]) -> Result<bool> {
        let mut visits = Traversal::default();
        for row in &self.0 {
            if Self::clause_escapes(row, guards, &mut visits)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    // Depth first, so that one point outside ends the search. Without splits the search visits
    // each guard once. Each split can double the rest of it, so only splits count to the cap.
    fn clause_escapes(row: &Clause, guards: &[&Clause], visits: &mut Traversal) -> Result<bool> {
        let mut splits = MAX_PIECES;
        let mut pending = vec![(row.clone(), 0)];
        'parts: while let Some((row, first)) = pending.pop() {
            for (i, &guard) in guards.iter().enumerate().skip(first) {
                visits.step()?;
                if implies(&row, guard) {
                    continue 'parts;
                }
                let met = difference::intersects(&row, guard);
                if met != Some(false) {
                    let outside = Self::cut(row, guard, met.is_some())?.0;
                    splits = splits
                        .checked_sub(outside.len().saturating_sub(1))
                        .ok_or(Error::cap(Cap::PresburgerExpansion))?;
                    pending.extend(outside.into_iter().rev().map(|part| (part, i + 1)));
                    continue 'parts;
                }
            }
            if joint_feasible(&row, &[])? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// The points of `self` outside `other`, where each local of `other` is a floor. A floor has
    /// a value everywhere, so its tests can be negated. A local of `self` only asserts that a
    /// point exists, so it needs no definition. `None` as for `without_guards`.
    pub(super) fn without_defined(
        mut self,
        other: Self,
        most: usize,
        meter: &mut Meter<'_>,
    ) -> Result<Option<Self>> {
        let mut pending = vec![(other, SHARED_FLOORS)];
        while !self.0.is_empty()
            && let Some((other, limit)) = pending.pop()
        {
            let Some((prefix, tests)) = self.share_floors(&other, limit)? else {
                // One clause at a time needs only its own floors.
                let alone = |row| (Self(vec![row]), usize::MAX);
                pending.extend(other.0.into_iter().rev().map(alone));
                continue;
            };
            let Some(rest) = prefix.without_guards(&tests, most, meter)? else { return Ok(None) };
            self = rest.canonical();
        }
        Ok(Some(self))
    }

    /// The points of `self` outside `other`. One unit for each comparison of two clauses and for
    /// each clause of `other` whose locals need a definition. `None` without enough units, or
    /// when the result needs more than `MAX_PIECES` clauses beyond those of `self`.
    pub(crate) fn without_bounded(&self, other: &Self, units: &mut usize) -> Result<Option<Self>> {
        self.without(other, &mut Meter::new(units))
    }

    fn without(&self, other: &Self, meter: &mut Meter<'_>) -> Result<Option<Self>> {
        if self.0.is_empty() || self.0 == other.0 {
            return Ok(Some(Self::default()));
        }
        let most = self.0.len().saturating_add(MAX_PIECES);
        if !other.has_locals() {
            if other.0.len() > 1
                && meter.covers(other.0.len())
                && let Some(ranges) = other.coalesced_equalities()?
            {
                return self.clone().without_guards(&ranges.0, most, meter);
            }
            return self.clone().without_guards(&other.0, most, meter);
        }
        let plain = other.0.iter().filter(|row| !quantified(row));
        let Some(rest) = self.clone().without_guards(plain, most, meter)? else { return Ok(None) };
        if rest.0.is_empty() {
            return Ok(Some(rest));
        }
        let hidden: Vec<_> = other.0.iter().filter(|row| quantified(row)).cloned().collect();
        if !meter.take(hidden.len())? {
            return Ok(None);
        }
        rest.without_defined(Self(hidden).defined()?, most, meter)
    }

    /// The points of `self` outside `other`. Only the request limits the comparisons. A cap
    /// limits the clauses that the subtraction adds.
    pub(crate) fn minus(&self, other: &Self) -> Result<Self> {
        let mut unlimited = usize::MAX;
        let rest = self.without_bounded(other, &mut unlimited)?;
        rest.ok_or(Error::cap(Cap::PresburgerExpansion))
    }

    pub(crate) fn is_subset(&self, other: &Self) -> Result<bool> {
        if self.0 == other.0 {
            return Ok(true);
        }
        if let [guard] = other.clauses()
            && !quantified(guard)
        {
            return self.covered_by_guard(guard);
        }
        // Matching locals are valid witnesses for the same guards.
        let inside = |row: &Clause| {
            other.0.iter().take(MAX_GUARDS).any(|guard| implies(row, guard))
                || covered(row, &other.0)
        };
        let remaining = Self(self.0.iter().filter(|row| !inside(row)).cloned().collect());
        if remaining.0.is_empty() {
            return Ok(true);
        }
        if other.has_locals() {
            return Ok(!remaining.minus(other)?.feasible()?);
        }
        let ranges = other.coalesced_equalities()?;
        let guards: Vec<&Clause> = ranges.as_ref().unwrap_or(other).0.iter().collect();
        Ok(!remaining.escapes(&guards)?)
    }
}
