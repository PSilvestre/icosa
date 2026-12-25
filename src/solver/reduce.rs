//! Every proposed simplification is checked in integer semantics.
use super::definitions::{Floors, canonical, known, local_groups, open, pinned};
use super::linear::{dense, fix_residues, lower};
use super::{Atom, Clause, Formula, Test, difference, implies, locals, quantified, simplify};
use super::{next_index, optional_proof, temporary_index};
use crate::name::Var;
use crate::runtime::Meter;
use crate::{Affine, Polyhedron, Result};
use num_traits::Signed;
use std::collections::{BTreeMap, BTreeSet};
use std::{borrow::Cow, slice};

/// `row` with two bounds for each equality that `other` does not state.
fn bounds<'a>(row: &'a [Atom], other: &[Atom]) -> Cow<'a, [Atom]> {
    let split = |a: &Atom| a.1 == Test::Equal && !other.contains(a);
    let Some(first) = row.iter().position(split) else { return Cow::Borrowed(row) };
    let mut out = row[..first].to_vec();
    for atom in &row[first..] {
        if split(atom) {
            out.extend([atom.0.clone(), -atom.0.clone()].map(Atom::ge));
        } else {
            out.push(atom.clone());
        }
    }
    Cow::Owned(out)
}

/// The clause `common`, which both sides imply, unless one of its points in the context fails a
/// test of each side.
fn join(
    common: Clause,
    first: &[Atom],
    second: &[Atom],
    context: &Formula,
) -> Result<Option<Clause>> {
    let Some(common) = simplify(common) else { return Ok(None) };
    for a in first {
        for b in second {
            let gap = [a.clone().negate(), b.clone().negate()];
            let gap = Formula::all(common.iter().cloned().chain(gap));
            if gap.and(context)?.feasible()? {
                return Ok(None);
            }
        }
    }
    Ok(Some(common))
}

/// One clause with the points of both clauses in the context, or `None` without a proof, by at
/// most one search: one clause implies the other, or all but one bound of each hold on the other.
fn merge_facing(left: &Clause, right: &Clause, context: &Formula) -> Result<Option<Clause>> {
    if implies(left, right) {
        return Ok(Some(right.clone()));
    }
    if implies(right, left) {
        return Ok(Some(left.clone()));
    }
    let boundary = |row: &[Atom], other: &[Atom]| {
        let mut missing =
            row.iter().enumerate().filter(|(_, a)| !implies(other, slice::from_ref(a)));
        let (i, atom) = missing.next()?;
        (atom.1 == Test::Nonnegative && missing.next().is_none()).then_some(i)
    };
    let (a, b) = (bounds(left, right), bounds(right, left));
    let Some(i) = boundary(&a, &b) else { return Ok(None) };
    let Some(j) = boundary(&b, &a) else { return Ok(None) };
    let (mut a, mut b) = (a.into_owned(), b.into_owned());
    let first = a.swap_remove(i);
    let second = b.swap_remove(j);
    a.extend(b);
    // Opposite integer half-spaces with adjacent endpoints leave no gap.
    if first.0.bound_width(&second.0).is_some_and(|w| w >= -crate::Int::ONE) {
        return Ok(simplify(a));
    }
    join(a, &[first], &[second], context)
}

/// The bounds of `row` that hold on `other`, then those without a proof.
fn facets(row: &Clause, other: &Clause, vars: &[Var]) -> Result<(Clause, Clause)> {
    let mut relaxed = None;
    let (mut held, mut open) = (Clause::new(), Clause::new());
    for atom in bounds(row, &[]).into_owned() {
        let holds = if implies(other, slice::from_ref(&atom)) {
            true
        } else if let Ok(range) = difference::bounds(slice::from_ref(other), &atom.0) {
            range.is_none_or(|b| b.min.is_some_and(|n| !n.is_negative()))
        } else {
            if relaxed.is_none() {
                relaxed = lower(other, vars)?.pop();
            }
            let half = vec![dense(&atom.0, vars, vars.len())];
            relaxed.as_ref().unwrap().is_subset(&Polyhedron::new(vars.len(), half)?)?
        };
        if holds { held.push(atom) } else { open.push(atom) }
    }
    Ok((held, open))
}

/// The equalities without locals that every clause of `rows` states, and the variables that they
/// give a value.
fn shared_values(rows: &[Clause]) -> (Clause, BTreeMap<Var, Affine>) {
    let shared = |atom: &&Atom| {
        atom.1 == Test::Equal && !atom.quantified() && rows.iter().all(|row| row.contains(atom))
    };
    let stated: Clause = rows.iter().take(1).flatten().filter(shared).cloned().collect();
    let values = pinned(&stated, stated.iter().flat_map(|atom| atom.0.variables()).collect());
    (stated, values)
}

/// Both clauses with the same floors as locals. A local can have the choice between floors, and
/// `second` takes those that `first` has.
fn share(first: &Clause, second: &Clause) -> Option<(Floors, Formula)> {
    let mut floors = Floors::default();
    let mut pair = floors.restate(first)?;
    pair.append(floors.restate(second)?);
    let [a, b] = pair.0.as_slice() else { return None };
    (locals(a) == locals(b)).then_some((floors, pair))
}

/// Whether an integer strip between two opposite bounds separates two clauses that each have a
/// point, all of difference constraints. A clause with the points of both then has a rational
/// point in the strip, and so an integer point, which neither clause has.
fn apart(left: &Clause, right: &Clause) -> bool {
    let (a, b) = (bounds(left, right), bounds(right, left));
    let strip = |x: &Atom, y: &Atom| x.0.bound_width(&y.0).is_some_and(|w| w < -crate::Int::ONE);
    let plain = |atom: &Atom| !atom.quantified() && difference::constrains(atom);
    a.iter().any(|x| plain(x) && b.iter().any(|y| plain(y) && strip(x, y)))
        && left.iter().chain(right).all(plain)
}

/// One clause with the points of both clauses in the context, or `None` without a proof. Both
/// have a point in the context. The result states the bounds of each clause that hold on the
/// other. Their convex hull can need new bounds with large coefficients, which are loose
/// between the integer points. A floor that both clauses use is one more coordinate. An
/// equality that both state stays, and removes a coordinate.
fn merge(left: &Clause, right: &Clause, context: &Formula) -> Result<Option<Clause>> {
    if matches!(context.clauses(), [row] if row.is_empty()) && apart(left, right) {
        return Ok(None);
    }
    let facing = merge_facing(left, right, context)?;
    if facing.is_some() {
        return Ok(facing);
    }
    let linear = |atom: &Atom| matches!(atom.1, Test::Equal | Test::Nonnegative);
    if !left.iter().chain(right).all(linear) {
        return Ok(None);
    }
    let Some((floors, pair)) = share(left, right).or_else(|| share(right, left)) else {
        return Ok(None);
    };
    let shared = locals(&pair.0[0]);
    let base = next_index(pair.variables().chain(context.variables()), temporary_index);
    let open = open(base);
    let pair = pair.rename(&open);
    let (stated, values) = shared_values(&pair.0);
    let reduced = pair.replace(known(&values));
    let [a, b] = reduced.0.as_slice() else { return Ok(None) };
    let vars: Vec<_> = reduced.names().into_iter().collect();
    let ((mut common, first), (more, second)) = (facets(a, b, &vars)?, facets(b, a, &vars)?);
    common.extend(more.into_iter().chain(stated));
    for (_, bounds) in floors.bounds().filter(|(x, _)| shared.contains(x)) {
        common.extend(bounds.map(|Atom(f, test)| Atom(f.rename(&open), test)));
    }
    let Some(joined) = join(common, &first, &second, context)? else { return Ok(None) };
    let close = |x: Var| match x {
        Var::Temporary(i) if i >= base => Var::Local(i - base),
        x => x,
    };
    Ok(Formula(vec![joined]).rename(close).0.pop())
}

impl Formula {
    /// Add `row`, merged with each clause that `merge` can join to it.
    fn insert_merged(&mut self, mut row: Clause, context: &Formula) -> Result<()> {
        let mut i = 0;
        while i < self.0.len() {
            if let Some(next) = merge(&row, &self.0[i], context)? {
                self.0.swap_remove(i);
                row = next;
                i = 0;
            } else {
                i += 1;
            }
        }
        self.0.push(row);
        Ok(())
    }

    /// Add each clause of `incoming`, merged with those that `merge_facing` can join to it. One
    /// unit for each attempt. `false` without enough units, and then `self` is incomplete.
    pub(crate) fn extend_merged(&mut self, incoming: &Self, left: &mut usize) -> Result<bool> {
        let everywhere = Self::all([]);
        let mut meter = Meter::new(left);
        for row in &incoming.0 {
            let mut row = row.clone();
            let mut i = 0;
            while i < self.0.len() {
                if !meter.take(1)? {
                    return Ok(false);
                }
                let merged = optional_proof(merge_facing(&self.0[i], &row, &everywhere))?;
                if let Some(next) = merged {
                    self.0.swap_remove(i);
                    row = next;
                    i = 0;
                } else {
                    i += 1;
                }
            }
            self.0.push(row);
        }
        Ok(true)
    }

    /// The variables that the equalities of every clause give a value.
    pub(crate) fn values(&self) -> BTreeMap<Var, Affine> {
        shared_values(&self.0).1
    }

    /// The atoms of a clause that share a variable with `atoms`, also through each other. The
    /// others say nothing about `atoms` if the clause has a point.
    pub(crate) fn near<'a>(&self, atoms: impl IntoIterator<Item = &'a Atom>) -> Self {
        let Some(row) = self.0.first() else { return Self::default() };
        let mut vars: BTreeSet<Var> = atoms.into_iter().flat_map(|a| a.0.variables()).collect();
        loop {
            let before = vars.len();
            for atom in row {
                if atom.0.variables().any(|x| vars.contains(&x)) {
                    vars.extend(atom.0.variables());
                }
            }
            if vars.len() == before {
                break;
            }
        }
        let near = row.iter().filter(|a| a.0.variables().any(|x| vars.contains(&x)));
        Self(vec![near.cloned().collect()])
    }

    /// `row` without the tests that the others and the context `self` prove. `None`: `row` cannot
    /// hold in the context. An empty clause: `row` always holds there. The context does not read
    /// the variables of `values`, which have these values in it.
    pub(crate) fn prune(
        &self,
        row: &Clause,
        values: &BTreeMap<Var, Affine>,
    ) -> Result<Option<Clause>> {
        let (mut kept, groups) = local_groups(row.clone());
        for (_, group) in groups {
            // A group of locals without another variable is a constant: decide it alone.
            if group.iter().flat_map(|a| a.0.variables()).all(Var::is_local) {
                if !Self::all(group).feasible()? {
                    return Ok(None);
                }
            } else {
                kept.extend(group);
            }
        }
        kept.sort_unstable();
        let mut tests = Vec::with_capacity(kept.len());
        for atom in kept {
            let mut test = Atom(atom.0.replace(&known(values)), atom.1.clone());
            test.normalize();
            // A test that the context states needs no solve. Its locals are not those of the row.
            let stated = |row: &Clause| implies(row, slice::from_ref(&test));
            match test.0.value() {
                Some(n) if !test.1.holds(n) => return Ok(None),
                Some(_) => {}
                None if !test.quantified() && self.0.iter().all(stated) => {}
                None => tests.push((atom, test)),
            }
        }
        let row =
            |tests: &[(Atom, Atom)]| tests.iter().map(|(_, test)| test.clone()).collect::<Clause>();
        if !tests.is_empty() && !Self::all(row(&tests)).intersects(self)? {
            return Ok(None);
        }
        for i in (0..tests.len()).rev() {
            let mut open = row(&tests);
            open[i] = tests[i].1.clone().negate();
            if !Self::all(open).intersects(self)? {
                tests.remove(i);
            }
        }
        Ok(Some(tests.into_iter().map(|(atom, _)| atom).collect()))
    }
}

pub(crate) fn reduce(f: &Formula, ctx: &Formula) -> Result<Formula> {
    // The tests are small without the variables that have a value in the whole context.
    let values = ctx.values();
    let context = ctx.replace(known(&values));
    let mut out = Formula::default();
    let mut rows = f.clone().canonical().0;
    // The clauses without locals go first, because they can cover the others.
    rows.sort_by_key(|row| quantified(row));
    for row in rows {
        // A clause with each atom of another is inside it, also when both have locals.
        if out.0.iter().any(|old| implies(&row, old)) {
            continue;
        }
        // A coordinate with one value can remove the locals that depend on it.
        let Some(row) = fix_residues(row)?.and_then(canonical) else { continue };
        let Some(next) = context.prune(&row, &values)? else { continue };
        let Some(next) = canonical(next) else { continue };
        if out.0.iter().any(|old| implies(&next, old)) {
            continue;
        }
        out.0.retain(|old| !implies(old, &next));
        let plain: Vec<&Clause> = out.0.iter().filter(|row| !quantified(row)).collect();
        if !plain.is_empty() {
            let inside = Formula::all(next.clone()).and(ctx)?;
            if optional_proof(inside.escapes(&plain).map(Some))? == Some(false) {
                continue;
            }
        }
        out.insert_merged(next, ctx)?;
    }
    Ok(out)
}
