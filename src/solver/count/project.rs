//! Replace existential witnesses with axes only when each visible point
//! has one extension. Different input clauses may choose different witnesses.
mod lattice;
mod pair;
mod series;
mod support;
mod width;

use super::{Clause, Formula, region};
use crate::name::Var;
use crate::solver::{
    Affine, Atom, definitions,
    definitions::{local_groups, open},
    envelope::sides,
    local_index, locals, next_index, rename, simplify, temporary_index, witnesses,
};
use crate::{Error, Int, Result, Test, runtime};
use num_traits::Signed;
use std::collections::{BTreeMap, BTreeSet, btree_map::Entry};

/// Signed guards. At each point the coefficients of the guards that hold sum to one if the
/// point has a witness, else to zero.
type Terms = Vec<(Formula, Int)>;

// Two opposite bounds 0 <= r < d with |coeff(q)| = d fix one
// quotient q. Each remaining test r != k removes one residue or none.
fn exclusions(group: &Clause, q: Var) -> Option<Clause> {
    let mut bounds = group.iter().filter(|a| a.1 == Test::Nonnegative);
    let r = &bounds.next()?.0;
    let d = r.coefficient(q)?.abs();
    if r.bound_width(&bounds.next()?.0)? != &d - 1 || bounds.next().is_some() {
        return None;
    }
    let mut holes = vec![];
    for Atom(expr, test) in group {
        if *test == Test::Nonnegative {
            continue;
        }
        if *test != Test::Unequal {
            return None;
        }
        let k = r.at_zero_of(expr)?;
        if !k.is_negative() && k < d {
            holes.push(Atom(r.clone() - Affine::constant(k), Test::Divisible(d.clone(), false)));
        }
    }
    Some(holes)
}

pub(super) fn residues(f: &Formula) -> Option<Formula> {
    if !f
        .clauses()
        .iter()
        .flatten()
        .any(|a| a.1 == Test::Unequal && a.0.variables().any(Var::is_local))
    {
        return None;
    }
    let mut result = Formula::default();
    let mut changed = false;
    for row in f.clauses() {
        let (mut kept, groups) = local_groups(row.clone());
        for (names, group) in groups {
            if names.len() == 1
                && let Some(holes) = exclusions(&group, *names.first()?)
            {
                kept.extend(holes);
                changed = true;
            } else {
                kept.extend(group);
            }
        }
        result.push_clause(kept);
    }
    changed.then_some(result)
}

// Expose one local as `axis` to the interval solver. It proves that the other
// locals are fixed independently of this one. Tied bounds select the same endpoint,
// so the ordinary union of the resulting clauses still has one witness.
fn select(row: Clause, hidden: &BTreeSet<Var>, axis: Var) -> Result<Option<Terms>> {
    let single = |domain| Ok(Some(vec![(domain, Int::ONE)]));
    if definitions(&row, hidden.clone()).is_some() {
        return single(Formula(vec![row]));
    }
    let group = Formula(vec![row]);
    let row = &group.0[0];
    for &x in hidden {
        let mut f = group.rename(|v| if v == x { axis } else { v });
        let (lo, hi, _) = sides(row, x);
        if lo.is_empty() && hi.is_empty() {
            // A nonempty residue class has a least nonnegative member.
            f = f.and(&Formula::all([Atom::ge(Affine::variable(axis))]))?;
        }
        let first = hi.is_empty() || (!lo.is_empty() && lo.len() <= hi.len());
        if let Some(selected) = f.interval_endpoint(axis, first)? {
            return single(selected.rename(|v| if v == axis { x } else { v }));
        }
    }
    let vars: Vec<_> = hidden.iter().copied().collect();
    if let &[x, y] = vars.as_slice()
        && let Some(domain) = pair::select(row, x, y)?
    {
        return single(domain);
    }
    crate::solver::optional_proof(lattice::select(row, &vars))
}

pub(super) struct Section {
    pub(super) domain: Formula,
    pub(super) axes: Vec<Var>,
    pub(super) coefficient: Int,
}

// The first temporary index above every temporary of `vars`.
fn first_free(vars: impl Iterator<Item = Var>) -> Result<u32> {
    let last = vars.filter_map(temporary_index).max();
    last.map_or(Some(0), |i| i.checked_add(1)).ok_or(Error::ALLOCATION)
}

fn shifted(base: u32, offset: impl TryInto<u32>) -> Result<u32> {
    offset.try_into().ok().and_then(|i| base.checked_add(i)).ok_or(Error::ALLOCATION)
}

/// Equal floors share one temporary across the union. Each defined local becomes an axis
/// with one value at every point of its clause.
pub(super) fn sections(f: &Formula, axes: &[Var]) -> Result<Option<Vec<Section>>> {
    let base = first_free(axes.iter().copied().chain(f.variables()))?;
    if let Some((domain, axes)) = f.common_floors(base, axes)? {
        return Ok(Some(vec![Section { domain, axes, coefficient: Int::ONE }]));
    }
    let mut slots = BTreeMap::<(Affine, Int), Var>::new();
    let mut storage = runtime::Workspace::for_model(0)?;
    let mut cells = 0_usize;
    let mut lift = |row: &Clause| -> Result<_> {
        let mut names = BTreeMap::<Var, Var>::new();
        for (x, def) in witnesses(row, locals(row)) {
            let Some((num, d)) = def else { break };
            let num = num.rename(|v| names.get(&v).copied().unwrap_or(v));
            let count = slots.len();
            let slot = match slots.entry((num, d)) {
                Entry::Occupied(slot) => *slot.get(),
                Entry::Vacant(slot) => {
                    cells = cells.saturating_add(slot.key().0.terms().len() + 2);
                    *slot.insert(Var::Temporary(shifted(base, count)?))
                }
            };
            names.insert(x, slot);
            storage.resize(cells.saturating_add(2 * names.len()))?;
        }
        let mut extended = axes.to_vec();
        extended.extend(names.values().copied().collect::<BTreeSet<_>>());
        Ok((extended, move |v: Var| names.get(&v).copied().unwrap_or(v)))
    };
    let mut sections = Vec::new();
    for (row, coefficient) in support::union(f)? {
        let (axes, expose) = lift(&row)?;
        let Some(row) = simplify(rename(&row, expose)) else { continue };
        let (shared, groups) = local_groups(row);
        let mut selected = vec![Section { domain: Formula(vec![shared]), axes, coefficient }];
        for (hidden, group) in groups {
            let names =
                selected.iter().flat_map(|s| s.axes.iter().copied().chain(s.domain.variables()));
            let base = first_free(names.chain(f.variables()))?;
            let Some(terms) = select(group, &hidden, Var::Temporary(base))? else {
                return Ok(None);
            };
            let top = terms.iter().flat_map(|(f, _)| f.variables()).filter_map(local_index).max();
            if let Some(top) = top {
                shifted(base, top)?;
            }
            let lift = open(base);
            let terms: Vec<_> = terms
                .into_iter()
                .map(|(term, coefficient)| {
                    let axes =
                        term.names().into_iter().filter(|v| v.is_local()).map(&lift).collect();
                    Section { domain: term.rename(&lift), axes, coefficient }
                })
                .collect();
            let mut product = Vec::new();
            for left in &selected {
                for right in &terms {
                    let pairs = left.domain.0.len() * right.domain.0.len();
                    crate::runtime::charge_many(crate::Work::Region, pairs)?;
                    let domain = left.domain.and(&right.domain)?;
                    if !domain.0.is_empty() {
                        product.push(Section {
                            domain,
                            axes: right.axes.iter().chain(&left.axes).copied().collect(),
                            coefficient: &left.coefficient * &right.coefficient,
                        });
                    }
                }
            }
            selected = product;
        }
        sections.extend(selected);
    }
    Ok(Some(sections))
}
