//! Add symbolic contributions on disjoint parameter guards.
use super::{Affine, Clause, Formula, Int, Output, Polynomial, Result, Test, interval, region};
use crate::name::Var;
use crate::solver::Atom;
use std::collections::{BTreeMap, BTreeSet};

// A one-parameter affine guard is an integer interval. Sweep its two
// endpoints, adding and removing whole polynomials without expanding
// the complements of previously accumulated guards.
fn sweep(terms: Output, x: &Affine) -> Result<(Output, bool)> {
    let mut events = BTreeMap::<Option<Int>, Polynomial>::new();
    for (guard, term) in terms {
        let Some(bounds) = guard.image_bounds(x)? else { continue };
        if let Some(hi) = bounds.max {
            let stop = events.entry(Some(hi + 1)).or_default();
            *stop = std::mem::take(stop).add(term.clone().negate())?;
        }
        let start = events.entry(bounds.min).or_default();
        *start = std::mem::take(start).add(term)?;
    }
    let mut pieces = Vec::new();
    let mut active = Polynomial::default();
    let mut has_zero = events.get(&None).is_none_or(Polynomial::empty);
    let mut changes = events.into_iter().filter(|(_, p)| !p.empty()).peekable();
    while let Some((lo, delta)) = changes.next() {
        active = active.add(delta)?;
        if active.empty() {
            has_zero = true;
            continue;
        }
        let hi = changes.peek().and_then(|(v, _)| v.as_ref());
        pieces.push((slab(x, lo, hi), active.by_residue()?.unwrap_or_else(|| active.clone())));
    }
    Ok((pieces, has_zero))
}

fn slab(x: &Affine, start: Option<Int>, stop: Option<&Int>) -> Formula {
    let lower = start.map(|v| Atom::ge(x.clone() - Affine::constant(v)));
    let upper = stop.map(|v| Atom::ge(Affine::constant(v - 1) - x.clone()));
    Formula::all(lower.into_iter().chain(upper))
}

// A parameter with independent interval bounds cuts the other guards
// into slabs. Partition only the contributions active in each slab.
fn sweep_axis(terms: Output, x: Var) -> Result<(Output, bool)> {
    let mut events = BTreeMap::<Option<Int>, Vec<usize>>::new();
    let mut residual = Vec::new();
    for (guard, value) in terms {
        let (bounds, rest): (Clause, Clause) =
            guard.0.into_iter().flatten().partition(|a| a.0.contains(x));
        let Some((_, _, span)) = interval(&bounds, x) else { continue };
        let id = residual.len();
        events.entry(span.min).or_default().push(id);
        if let Some(hi) = span.max {
            events.entry(Some(hi + 1)).or_default().push(id);
        }
        residual.push((Formula(vec![rest]), value));
    }
    let mut has_zero = !events.contains_key(&None);
    let mut active = BTreeSet::new();
    let mut changes = events.into_iter().peekable();
    let axis = Affine::variable(x);
    let mut out = Vec::new();
    while let Some((lo, ids)) = changes.next() {
        for i in ids {
            if !active.insert(i) {
                active.remove(&i);
            }
        }
        let mut current = Vec::with_capacity(active.len());
        for &i in &active {
            region()?;
            current.push(residual[i].clone());
        }
        let (pieces, gap) = partition(current)?;
        has_zero |= gap;
        let hi = changes.peek().and_then(|(v, _)| v.as_ref());
        let band = slab(&axis, lo, hi);
        for (guard, value) in pieces {
            out.push((band.and(&guard)?, value));
        }
    }
    Ok((out, has_zero))
}

pub(crate) fn partition(terms: Output) -> Result<(Output, bool)> {
    if terms.iter().all(|(g, _)| g.0.len() == 1) {
        let vars: BTreeSet<_> = terms.iter().flat_map(|(g, _)| g.variables()).collect();
        let independent = |&x: &Var| {
            terms.iter().all(|(g, _)| {
                g.0[0].iter().all(|a| {
                    !a.0.contains(x)
                        || (a.0.terms().len() == 1
                            && matches!(a.1, Test::Nonnegative | Test::Equal))
                })
            })
        };
        if let Some(&x) = vars.iter().find(|&x| independent(x)) {
            if vars.len() == 1 && !terms.iter().any(|(_, p)| p.is_product()) {
                return sweep(terms, &Affine::variable(x));
            }
            if terms.len() > 1 {
                return sweep_axis(terms, x);
            }
        }
    }
    overlay(terms)
}

// Overlay contributions on disjoint chambers covering the whole space.
// A point inside any clause is done for this guard even if clauses overlap.
fn overlay(terms: Output) -> Result<(Output, bool)> {
    let mut pieces = vec![(Clause::new(), Polynomial::default())];
    for (guard, value) in terms {
        let mut done = Vec::new();
        for row in guard.0 {
            let mut next = Vec::new();
            for (prefix, p) in pieces {
                let (outside, common) = Formula::split_clause(prefix, &row)?;
                for fragment in outside {
                    region()?;
                    next.push((fragment, p.clone()));
                }
                if let Some(common) = common {
                    region()?;
                    done.push((common, p.add(value.clone())?));
                }
            }
            pieces = next;
        }
        pieces.extend(done);
    }
    let has_zero = pieces.iter().any(|(_, p)| p.empty());
    let kept =
        pieces.into_iter().filter(|(_, p)| !p.empty()).map(|(row, p)| (Formula::all(row), p));
    Ok((kept.collect(), has_zero))
}
