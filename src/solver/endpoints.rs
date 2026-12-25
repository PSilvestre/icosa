//! The lexicographic optimum of a union, for all values of the other variables. Each clause has
//! an optimum on every region of these variables. Then the regions of different clauses compete.
use super::linear::{coordinates, mirror, regions, split_exclusions};
use super::{Affine, Atom, Clause, Formula, MAX_PIECES, joint_feasible, local_index, locals};
use super::{next_index, rename, temporary_index, witnesses};
use crate::name::Var;
use crate::runtime::Meter;
use crate::{Cap, Error, Result};
use std::collections::{BTreeMap, BTreeSet};

/// The optimum of one part of the union. In `row` the first `bounded` axes have their optimum.
/// The next axis, if any, has none, and no later axis occurs. Parts have different sources.
struct Candidate {
    row: Clause,
    bounded: usize,
    source: usize,
}

impl Candidate {
    /// The tuples of axes that this candidate beats or equals, with a floor for each local. Entry
    /// `t` has those with the first difference at axis `t` and a worse value there. The last entry
    /// has those that agree on all `bounded` axes.
    fn beaten(&self, axes: &[Var], first: bool) -> Result<Vec<Formula>> {
        let next = next_index(self.row.iter().flat_map(|a| a.0.variables()), local_index);
        let own: BTreeMap<Var, Var> = axes.iter().copied().zip((next..).map(Var::Local)).collect();
        let row = rename(&self.row, |x| own.get(&x).copied().unwrap_or(x));
        let gap = |x: Var| {
            let gap = Affine::variable(x) - Affine::variable(own[&x]);
            if first { gap } else { -gap }
        };
        let entry = |t: usize| {
            let equal = axes[..t].iter().map(|&x| Atom::eq(gap(x)));
            let worse = (t < self.bounded).then(|| Atom::ge(gap(axes[t]) - Affine::constant(1)));
            Formula::all(row.iter().cloned().chain(equal).chain(worse)).defined()
        };
        (0..=self.bounded).map(entry).collect()
    }
}

/// `row` with a temporary from `base` on for each local that is a floor of variables other than
/// the axes. Such a local is no decision: the other variables give its value.
fn give_floors(row: &Clause, axes: &[Var], base: u32) -> Clause {
    let unknown = axes.iter().copied().chain(locals(row)).collect();
    let given = witnesses(row, unknown).take_while(|(_, floor)| floor.is_some());
    let given: BTreeSet<Var> = given.map(|(x, _)| x).filter(|x| x.is_local()).collect();
    rename(row, |x| match x {
        Var::Local(i) if given.contains(&x) => Var::Temporary(base + i),
        x => x,
    })
}

impl Formula {
    /// The optima of each clause on its own, all of them before any comparison.
    fn candidates(&self, axes: &[Var], first: bool) -> Result<Vec<Candidate>> {
        let decided = |x: Var| x.is_local() || axes.contains(&x);
        let given = next_index(self.variables(), temporary_index);
        let mut out = vec![];
        let mut source = 0;
        for row in &self.0 {
            if let &[x] = axes
                && let Some(ends) = Self(vec![row.clone()]).interval_endpoint(x, first)?
            {
                out.extend(ends.0.into_iter().map(|row| Candidate { row, bounded: 1, source }));
                source += 1;
                continue;
            }
            let row = give_floors(row, axes, given);
            let (open, guards): (Clause, Clause) =
                row.iter().cloned().partition(|a| a.0.variables().any(decided));
            let sides = split_exclusions(open, decided)?;
            // Only a rival can make the finite prefix of an unbounded tuple matter.
            let compare = self.0.len() > 1 || sides.len() > 1;
            for side in sides {
                let side = if first { side } else { mirror(&side, |x| axes.contains(&x)) };
                let Some((side, restore)) = coordinates(side, axes) else { continue };
                let decisions: Vec<Var> = axes.iter().copied().chain(locals(&side)).collect();
                for (guard, values) in regions(&side, &guards, &decisions, axes.len(), compare)? {
                    let bounded = values.len();
                    let known: BTreeMap<_, _> = axes.iter().copied().zip(values).collect();
                    let value = super::definitions::known(&known);
                    let optimum = axes.iter().zip(&restore).take(bounded).map(|(&x, old)| {
                        let v = old.replace(&value);
                        Atom::eq(Affine::variable(x) - if first { v } else { -v })
                    });
                    let row =
                        guards.iter().cloned().chain(guard).chain(optimum).collect::<Clause>();
                    let next = next_index(row.iter().flat_map(|a| a.0.variables()), local_index);
                    let row = Self::all(rename(&row, |x| match x {
                        Var::Temporary(i) if i >= given => Var::Local(next + i - given),
                        x => x,
                    }));
                    out.extend(row.0.into_iter().map(|row| Candidate { row, bounded, source }));
                }
                source += 1;
            }
        }
        Ok(out)
    }

    /// The first tuple of axes in lexicographic order, or the last one, in each fiber. At the
    /// first difference of two candidates the better value wins, and without a difference the
    /// candidate that stops earlier. Only the request limits the comparisons. A cap limits the
    /// clauses that each candidate leaves.
    pub(crate) fn optimum(&self, axes: &[Var], first: bool, require_bound: bool) -> Result<Self> {
        let mut found = self.candidates(axes, first)?;
        let contested = |found: &[Candidate]| found.iter().any(|c| c.source != found[0].source);
        if contested(&found) {
            // Each comparison costs more than the test for a point.
            let mut kept = Vec::with_capacity(found.len());
            for candidate in found {
                if joint_feasible(&candidate.row, &[])? {
                    kept.push(candidate);
                }
            }
            found = kept;
        }
        // On a tie the simpler guard stays whole.
        found.sort_by_key(|c| c.row.len());
        let mut left: Vec<_> = found.iter().map(|c| Self(vec![c.row.clone()])).collect();
        let rivals = if contested(&found) { found.as_slice() } else { &[] };
        let mut unlimited = usize::MAX;
        let mut meter = Meter::new(&mut unlimited);
        for (j, rival) in rivals.iter().enumerate() {
            let beaten = rival.beaten(axes, first)?;
            for (i, (own, left)) in found.iter().zip(&mut left).enumerate() {
                if own.source == rival.source || left.0.is_empty() {
                    continue;
                }
                let tie = own.bounded == axes.len() && rival.bounded == axes.len() && j < i;
                let equal = rival.bounded < own.bounded || tie;
                let entries = &beaten[..own.bounded.min(rival.bounded) + usize::from(equal)];
                let worse = Self(entries.iter().flat_map(|f| f.0.iter().cloned()).collect());
                let rest = std::mem::take(left).without_defined(worse, MAX_PIECES, &mut meter)?;
                *left = rest.ok_or(Error::cap(Cap::PresburgerExpansion))?;
            }
        }
        let mut graph = Self::default();
        for (own, left) in found.iter().zip(left) {
            if own.bounded == axes.len() {
                graph.append(left);
            } else if require_bound && left.feasible()? {
                return Err(Error::Unbounded);
            }
        }
        Ok(graph.canonical())
    }
}
