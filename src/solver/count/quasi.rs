//! Optimize or threshold a sum of floors without separating correlated quotients.
use super::{Affine, Error, Formula, Int, Polynomial, Result, region};
use crate::name::Var;
use crate::solver::{Atom, check_size, next_index, temporary_index};
use num_integer::Integer;
use num_traits::{One, Zero};
use std::collections::BTreeMap;

// For f = dq + r, floor((f + a)/d) equals q + floor(a/d) plus a
// unit step at r = d - (a mod d). Share q and partition only at those
// breakpoints. The number of intervals is independent of the period.
#[derive(Default)]
struct Shifts {
    anchor: Int,
    weight: Int,
    jumps: BTreeMap<Int, Int>,
}

impl Shifts {
    fn add(&mut self, offset: &Int, d: &Int, weight: &Int) -> Int {
        // Anchor at the first offset so an isolated floor never splits.
        let (base, rem) = (offset - &self.anchor).div_mod_floor(d);
        self.weight += weight;
        if !rem.is_zero() {
            *self.jumps.entry(d - rem).or_default() += weight;
        }
        base * weight
    }

    fn split(
        self,
        source: &[(Formula, Affine)],
        remainder: &Affine,
        d: Int,
    ) -> Result<Vec<(Formula, Affine)>> {
        let width = self.jumps.len() + 1;
        check_size(source.len(), width)?;
        let mut out = Vec::new();
        let mut lo = Int::zero();
        let mut shift = Int::zero();
        for (hi, jump) in self.jumps.into_iter().chain([(d, Int::zero())]) {
            let interval = Formula::all(Atom::remainder_bounds(
                remainder.clone() - Affine::constant(lo.clone()),
                &hi - lo,
            ));
            for (guard, objective) in source {
                if width > 1 {
                    region()?;
                }
                out.push((
                    guard.and(&interval)?,
                    objective.clone() + Affine::constant(shift.clone()),
                ));
            }
            lo = hi;
            shift += jump;
        }
        Ok(out)
    }
}

struct Branches {
    scale: Int,
    quotients: Vec<Var>,
    pieces: Vec<(Formula, Affine)>,
}

pub(super) fn feasible<T>(value: Option<T>) -> Result<T> {
    value.ok_or_else(|| crate::invalid("empty polynomial chamber"))
}

impl Polynomial {
    fn branches(&self, guard: &Formula) -> Result<Branches> {
        let scale = self.coefficient_scale();
        let mut objective = Affine::default();
        let mut groups = BTreeMap::<(Affine, Int), Shifts>::new();
        for (coefficient, factors) in self.terms() {
            let weight = (coefficient * &scale).to_integer();
            let term = match factors {
                [] => Affine::constant(weight),
                [(f, d)] if d.is_one() => f.clone() * weight,
                [(f, d)] => {
                    let (offset, base) = f.clone().into_linear();
                    let shifts = groups
                        .entry((base, d.clone()))
                        .or_insert_with(|| Shifts { anchor: offset.clone(), ..Default::default() });
                    Affine::constant(shifts.add(&offset, d, &weight))
                }
                _ => return Err(Error::Unsupported("nonlinear polynomial threshold")),
            };
            objective = objective + term;
        }
        let factors = self.terms().flat_map(|(_, args)| args).flat_map(|(f, _)| f.variables());
        let first = next_index(guard.variables().chain(factors), temporary_index);
        let quotients: Vec<_> = (first..).map(Var::Temporary).take(groups.len()).collect();
        let mut pieces = vec![(guard.clone(), objective)];
        for (&x, ((f, d), shifts)) in quotients.iter().zip(groups) {
            let quotient = Affine::variable(x);
            let value = quotient.clone() * shifts.weight.clone();
            let f = f + Affine::constant(shifts.anchor.clone());
            for (_, objective) in &mut pieces {
                *objective = std::mem::take(objective) + value.clone();
            }
            pieces = shifts.split(&pieces, &(f - quotient * d.clone()), d)?;
        }
        Ok(Branches { scale, quotients, pieces })
    }

    pub(super) fn linear_max(&self, guard: &Formula) -> Result<Int> {
        let branches = self.branches(guard)?;
        let mut best = None;
        for (domain, value) in branches.pieces {
            best = best.max(domain.linear_maximum(&value)?);
        }
        let top = feasible(best)?;
        debug_assert!(top.is_multiple_of(&branches.scale));
        Ok(top / branches.scale)
    }

    pub(crate) fn above(&self, guard: &Formula, limit: &Int) -> Result<Formula> {
        region()?;
        let branches = self.branches(guard)?;
        let lower = Affine::constant((limit + Int::one()) * branches.scale);
        let mut out = Formula::default();
        for (domain, value) in branches.pieces {
            let test = Formula::all([Atom::ge(value - lower.clone())]);
            out.append(domain.and(&test)?.project(branches.quotients.iter().copied())?);
        }
        Ok(out)
    }
}
