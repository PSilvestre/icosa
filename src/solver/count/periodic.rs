//! A quasi-polynomial in one variable as one polynomial per residue class.
use super::{Affine, Int, Polynomial, Result, symbolic::period};
use crate::{Rational, runtime::Traversal};
use num_integer::Integer;
use num_traits::{One, ToPrimitive, Zero};
use std::collections::BTreeMap;

impl Polynomial {
    /// The same function of its only variable x as a sum of xᵏ cₖ(x mod p), if that has fewer
    /// terms. Each cₖ = c is c(0) + (c(0) - c(p-1)) ⌊x/p⌋ + Σ (c(r) - c(r-1)) ⌊(x-r+p)/p⌋ over
    /// 0 < r < p.
    pub(super) fn by_residue(&self) -> Result<Option<Self>> {
        if self.is_product() {
            return Ok(None);
        }
        let mut vars = self.terms().flat_map(|(_, args)| args).flat_map(|(f, _)| f.variables());
        let Some(x) = vars.next() else { return Ok(None) };
        if vars.any(|v| v != x) {
            return Ok(None);
        }
        let size = self.terms().count();
        let degree = self.terms().map(|(_, args)| args.len()).max().unwrap_or_default();
        let step = period(self, x, &Int::one());
        let Some(classes) = step.to_usize() else { return Ok(None) };
        if (degree + 1).saturating_mul(classes.saturating_add(1)) >= size {
            return Ok(None);
        }

        // Share the value of each floor between the terms, over one denominator.
        let scale = self.coefficient_scale();
        let mut ids = BTreeMap::new();
        let mut floors = Vec::new();
        let mut terms = Vec::with_capacity(size);
        for (c, args) in self.terms() {
            let mut indices = Vec::with_capacity(args.len());
            for floor in args {
                let next = floors.len();
                let id = *ids.entry(floor).or_insert(next);
                if id == next {
                    floors.push(floor);
                }
                indices.push(id);
            }
            terms.push(((c * &scale).to_integer(), indices));
        }
        let value = |v: &Int| -> Int {
            let at: Vec<Int> = floors
                .iter()
                .map(|(f, d)| {
                    let slope = f.coefficient(x).cloned().unwrap_or_default();
                    (slope * v + f.intercept()).div_floor(d)
                })
                .collect();
            terms.iter().map(|(c, ids)| ids.iter().fold(c.clone(), |t, &i| t * &at[i])).sum()
        };

        let mut visits = Traversal::default();
        let mut table = vec![Vec::new(); degree + 1];
        for r in 0..classes {
            visits.add((degree + 1) * size)?;
            let nodes: Vec<Int> = (0..=degree).map(|j| &step * j + r).collect();
            let values = nodes.iter().map(value).collect();
            for (column, c) in table.iter_mut().zip(interpolate(&nodes, values, &step, &scale)) {
                column.push(c);
            }
        }

        let mut out = Self::default();
        for (k, column) in table.iter().enumerate() {
            let power = vec![(Affine::variable(x), Int::one()); k];
            out.insert(power.clone(), column[0].clone());
            let mut before = &column[classes - 1];
            for (r, c) in column.iter().enumerate() {
                let shift = Affine::constant((classes - r) % classes);
                let mut args = power.clone();
                args.push((Affine::variable(x) + shift, step.clone()));
                out.insert(args, c - before);
                before = c;
            }
        }
        Ok(Some(out))
    }
}

/// The coefficients, by ascending powers, of the polynomial with `values[j] / scale` at `nodes[j]`.
/// The nodes are `step` apart.
fn interpolate(nodes: &[Int], mut values: Vec<Int>, step: &Int, scale: &Int) -> Vec<Rational> {
    // Newton's divided differences, then Horner's rule.
    let mut unit = scale.clone();
    let mut newton = Vec::with_capacity(nodes.len());
    for j in 1..=nodes.len() {
        newton.push(Rational::new(values[0].clone(), unit.clone()));
        unit *= step * j;
        values = values.windows(2).map(|w| &w[1] - &w[0]).collect();
    }
    let mut out = vec![Rational::zero(); nodes.len()];
    for (node, constant) in nodes.iter().zip(newton).rev() {
        let mut carry = constant;
        for c in &mut out {
            let next = &carry - &*c * node;
            carry = std::mem::replace(c, next);
        }
    }
    out
}
