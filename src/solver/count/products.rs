//! At a fixed parameter value, disconnected blocks form a Cartesian product.
//! Only counted coordinates connect blocks. A floor that uses two blocks
//! couples them just like a constraint does.
use super::{Affine, Clause, Formula, Output, Polynomial, Result, region};
use crate::Rational;
use crate::name::Var;
use crate::solver::{check_size, components};
use num_traits::One;
use std::collections::BTreeMap;

// Chain the variables of one expression into a single component.
pub(super) fn connect(vars: impl Iterator<Item = Var>) -> impl Iterator<Item = (Var, Var)> {
    let mut previous = None;
    vars.filter_map(move |x| previous.replace(x).map(|y| (x, y)))
        .flat_map(|(x, y)| [(x, y), (y, x)])
}

#[derive(Clone, Default)]
struct Block {
    axes: Vec<Var>,
    row: Clause,
}

fn blocks(
    row: &Clause,
    axes: &[Var],
    weight: &Polynomial,
) -> Option<(Vec<Block>, BTreeMap<Var, usize>)> {
    let index: BTreeMap<_, _> = axes.iter().copied().zip(0..).collect();
    let floors = weight.terms().flat_map(|(_, m)| m.iter().map(|(f, _)| f));
    let edges = row.iter().map(|a| &a.0).chain(floors).flat_map(|f| {
        connect(f.variables().filter(|x| index.contains_key(x)))
            .map(|(x, y)| (index[&x], index[&y]))
    });
    let groups = components(axes.len(), edges);
    let count = groups.iter().max()? + 1;
    if count == 1 {
        return None;
    }
    let owners: BTreeMap<_, _> = axes.iter().copied().zip(groups).collect();
    let mut blocks = vec![Block::default(); count];
    for &x in axes {
        blocks[owners[&x]].axes.push(x);
    }
    for atom in row {
        let owner = owner(&atom.0, &owners);
        blocks[owner].row.push(atom.clone());
    }
    Some((blocks, owners))
}

// Parameter-only constraints and factors occur once, on the first block.
fn owner(f: &Affine, owners: &BTreeMap<Var, usize>) -> usize {
    f.variables().find_map(|x| owners.get(&x).copied()).unwrap_or_default()
}

pub(super) fn integrate(
    row: &Clause,
    axes: &[Var],
    weight: &Polynomial,
    out: &mut Output,
    sum: impl Fn(&Formula, &[Var], &Polynomial) -> Result<Output>,
) -> Result<bool> {
    if axes.len() < 2 || weight.empty() {
        return Ok(false);
    }
    let Some((blocks, owners)) = blocks(row, axes, weight) else { return Ok(false) };
    for (coefficient, monomial) in weight.terms() {
        let mut powers = vec![Vec::new(); blocks.len()];
        for factor in monomial {
            powers[owner(&factor.0, &owners)].push(factor.clone());
        }
        let mut products = vec![(Formula::all([]), Vec::new())];
        for (i, (block, powers)) in blocks.iter().zip(powers).enumerate() {
            let scale = if i == 0 { coefficient.clone() } else { Rational::one() };
            let weight = Polynomial::monomial(powers, scale);
            let pieces = sum(&Formula(vec![block.row.clone()]), &block.axes, &weight)?;
            check_size(products.len(), pieces.len())?;
            let mut next = Vec::new();
            for (guard, mut factors) in products {
                for (j, (other, value)) in pieces.iter().enumerate() {
                    region()?;
                    let common = guard.and(other)?;
                    if common.sample()?.is_some() {
                        let mut joined = if j + 1 == pieces.len() {
                            std::mem::take(&mut factors)
                        } else {
                            factors.clone()
                        };
                        joined.push(value.clone());
                        next.push((common, joined));
                    }
                }
            }
            // Even when a factor vanishes, check later blocks for unbounded fibers.
            products = next;
        }
        for (guard, factors) in products {
            out.push((guard, Polynomial::factored(factors)?));
        }
    }
    Ok(true)
}
