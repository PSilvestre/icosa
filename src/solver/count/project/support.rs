//! Signed sums of projected indicators. Keep the integer preimage of
//! each term until after Boolean operations, then specialize its section.
use super::{Affine, Atom, Clause, Formula, Result, Var, next_index, region};
use crate::Int;
use crate::solver::{Test, local_index, simplify};
use num_traits::Zero;
use std::collections::BTreeMap;

fn excluded(Atom(f, test): &Atom) -> bool {
    matches!(test, Test::Unequal | Test::Divisible(_, false)) && f.variables().any(Var::is_local)
}

// Splitting a hidden disequality produces overlapping images. A negative
// residue test has a unique quotient with remainder in [1,d).
fn pieces(row: &Clause) -> Result<Vec<Clause>> {
    let mut next = next_index(row.iter().flat_map(|a| a.0.variables()), local_index);
    let mut pieces = vec![Clause::new()];
    for atom @ Atom(expr, test) in row {
        match test {
            _ if !excluded(atom) => {
                for part in &mut pieces {
                    part.push(atom.clone());
                }
            }
            Test::Unequal => {
                crate::solver::check_size(pieces.len(), 2)?;
                crate::runtime::expansion(pieces.len().saturating_mul(row.len()))?;
                let mut other = pieces.clone();
                for (positive, negative) in pieces.iter_mut().zip(&mut other) {
                    region()?;
                    positive.push(Atom::ge(expr.clone() - Affine::constant(1)));
                    negative.push(Atom::ge(-expr.clone() - Affine::constant(1)));
                }
                pieces.extend(other);
            }
            Test::Divisible(d, false) => {
                let q = Affine::variable(Var::Local(next));
                next += 1;
                let remainder = expr.clone() - q * d.clone() - Affine::constant(1);
                for part in &mut pieces {
                    part.extend(Atom::remainder_bounds(remainder.clone(), d - 1));
                }
            }
            _ => unreachable!(),
        }
    }
    Ok(pieces.into_iter().filter_map(simplify).collect())
}

/// Signed clauses. At each point the coefficients of the clauses that hold sum to one if the
/// point has a witness, else to zero.
pub(super) type Terms = Vec<(Clause, Int)>;

/// Add the points of `part` to those of `sum`, which has the series F + G - F ⊙ G.
/// The Hadamard product requires the same visible exponent and independent witnesses on the
/// two sides. `Formula::and` scopes those witnesses apart. Identical terms cancel.
pub(super) fn merge(sum: &mut BTreeMap<Clause, Int>, part: Terms) -> Result<()> {
    let mut delta = Vec::new();
    for (right, d) in part {
        let product = Formula(vec![right.clone()]);
        for (left, c) in sum.iter() {
            region()?;
            let both = Formula(vec![left.clone()]).and(&product)?;
            delta.extend(both.0.into_iter().map(|row| (row, -c * &d)));
        }
        delta.push((right, d));
    }
    for (row, c) in delta {
        *sum.entry(row).or_default() += c;
    }
    sum.retain(|_, c| !c.is_zero());
    Ok(())
}

pub(super) fn union(f: &Formula) -> Result<BTreeMap<Clause, Int>> {
    if let [row] = f.0.as_slice()
        && !row.iter().any(excluded)
    {
        return Ok(BTreeMap::from([(row.clone(), 1.into())]));
    }
    let mut sum = BTreeMap::<Clause, Int>::new();
    for row in &f.0 {
        for piece in pieces(row)? {
            region()?;
            merge(&mut sum, vec![(piece, Int::ONE)])?;
        }
    }
    Ok(sum)
}
