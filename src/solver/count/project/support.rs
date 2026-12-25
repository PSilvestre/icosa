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

// The Hadamard product requires the same visible exponent and independent
// witnesses on the two sides. Formula::and scopes those witnesses apart.
// A union has series F + G - F ⊙ G. Cancel identical terms before counting.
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
            let right = Formula(vec![piece.clone()]);
            let mut delta = vec![(piece, Int::ONE)];
            for (prior, coefficient) in &sum {
                region()?;
                let left = Formula(vec![prior.clone()]);
                delta.extend(left.and(&right)?.0.into_iter().map(|row| (row, -coefficient)));
            }
            for (term, c) in delta {
                *sum.entry(term).or_default() += c;
            }
            sum.retain(|_, c| !c.is_zero());
        }
    }
    Ok(sum)
}
