//! Operations on exact graphs. Temporary coordinates belong to the right operand.
use super::{Piecewise, Relation, Set, Side, lex_less, rename};
use crate::name::Var;
use crate::solver::{Atom, Formula, check_size};
use crate::{Affine, Error, Int, Result, invalid};

impl TryFrom<Relation> for Piecewise {
    type Error = Error;

    /// Check that each input has at most one output, including the tuple name.
    fn try_from(graph: Relation) -> Result<Self> {
        if !graph.is_single_valued()? {
            return Err(invalid("multi-valued function"));
        }
        Ok(Self(graph))
    }
}

impl Piecewise {
    /// Apply `next` to this function's output.
    pub fn then(&self, next: &Self) -> Result<Self> {
        self.0.then(&next.0).map(Self)
    }

    /// Keep inputs in `domain`.
    pub fn restrict(&self, domain: &Set) -> Result<Self> {
        self.0.restrict_domain(domain).map(Self)
    }

    /// Add coordinates where both functions have a value in the same output space.
    pub fn add(&self, other: &Self) -> Result<Self> {
        self.combine(other, |a, b, _| sum(a, b, false))
    }

    /// Subtract coordinates on matching input and output spaces.
    pub fn sub(&self, other: &Self) -> Result<Self> {
        self.combine(other, |a, b, _| sum(a, b, true))
    }

    /// Multiply every output coordinate by the same integer, preserving the domain.
    pub fn scale(&self, factor: impl Into<Int>) -> Result<Self> {
        let factor = factor.into();
        let graph = self.0.refine(|key, f| {
            let n = key.1.arity();
            let equations = Side::Output
                .vars(n)
                .zip(Side::Temporary.vars(n))
                .map(|(y, x)| Atom::eq(Affine::variable(y) - Affine::variable(x) * factor.clone()));
            let input = rename(f, Side::Output, Side::Temporary);
            input.conjoin(Formula::all(equations))?.project(Side::Temporary.vars(n))
        })?;
        Ok(Self(graph))
    }

    /// Lexicographically smaller output on matching input and output spaces.
    pub fn min(&self, other: &Self) -> Result<Self> {
        self.combine(other, |a, b, n| select(a, b, n, true))
    }

    /// Lexicographically larger output on matching input and output spaces.
    pub fn max(&self, other: &Self) -> Result<Self> {
        self.combine(other, |a, b, n| select(a, b, n, false))
    }

    fn combine(
        &self,
        other: &Self,
        operation: impl Fn(&Formula, &Formula, usize) -> Result<Formula> + Sync,
    ) -> Result<Self> {
        let right = other.graph();
        self.0
            .transform(right.parameters(), |key, left| {
                let rhs = rename(right.0.get(key)?, Side::Output, Side::Temporary);
                let n = key.1.arity();
                Some(operation(left, &rhs, n).and_then(|f| f.project(Side::Temporary.vars(n))))
            })
            .map(Self)
    }
}

// For z = a ± b, constrain z ∓ b by the graph of a.
fn sum(a: &Formula, b: &Formula, subtract: bool) -> Result<Formula> {
    let shifted = a.replace(|x| {
        let value = Affine::variable(x);
        let Var::Output(i) = x else { return value };
        let term = Affine::variable(Var::Temporary(i.into()));
        if subtract { value + term } else { value - term }
    });
    shifted.and(b)
}

// Give ties to the left. Both branches retain both domain guards.
fn select(left: &Formula, right: &Formula, n: usize, minimum: bool) -> Result<Formula> {
    let joint = left.and(right)?;
    if n == 0 || joint.clauses().is_empty() {
        return Ok(joint);
    }
    // The two strict orders together contain n * (n + 1) tests.
    check_size(n, n + 1)?;
    let (first, second) =
        if minimum { (Side::Output, Side::Temporary) } else { (Side::Temporary, Side::Output) };
    let mut order = lex_less(first, second, n);
    let same = first
        .vars(n)
        .zip(second.vars(n))
        .map(|(i, j)| Atom::eq(Affine::variable(i) - Affine::variable(j)));
    order.push_clause(same.collect());
    let mut selected = joint.and(&order)?;
    let other = joint.and(&lex_less(second, first, n))?;
    selected.append(other.rename(|v| match v {
        Var::Output(i) => Var::Temporary(i.into()),
        Var::Temporary(i) => Side::Output.var(i as usize),
        v => v,
    }));
    Ok(selected)
}
