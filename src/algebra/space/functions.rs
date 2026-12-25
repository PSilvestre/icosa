//! Single-valued and injective relations, and the extrema of each fiber.
use super::{Pieces, Relation, Set, Side, bind, coordinates, endpoint, lex_less, pivot, rename};
use crate::algebra::{Point, Space};
use crate::name::Var;
use crate::runtime::Traversal;
use crate::solver::{Atom, Formula, Test, definitions, locals, optional_proof};
use crate::{Int, Result, Values, invalid};
use num_traits::{One, Signed};
use std::collections::BTreeMap;

/// A partial piecewise quasi-affine function represented by its exact graph.
/// The graph can contain floors, parameter guards and disjoint residue classes.
#[derive(Clone, Debug)]
pub struct Piecewise(pub(in crate::algebra) Relation);

impl Piecewise {
    /// Borrow the exact graph, including its parameter and tuple declarations.
    pub fn graph(&self) -> &Relation {
        &self.0
    }

    /// Consume the function and return its graph without cloning the relation.
    pub fn into_graph(self) -> Relation {
        self.0
    }

    pub fn evaluate(&self, input: &Point, params: &Values) -> Result<Option<Point>> {
        if input.coordinates.len() != input.space.arity() {
            return Err(invalid("point arity mismatch"));
        }
        let fixed = Formula::all(coordinates(input, Side::Input));
        for ((a, b), f) in &self.0.0 {
            if a == &input.space
                && let Some(values) = bind(f, params)?.and(&fixed)?.sample()?
            {
                return Ok(Some(Point::from_values(b, Side::Output, &values)));
            }
        }
        Ok(None)
    }
}

fn determined(f: &Formula, side: Side, n: usize) -> bool {
    let Some((row, rest)) = f.clauses().split_first() else { return true };
    // A common defining equality survives arbitrary unions of guards.
    if (0..n).all(|i| {
        row.iter().any(|atom| {
            pivot(atom, side).is_some_and(|(j, _)| i == j) && rest.iter().all(|r| r.contains(atom))
        })
    }) {
        return true;
    }
    if !rest.is_empty() {
        return false;
    }
    let mut vars = locals(row);
    vars.extend(side.vars(n));
    definitions(row, vars).is_some()
}

fn conflicts(f: &Formula, side: Side, n: usize) -> Result<bool> {
    if let Some(conflict) = f.difference_conflict(|x| side.index(x).is_some(), n)? {
        return Ok(conflict);
    }
    let other = rename(f, side, Side::Temporary);
    f.intersects(&other.and(&lex_less(side, Side::Temporary, n))?)
}

pub(in crate::algebra) fn unique_in_space(f: &Formula, side: Side, n: usize) -> Result<bool> {
    Ok(determined(f, side, n) || !conflicts(f, side, n)?)
}

/// The value that a unit equality of every clause gives `x`.
fn fixed_value(f: &Formula, x: Var) -> Option<Int> {
    let mut values = f.clauses().iter().map(|row| {
        row.iter().find_map(|Atom(form, test)| {
            let c = form.coefficient(x).filter(|c| c.abs().is_one())?;
            (*test == Test::Equal && form.iter().len() == 1).then(|| -form.intercept() * c)
        })
    });
    let first = values.next()??;
    values.all(|value| value.as_ref() == Some(&first)).then_some(first)
}

/// The parts with each value of `x`, or all of them together when one part has no fixed value.
/// Two parts with different values share no point.
fn by_value(parts: Vec<&Formula>, x: Var) -> Vec<Vec<&Formula>> {
    let Some(values) = parts.iter().map(|f| fixed_value(f, x)).collect::<Option<Vec<_>>>() else {
        return vec![parts];
    };
    let mut classes = BTreeMap::<_, Vec<_>>::new();
    for (value, part) in values.into_iter().zip(parts) {
        classes.entry(value).or_default().push(part);
    }
    classes.into_values().collect()
}

/// Whether no two parts share a point, whatever their coordinates of `side`.
fn disjoint(parts: &[&Formula], side: Side, visits: &mut Traversal) -> Result<bool> {
    for (i, f) in parts.iter().enumerate().skip(1) {
        let other = rename(f, side, Side::Temporary);
        for g in &parts[..i] {
            visits.step()?;
            if g.intersects(&other)? {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

impl Set {
    /// Whether the set has at most one point at each parameter valuation.
    pub fn is_singleton(&self) -> Result<bool> {
        let graph = self.map_pieces(|space, f| {
            Ok(((Space::SCALAR, space.clone()), rename(f, Side::Input, Side::Output)))
        })?;
        graph.is_single_valued()
    }
}

impl Relation {
    /// Is each input paired with at most one output across all tuple spaces?
    pub fn is_single_valued(&self) -> Result<bool> {
        self.unique(Side::Output)
    }

    /// Is each output paired with at most one input across all tuple spaces?
    pub fn is_injective(&self) -> Result<bool> {
        self.unique(Side::Input)
    }

    // Duplicate only the coordinates being tested. Both witnesses share
    // the other endpoint and parameters, but have independent locals.
    fn unique(&self, side: Side) -> Result<bool> {
        let mut visits = Traversal::default();
        for (pair, f) in &self.0 {
            visits.add(f.clauses().len().max(1))?;
            let n = endpoint(pair, side).arity();
            if !unique_in_space(f, side, n)? {
                return Ok(false);
            }
        }
        self.disjoint_spaces(side)
    }

    // Different tuple spaces are unequal even at identical coordinates.
    // An extremum selected within each space still needs this check.
    pub(in crate::algebra) fn disjoint_spaces(&self, side: Side) -> Result<bool> {
        if self.0.len() < 2 {
            return Ok(true);
        }
        let other = side.opposite();
        let mut groups = BTreeMap::<_, Vec<_>>::new();
        let mut visits = Traversal::default();
        for (pair, f) in &self.0 {
            visits.step()?;
            if !f.clauses().is_empty() {
                groups.entry(endpoint(pair, other)).or_default().push(f);
            }
        }
        for (shared, parts) in groups {
            let mut classes = vec![parts];
            for x in other.vars(shared.arity()) {
                let split = classes.into_iter().flat_map(|parts| by_value(parts, x));
                classes = split.filter(|parts| parts.len() > 1).collect();
                visits.add(classes.iter().map(Vec::len).sum())?;
            }
            for parts in classes {
                if !disjoint(&parts, side, &mut visits)? {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }

    /// Select lexicographic minima independently per source and target space. An input whose
    /// outputs have no minimum is absent.
    pub fn first(&self) -> Result<Self> {
        self.extreme(true, false)
    }

    /// Like [`Self::first`], with the reverse order.
    pub fn last(&self) -> Result<Self> {
        self.extreme(false, false)
    }

    fn extreme(&self, first: bool, require_bound: bool) -> Result<Self> {
        let mut out = self.with_pieces(Pieces::new());
        let mut visits = Traversal::default();
        for (pair @ (_, target), f) in &self.0 {
            visits.add(f.clauses().len().max(1))?;
            let n = target.arity();
            // A clause without a bound matters only where no other clause has a better output.
            // An undecided conflict only costs the search for the optimum.
            let functional = determined(f, Side::Output, n)
                || (f.clauses().len() > 1
                    && optional_proof(conflicts(f, Side::Output, n).map(Some))? == Some(false));
            let selected = if functional {
                f.clone()
            } else {
                let axes: Vec<_> = Side::Output.vars(n).collect();
                f.optimum(&axes, first, require_bound)?
            };
            out.0.insert(pair.clone(), selected);
        }
        Ok(out)
    }

    /// Select a partial function. Distinct output spaces must have disjoint inputs.
    /// Returns [`Error::Unbounded`](crate::Error::Unbounded) if a nonempty fiber has no minimum.
    pub fn lex_min(&self) -> Result<Piecewise> {
        self.optimum(true)
    }

    /// Like [`Self::lex_min`], with the reverse order.
    pub fn lex_max(&self) -> Result<Piecewise> {
        self.optimum(false)
    }

    fn optimum(&self, first: bool) -> Result<Piecewise> {
        let graph = self.extreme(first, true)?;
        // Each pair of spaces already has one output per input.
        if !graph.disjoint_spaces(Side::Output)? {
            return Err(invalid("multi-valued function"));
        }
        Ok(Piecewise(graph))
    }
}
