//! The values of relations at calls and marks.
use super::context::Context;
use super::guards::{Slots, defined};
use super::{Indices, all};
use crate::algebra::{Floor, Side, Space};
use crate::name::Var;
use crate::solver::{Atom, Formula, Piece, known};
use crate::{Affine, Error, Name, Relation, Result, Set, Test, invalid};
use num_integer::Integer;
use std::collections::BTreeMap;

/// The values that one relation gives to a statement or to a mark.
pub(super) struct Lookup {
    name: Name,
    target: Name,
    pub(super) arity: usize,
    /// Whether the target is a mark, whose coordinates are the levels around it.
    marks: bool,
    pieces: Vec<Piece>,
}

/// A point of `space` where `points` hold.
fn sample(space: &Space, points: Formula) -> Result<Option<String>> {
    let set = Set::derived(BTreeMap::from([(space.clone(), points)]), &[]);
    Ok(set.sample()?.map(|(point, _)| point.to_string()))
}

/// The inputs with two outputs in `pairs`, of which each has `arity` coordinates.
fn doubled(pairs: &Formula, arity: usize) -> Result<Formula> {
    let twin = |x: Var| Side::Output.index(x).map_or(x, |k| Side::Temporary.var(k));
    let both = pairs.and(&pairs.clone().rename(twin))?;
    let mut doubled = Formula::default();
    for k in 0..arity {
        let (a, b) = (Side::Output.var(k), Side::Temporary.var(k));
        let apart = Atom(Affine::variable(a) - Affine::variable(b), Test::Unequal);
        let outputs = Side::Output.vars(arity).chain(Side::Temporary.vars(arity));
        doubled.append(both.and(&Formula::all([apart]))?.project(outputs)?);
    }
    Ok(doubled)
}

impl Lookup {
    /// The lookups of `relation`, which has one value for each instance of its statements in
    /// `domain` where `facts` hold and the parameters in `fixed` have these values.
    pub(super) fn new(
        domain: &Set,
        (name, relation): &(Name, Relation),
        fixed: &BTreeMap<Var, Affine>,
        facts: &Formula,
    ) -> Result<Vec<Self>> {
        let mut lookups: Vec<Self> = Vec::new();
        for (source, target) in relation.keys() {
            let points = relation.points_in(&(source.clone(), target.clone())).cloned();
            let mut pairs = points.unwrap_or_default().replace(known(fixed));
            pairs = pairs.and(facts)?;
            let instances = domain.points_in(source);
            if let Some(instances) = instances {
                let instances = instances.replace(known(fixed));
                pairs = pairs.and(&instances)?;
                let some = pairs.clone().project(Side::Output.vars(target.arity()))?;
                let missing = instances.and(facts)?.minus(&some)?;
                if let Some(point) = sample(source, missing)? {
                    return Err(invalid(format!("index {name} has no value at {point}")));
                }
            } else if domain.spaces().any(|space| space.name() == source.name()) {
                let source = source.name();
                return Err(invalid(format!("index {name} has the wrong arity for {source}")));
            }
            if let Some(point) = sample(source, doubled(&pairs, target.arity())?)? {
                return Err(invalid(format!("index {name} has several values at {point}")));
            }
            let same = |old: &Self| (old.target, old.arity) == (source.name(), source.arity());
            if lookups.iter().any(same) {
                let source = source.name();
                return Err(invalid(format!("index {name} has values of two shapes for {source}")));
            }
            let axes: Vec<_> = Side::Output.vars(target.arity()).collect();
            lookups.push(Self {
                name: *name,
                target: source.name(),
                arity: source.arity(),
                marks: instances.is_none(),
                pieces: pairs.explicit_pieces(&axes, source.arity())?,
            });
        }
        Ok(lookups)
    }

    /// Whether `other` gives the same index to the same statement or mark.
    pub(super) fn is_twin(&self, other: &Self) -> bool {
        let key = |lookup: &Self| (lookup.name, lookup.target, lookup.arity, lookup.marks);
        key(self) == key(other)
    }

    /// Whether it gives values to `name`, a mark or a statement.
    pub(super) fn is_for(&self, name: Name, marks: bool) -> bool {
        self.marks == marks && self.target == name
    }

    /// The mark that gets the values.
    pub(super) fn mark(&self) -> Option<Name> {
        self.marks.then_some(self.target)
    }

    /// The values in `context`, where `inputs` are the coordinates of a mark. A statement has its
    /// own.
    fn at(
        &self,
        inputs: Option<&BTreeMap<usize, Affine>>,
        context: &Context,
        slots: &mut Slots,
    ) -> Result<Indices> {
        let mut coordinates = BTreeMap::new();
        if let Some(inputs) = inputs {
            for k in 0..self.arity {
                let level = inputs.get(&k).ok_or(Error::Unsupported(
                    "a mark with values below a level that no enclosing node gives",
                ))?;
                coordinates.insert(Side::Input.var(k), level.clone());
            }
            // A mark has a value wherever it runs.
            let mut some = Formula::default();
            for piece in &self.pieces {
                let guards = all(piece.guards());
                let floors = Side::Output.vars(piece.floors().len());
                some.append(defined(piece.floors()).and(&guards)?.project(floors)?);
            }
            if let Some(example) = context.counterexample(&some.replace(known(&coordinates)))? {
                let Self { name, target, .. } = self;
                return Err(invalid(format!(
                    "index {name} has no value for {target} at {example}"
                )));
            }
        }
        let mut cases = Vec::new();
        for piece in &self.pieces {
            let (floors, names) = context.evaluated(piece.floors(), &coordinates)?;
            let guards = all(piece.guards()).replace(known(&names));
            let Some(row) = context.open(&defined(&floors), &guards)? else { continue };
            let is_last = row.is_empty();
            let values = piece.values().iter().map(|value| {
                let value = value.replace(&known(&names));
                let shorter = context.replaced(&value);
                if shorter.terms().len() < value.terms().len() { shorter } else { value }
            });
            let values = slots.forms(&values.collect::<Vec<_>>(), &floors)?;
            cases.push((slots.place(&row, &floors)?, values));
            if is_last {
                break;
            }
        }
        // Some case holds, so the last one needs no test, and one with equal values goes.
        if let Some((mut tests, values)) = cases.pop() {
            tests.clear();
            cases.retain(|(_, other)| *other != values);
            cases.push((tests, values));
        }
        Ok(Indices { name: self.name, cases })
    }
}

/// The values of `lookups` where `present` holds. `None` if it never does.
pub(super) fn indices<'l>(
    lookups: impl Iterator<Item = &'l Lookup>,
    present: impl FnOnce() -> Result<Formula>,
    inputs: Option<&BTreeMap<usize, Affine>>,
    context: &Context,
) -> Result<Option<(Vec<Indices>, Slots)>> {
    let mut slots = Slots::default();
    let mut lookups = lookups.peekable();
    if lookups.peek().is_none() {
        return Ok(Some((vec![], slots)));
    }
    let present = present()?;
    if !context.allows(&present)? {
        return Ok(None);
    }
    let context = context.given_also(&present)?;
    let indices = lookups.map(|lookup| lookup.at(inputs, &context, &mut slots));
    Ok(Some((indices.collect::<Result<_>>()?, slots)))
}

impl Context {
    /// An affine form that equals `floor` here: a tile index around a loop over its tile.
    fn quotient(&self, floor: &Floor) -> Result<Option<Affine>> {
        let Floor { numerator, divisor } = floor;
        let is_index = |x: Var| matches!(x, Var::Input(_) | Var::Temporary(_) | Var::Parameter(_));
        for Atom(form, test) in self.facts() {
            // From `numerator - divisor*index + offset >= 0`.
            let (offset, multiple) = (numerator.clone() - form.clone()).into_linear();
            let is_multiple =
                multiple.iter().all(|(x, c)| is_index(x) && c.is_multiple_of(divisor));
            if *test != Test::Nonnegative || multiple.value().is_some() || !is_multiple {
                continue;
            }
            let candidate =
                Floor { numerator: multiple + Affine::constant(offset), divisor: divisor.clone() };
            let Some(value) = candidate.exact() else { continue };
            let rest = numerator.clone() - value.clone() * divisor.clone();
            let bounds = Atom::remainder_bounds(rest, divisor.clone());
            if let [row] = self.reduced(&Formula::all(bounds)).clauses()
                && self.proves(&Formula::all([]), row)?
            {
                return Ok(Some(value));
            }
        }
        Ok(None)
    }

    /// The floors with their variables replaced by known values, and the values of those that are
    /// affine here.
    fn evaluated(
        &self,
        floors: &[Floor],
        inputs: &BTreeMap<Var, Affine>,
    ) -> Result<(Vec<Floor>, BTreeMap<Var, Affine>)> {
        let mut names = inputs.clone();
        let mut open = Vec::with_capacity(floors.len());
        for (k, Floor { numerator, divisor }) in floors.iter().enumerate() {
            let numerator = self.replaced(&numerator.replace(&known(&names)));
            let floor = Floor { numerator, divisor: divisor.clone() };
            if let Some(value) =
                floor.exact().map_or_else(|| self.quotient(&floor), |f| Ok(Some(f)))?
            {
                names.insert(Side::Output.var(k), value);
            }
            open.push(floor);
        }
        Ok((open, names))
    }
}
