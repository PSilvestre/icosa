//! Conversion between maps and levels.
use super::Schedule;
use crate::algebra::{Floor, Piece, Side, Space};
use crate::name::Var;
use crate::schedule::loops::{Entry, Level};
use crate::solver::{Atom, Formula, locals, witnesses};
use crate::{Affine, Name, Relation, Result, invalid};
use num_traits::{One, Zero};
use std::collections::{BTreeMap, BTreeSet};

/// The level that a clause gives each output, where it determines one.
fn proposals(clause: &[Atom], outputs: impl Iterator<Item = Var>) -> BTreeMap<Var, Level> {
    let mut forms = BTreeMap::<Var, Level>::new();
    for (x, definition) in witnesses(clause, outputs.chain(locals(clause)).collect()) {
        let Some((numerator, divisor)) = definition else { continue };
        let known = |y| forms.get(&y).and_then(Level::affine).cloned();
        let value = numerator.replace(&|y| known(y).unwrap_or_else(|| Affine::variable(y)));
        if divisor.is_one()
            && let [(y, c)] = value.terms()
            && c.is_one()
            && value.intercept().is_zero()
            && let Some(alias) = forms.get(y)
        {
            forms.insert(x, alias.clone());
        } else if value.variables().all(|v| matches!(v, Var::Input(_) | Var::Parameter(_))) {
            forms.insert(x, Level { divisor, ..Level::new(value) });
        }
    }
    forms
}

/// Per output coordinate, the one affine or floor function of the inputs that gives it on the whole
/// graph, if there is one. Clauses can overlap, so the whole graph must satisfy a proposal.
pub(in crate::schedule) fn functions(graph: &Formula, size: usize) -> Result<Vec<Option<Level>>> {
    let outputs = Side::Output.vars(size);
    let clauses = graph.clauses().iter();
    let proposed: Vec<_> = clauses.map(|clause| proposals(clause, outputs.clone())).collect();
    let function = |output: Var| -> Result<Option<Level>> {
        let levels: BTreeSet<_> = proposed.iter().filter_map(|forms| forms.get(&output)).collect();
        for level in levels {
            if graph.is_subset(&level.constraints(output))? {
                return Ok(Some(level.clone()));
            }
        }
        Ok(None)
    };
    outputs.map(function).collect()
}

/// `level` as one floor of an affine form, if it is one. It reads the floors of `piece`.
fn single(level: &Level, piece: &Piece) -> Option<Level> {
    let mut level = level.clone();
    for (k, Floor { numerator, divisor }) in piece.floors().iter().enumerate().rev() {
        let floor = Level { divisor: divisor.clone(), ..Level::new(numerator.clone()) };
        level = level.substitute(Side::Output.var(k), &floor)?;
    }
    Some(level)
}

/// The levels of one statement on `piece`, where each variable of `pinned` has the value at its
/// position in the piece, and the tests that define the quotients they read. Quotient `k` is
/// input coordinate `arity + k`.
fn resolve(
    levels: &[Level],
    pinned: &BTreeMap<Var, usize>,
    piece: &Piece,
    arity: usize,
) -> (Vec<Level>, Formula) {
    let value =
        |x| pinned.get(&x).map_or_else(|| Affine::variable(x), |&k| piece.values()[k].clone());
    let quotient = |x| Side::Output.index(x).map_or(x, |k| Side::Input.var(arity + k));
    let mut read = BTreeSet::new();
    let mut resolved = Vec::with_capacity(levels.len());
    for level in levels {
        let level = Level { value: level.value.replace(&value), ..level.clone() };
        resolved.push(single(&level, piece).unwrap_or_else(|| {
            read.extend(level.value.variables().filter_map(|x| Side::Output.index(x)));
            Level { value: level.value.rename(quotient), ..level }
        }));
    }
    let mut tests = Vec::new();
    // A floor reads only earlier ones.
    for (k, floor) in piece.floors().iter().enumerate().rev() {
        if read.contains(&k) {
            read.extend(floor.numerator.variables().filter_map(|x| Side::Output.index(x)));
            let bounds = floor.bounds(Side::Output.var(k));
            tests.extend(bounds.map(|Atom(form, test)| Atom(form.rename(quotient), test)));
        }
    }
    (resolved, Formula::all(tests))
}

impl Entry {
    /// The times of one statement: coordinate `k` of an anonymous tuple is level `k`. The
    /// other arguments are positions of levels.
    ///
    /// An output that is one affine or floor function on the whole map becomes that level. Any
    /// other output is pinned. [`Error::Invalid`] if the map has several pairs of spaces or
    /// several times for an instance, or if a position does not fit.
    pub(in crate::schedule) fn from_map(
        map: &Relation,
        unordered: &[usize],
        branches: Vec<usize>,
        tail: usize,
    ) -> Result<Self> {
        let mut pairs = map.pair_views();
        let (Some(pair), None) = (pairs.next(), pairs.next()) else {
            return Err(invalid("expected the times of one statement in one space"));
        };
        let arity = pair.target.arity();
        if *pair.target != Space::tuple(Name::ANONYMOUS, arity)? {
            return Err(invalid("expected an anonymous tuple of levels"));
        }
        let mut entry = Self::pinned(pair.source.clone(), pair.points, arity)?;
        if pair.points.clauses().is_empty() {
            entry.levels.fill(Level::new(Affine::default()));
            entry.covered = None;
        }
        if entry.covered.is_some() {
            let pins =
                |level: &Level| level.value.variables().any(|x| matches!(x, Var::Temporary(_)));
            for (level, function) in entry.levels.iter_mut().zip(functions(pair.points, arity)?) {
                if pins(level) {
                    *level = function.unwrap_or_else(|| level.clone());
                }
            }
            if !entry.levels.iter().any(pins) {
                entry.active = entry.covered.take().unwrap_or(entry.active);
            }
        }
        for &at in unordered {
            let level = entry.levels.get_mut(at).filter(|level| !level.unordered);
            level.ok_or_else(|| invalid("an unordered position does not fit"))?.unordered = true;
        }
        Self { branches, tail, ..entry }.positioned()
    }

    /// Disjoint entries for the same instances, without temporaries. Clauses with equal levels
    /// share one entry. A level that is not one floor of an affine form reads quotients, which are
    /// more input coordinates.
    fn cases(&self) -> Result<Vec<Self>> {
        let read = self.levels.iter().flat_map(|level| level.value.variables());
        let read: BTreeSet<_> = read.filter(|x| matches!(x, Var::Temporary(_))).collect();
        let pinned: BTreeMap<_, _> = read.into_iter().zip(0..).collect();
        let unread = |x: &Var| matches!(x, Var::Temporary(_)) && !pinned.contains_key(x);
        let unread: Vec<_> = self.active.names().into_iter().filter(unread).collect();
        let graph = self.active.clone().project(unread)?;
        let graph = graph.rename(|x| pinned.get(&x).map_or(x, |&k| Side::Output.var(k)));
        let outputs: Vec<_> = Side::Output.vars(pinned.len()).collect();
        let arity = self.space.arity();
        let mut groups = BTreeMap::<Vec<Level>, (Formula, Formula)>::new();
        for piece in graph.explicit_pieces(&outputs, arity)? {
            let (levels, quotients) = resolve(&self.levels, &pinned, &piece, arity);
            let (points, active) = groups.entry(levels).or_default();
            let domain = piece.domain();
            active.append(domain.and(&quotients)?);
            points.append(domain);
        }
        let mut cases = Vec::with_capacity(groups.len());
        let mut earlier = Formula::default();
        for (levels, (points, active)) in groups {
            let overlaps = points.intersects(&earlier)?;
            let active = if overlaps { active.minus(&earlier)? } else { active };
            earlier.append(points);
            let (space, branches) = (self.space.clone(), self.branches.clone());
            cases.push(Self { space, active, covered: None, levels, branches, tail: self.tail });
        }
        Ok(cases)
    }
}

/// The marks around a statement, each with the level where it starts.
type Marks = Vec<(usize, Name)>;

impl Schedule {
    /// Entries of [`Self::serial`] that have instances, with levels of one width that read no
    /// temporaries. No instance is in two of them. The levels can read quotients: input
    /// coordinates after those of the statement, which the active points define. Each comes with
    /// the marks around it and the level where each one starts.
    pub(in crate::schedule) fn pieces(&self) -> Result<Vec<(Entry, Marks)>> {
        let mut pieces = Vec::new();
        for (entry, original) in self.serial().times.entries.into_iter().zip(self.times.entries()) {
            let path = original.path();
            let around = self.notes.marks.iter().filter(|mark| path.starts_with(&mark.path));
            let marks: Vec<_> =
                around.map(|mark| (mark.depth, Name::from(mark.name.as_str()))).collect();
            let entries = if entry.covered.is_some() { entry.cases()? } else { vec![entry] };
            pieces.extend(entries.into_iter().map(|entry| (entry, marks.clone())));
        }
        pieces.retain(|(entry, _)| !entry.active.clauses().is_empty());
        Ok(pieces)
    }
}
