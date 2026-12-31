//! Conversion between maps and levels.
use super::Schedule;
use crate::algebra::{Floor, Piece, Side, Space};
use crate::name::Var;
use crate::schedule::loops::{Entry, Level};
use crate::solver::{Atom, Formula, locals, witnesses};
use crate::{Affine, Int, Name, Relation, Result, invalid};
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
/// position in the piece, and the tests that define the quotients they read. If each level is one
/// floor of an affine form, they read none. Otherwise they share them: quotient `k` is input
/// coordinate `arity + k`.
fn resolve(
    levels: &[Level],
    pinned: &BTreeMap<Var, usize>,
    piece: &Piece,
    arity: usize,
) -> (Vec<Level>, Formula) {
    let value =
        |x| pinned.get(&x).map_or_else(|| Affine::variable(x), |&k| piece.values()[k].clone());
    let quotient = |x| Side::Output.index(x).map_or(x, |k| Side::Input.var(arity + k));
    let valued = |level: &Level| Level { value: level.value.replace(&value), ..level.clone() };
    let levels: Vec<_> = levels.iter().map(valued).collect();
    if let Some(single) = levels.iter().map(|level| single(level, piece)).collect() {
        return (single, Formula::all([]));
    }
    let shared = |level: Level| {
        let floor = Floor { numerator: level.value.clone(), divisor: level.divisor.clone() };
        match piece.stated(&floor) {
            Some(value) => Level { value, divisor: Int::one(), ..level },
            None => level,
        }
    };
    let levels: Vec<_> = levels.into_iter().map(shared).collect();
    let read = levels.iter().flat_map(|level| level.value.variables());
    let mut read: BTreeSet<_> = read.filter_map(|x| Side::Output.index(x)).collect();
    let renamed = |level: Level| Level { value: level.value.rename(quotient), ..level };
    let mut tests = Vec::new();
    // A floor reads only earlier ones.
    for (k, floor) in piece.floors().iter().enumerate().rev() {
        if read.contains(&k) {
            read.extend(floor.numerator.variables().filter_map(|x| Side::Output.index(x)));
            let bounds = floor.bounds(Side::Output.var(k));
            tests.extend(bounds.map(|Atom(form, test)| Atom(form.rename(quotient), test)));
        }
    }
    (levels.into_iter().map(renamed).collect(), Formula::all(tests))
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

    /// Disjoint entries for the same instances, without temporaries, each with the tests that
    /// define its quotients. Clauses with equal levels and quotients share one entry.
    fn cases(&self) -> Result<Vec<(Self, Formula)>> {
        let read = self.levels.iter().flat_map(|level| level.value.variables());
        let read: BTreeSet<_> = read.filter(|x| matches!(x, Var::Temporary(_))).collect();
        let pinned: BTreeMap<_, _> = read.into_iter().zip(0..).collect();
        let unread = |x: &Var| matches!(x, Var::Temporary(_)) && !pinned.contains_key(x);
        let unread: Vec<_> = self.active.names().into_iter().filter(unread).collect();
        let graph = self.active.clone().project(unread)?;
        let graph = graph.rename(|x| pinned.get(&x).map_or(x, |&k| Side::Output.var(k)));
        let outputs: Vec<_> = Side::Output.vars(pinned.len()).collect();
        let arity = self.space.arity();
        let mut groups = Vec::<((Vec<Level>, Formula), Formula)>::new();
        for piece in graph.explicit_pieces(&outputs, arity)? {
            let key = resolve(&self.levels, &pinned, &piece, arity);
            match groups.iter_mut().find(|(old, _)| *old == key) {
                Some((_, points)) => points.append(piece.domain()),
                None => groups.push((key, piece.domain())),
            }
        }
        groups.sort_by(|((a, _), _), ((b, _), _)| a.cmp(b));
        let mut cases = Vec::with_capacity(groups.len());
        let mut earlier = Formula::default();
        for ((levels, quotients), points) in groups {
            let overlaps = points.intersects(&earlier)?;
            let active = if overlaps { points.minus(&earlier)? } else { points.clone() };
            let active = active.and(&quotients)?;
            earlier.append(points);
            let (space, branches) = (self.space.clone(), self.branches.clone());
            let case = Self { space, active, covered: None, levels, branches, tail: self.tail };
            cases.push((case, quotients));
        }
        Ok(cases)
    }
}

/// Instances of one statement whose levels read no temporaries. The levels can read quotients:
/// input coordinates after those of the statement, which the active points define.
pub(in crate::schedule) struct Fragment {
    pub(in crate::schedule) entry: Entry,
    /// The tests that define the quotients.
    pub(in crate::schedule) quotients: Formula,
    /// The marks around it, each with the level where it starts.
    pub(in crate::schedule) marks: Vec<(usize, Name)>,
}

/// Whether an input of a fragment is a quotient and no coordinate of its statement.
pub(in crate::schedule) fn is_quotient(x: Var, arity: usize) -> bool {
    Side::Input.index(x) >= Some(arity)
}

impl Schedule {
    /// The fragments of [`Self::serial`] that have instances, with levels of one width. No instance is
    /// in two of them.
    pub(in crate::schedule) fn fragments(&self) -> Result<Vec<Fragment>> {
        let mut fragments = Vec::new();
        for (entry, original) in self.serial().times.entries.into_iter().zip(self.times.entries()) {
            let path = original.path();
            let around = self.notes.marks.iter().filter(|mark| path.starts_with(&mark.path));
            let marks: Vec<_> =
                around.map(|mark| (mark.depth, Name::from(mark.name.as_str()))).collect();
            let entries = if entry.covered.is_some() {
                entry.cases()?
            } else {
                vec![(entry, Formula::all([]))]
            };
            let fragment = |(entry, quotients)| Fragment { entry, quotients, marks: marks.clone() };
            fragments.extend(entries.into_iter().map(fragment));
        }
        fragments.retain(|fragment| !fragment.entry.active.clauses().is_empty());
        Ok(fragments)
    }
}
