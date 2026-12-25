//! Moves of a guided search. Each one keeps an injective timestamp injective.
use crate::variables;
use icosa::algebra::Index;
use icosa::schedule::Entry;
use icosa::{Expr, Name, Relation, Result, Schedule, tuple};
use std::collections::BTreeSet;

/// Axis indices refer to the levels of the current [`Schedule::serial`], starting at zero.
#[derive(serde::Serialize, Clone, Debug, PartialEq, Eq)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Transformation {
    /// Move an iteration coordinate outside preceding statement phases.
    Fuse {
        phase: usize,
        axis: usize,
    },
    /// Lift an existing statement phase outside an iteration coordinate.
    Distribute {
        phase: usize,
        axis: usize,
    },
    /// Promote a statement and its required predecessors.
    Sequence {
        through: Name,
    },
    /// Translate one statement, keeping the old coordinate to break ties.
    Shift {
        statement: Name,
        axis: usize,
        by: i32,
    },
    Interchange {
        a: usize,
        b: usize,
    },
    Tile {
        axis: usize,
        size: u32,
        width: usize,
    },
}

/// The levels that can iterate within a statement, then those that only separate statements.
pub(super) fn axes(schedule: &Schedule) -> (Vec<usize>, Vec<usize>) {
    let serial = schedule.serial();
    let entries: Vec<_> = serial.times().entries().map(Entry::levels).collect();
    let (mut loops, mut phases) = (Vec::new(), Vec::new());
    for axis in 0..entries.first().map_or(0, |levels| levels.len()) {
        let mut levels = entries.iter().map(|levels| &levels[axis]);
        let varies = |(index, _)| !matches!(index, Index::Parameter(_));
        if levels.clone().any(|level| Index::terms(&level.value).any(varies)) {
            loops.push(axis);
        } else if levels.next().is_some_and(|first| levels.any(|level| level != first)) {
            phases.push(axis);
        }
    }
    (loops, phases)
}

impl Transformation {
    /// Change the serial times of `schedule` and check the result. A sequence runs the
    /// statements of `first` before all others.
    pub(super) fn apply(&self, schedule: &Schedule, first: &BTreeSet<Name>) -> Result<Schedule> {
        let problem = schedule.problem();
        if matches!(self, Self::Sequence { .. }) && first.len() == problem.domain().spaces().len() {
            return Ok(schedule.clone());
        }
        let map = schedule.map()?;
        let moved = map.by_space().map(|(source, target, times)| {
            let old = variables(target.arity());
            let new = self.levels(old.clone(), source.name(), first);
            times.then(&tuple("", old).to(tuple("", new), [])?)
        });
        Schedule::from_map(problem.clone(), &moved.collect::<Result<Relation>>()?)
    }

    /// The new levels of `statement` in terms of its old ones.
    fn levels(&self, mut levels: Vec<Expr>, statement: Name, first: &BTreeSet<Name>) -> Vec<Expr> {
        match *self {
            Self::Fuse { phase, axis } => levels[phase..=axis].rotate_right(1),
            Self::Distribute { phase, axis } => levels[axis..=phase].rotate_right(1),
            Self::Sequence { .. } => {
                levels.insert(0, Expr::constant(i32::from(!first.contains(&statement))));
            }
            Self::Shift { statement: shifted, axis, by } => {
                let original = levels[axis].clone();
                if statement == shifted {
                    levels[axis] = original.clone() + by;
                }
                levels.push(original);
            }
            Self::Interchange { a, b } => levels.swap(a, b),
            Self::Tile { axis, size, width } => {
                let band = levels[axis..axis + width].iter();
                let tiles: Vec<_> = band.map(|level| level.clone().floor_div(size)).collect();
                levels.splice(axis..axis, tiles);
            }
        }
        levels
    }
}
