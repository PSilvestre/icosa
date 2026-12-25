//! Moves of a guided search. Each one keeps an injective timestamp injective.
use super::edit::tile;
use super::{Band, Level, Notes, Schedule};
use crate::name::Var;
use crate::runtime::Traversal;
use crate::{Affine, Name, Result, invalid};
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

impl Schedule {
    /// The levels that can iterate within a statement, then those that only separate statements.
    pub(in crate::schedule) fn axes(&self) -> Result<(Vec<usize>, Vec<usize>)> {
        let times = self.serial().times;
        let mut loops = Vec::new();
        let mut phases = Vec::new();
        let mut visits = Traversal::default();
        for axis in 0..times.width() {
            let mut first = None;
            let mut distinct = false;
            for entry in times.entries() {
                visits.step()?;
                let level = &entry.levels[axis];
                let varies = |x| matches!(x, Var::Input(_) | Var::Temporary(_));
                if level.value.variables().any(varies) {
                    loops.push(axis);
                    distinct = false;
                    break;
                }
                distinct |= *first.get_or_insert(level) != level;
            }
            if distinct {
                phases.push(axis);
            }
        }
        Ok((loops, phases))
    }

    /// Apply `change` to the levels of [`Self::serial`] and check the result. A sequence runs
    /// the statements of `first` before all others.
    pub(in crate::schedule) fn changed(
        &self,
        change: &Transformation,
        first: &BTreeSet<Name>,
    ) -> Result<Self> {
        let Self { problem, mut times, notes, .. } = self.serial();
        Traversal::default().add(times.entries().map(|entry| entry.levels.len()).sum())?;
        if matches!(change, Transformation::Sequence { .. })
            && first.len() == times.groups().count()
        {
            return Ok(self.clone());
        }
        for entry in &mut times.entries {
            let levels = &mut entry.levels;
            match *change {
                Transformation::Fuse { phase, axis } => levels[phase..=axis].rotate_right(1),
                Transformation::Distribute { phase, axis } => levels[axis..=phase].rotate_right(1),
                Transformation::Sequence { .. } => {
                    let phase = usize::from(!first.contains(&entry.space.name()));
                    levels.insert(0, Level::constant(phase));
                }
                Transformation::Shift { statement, axis, by } => {
                    let original = levels[axis].clone();
                    if entry.space.name() == statement {
                        let distance = Affine::constant(&original.divisor * by);
                        levels[axis].value = original.value.clone() + distance;
                    }
                    levels.push(original);
                }
                Transformation::Interchange { a, b } => {
                    if a.max(b) >= levels.len() {
                        return Err(invalid("missing loop level"));
                    }
                    levels.swap(a, b);
                }
                Transformation::Tile { axis, size, width } => {
                    if size == 0 || width > levels.len().saturating_sub(axis) {
                        return Err(invalid("invalid tile sizes"));
                    }
                    let tiled = levels[axis..axis + width].iter().map(|level| tile(level, size));
                    let outer: Vec<_> = tiled.collect();
                    levels.splice(axis..axis, outer);
                }
            }
            entry.tail = entry.levels.len();
        }
        let bands = vec![Band::new(Vec::new(), 0..times.width())];
        let notes = Notes { bands, marks: Vec::new(), ..notes };
        let mut result = Self::checked(problem, times, notes, true)?;
        result.effects.clone_from(&self.effects);
        Ok(result)
    }
}
