//! Edits of the groups of a schedule. One check at the end covers a whole batch.
mod rewrite;
pub use rewrite::Rewrite;

use super::{Anchor, Band, Entry, Level, Mark, Notes, Schedule, Times, group};
use crate::{Error, Name, Result, Set, invalid, runtime};
use std::collections::BTreeSet;
use std::ops::Range;

/// One change of a schedule. A path lists the child numbers from the root to a group.
///
/// An edited group becomes one band.
#[derive(Clone, Debug, PartialEq)]
pub enum Edit {
    /// Give the instances of filter `c` to child `c`, after the first `depth` levels of the
    /// whole path. Branches do not count. The group has no children yet, and at least two
    /// filters partition its instances. A child without instances gets no band.
    Split { path: Vec<usize>, depth: usize, filters: Vec<Set>, unordered: bool },
    /// Insert `floor(level / size)` for each of the first levels of the group before them.
    Tile { path: Vec<usize>, sizes: Vec<u32> },
    /// Swap two levels, counted from the start of the group.
    Interchange { path: Vec<usize>, a: usize, b: usize },
    /// Insert `floor(level / size)` before level `level` of the listed statements, in a
    /// schedule without branches. The other statements get a zero before their tail.
    Strip { statements: Vec<Name>, level: usize, size: u32 },
    /// Name the group, or its levels from `level` on, counted from the start of the group. Without
    /// a level the mark stays in front of the group. Otherwise it moves with the level.
    Mark { path: Vec<usize>, level: Option<usize>, name: String },
}

/// `floor(level / size)`.
fn tile(level: &Level, size: u32) -> Level {
    Level { divisor: level.divisor.clone() * size, ..level.clone() }
}

/// An unchecked copy of the times and notes.
struct Draft {
    entries: Vec<Entry>,
    notes: Notes,
}

impl Draft {
    fn start(schedule: &Schedule) -> Self {
        Self { entries: schedule.times.entries().cloned().collect(), notes: schedule.notes.clone() }
    }

    fn commit(self, parent: &Schedule) -> Result<Schedule> {
        let times = Times::new(self.entries)?.declare(parent.times.parameters());
        Schedule::new(parent.problem.clone(), times, self.notes)
    }

    /// The group at `path`, for an edit that moves its levels.
    fn movable(&self, path: &[usize]) -> Result<Range<usize>> {
        let fixed = |anchor: &Anchor| !anchor.options.is_empty() && anchor.path.starts_with(path);
        if self.notes.anchors.iter().any(fixed) {
            return Err(Error::Unsupported("a code generation anchor fixes these levels"));
        }
        group(&self.entries, path)
    }

    fn members(&mut self, path: &[usize]) -> impl Iterator<Item = &mut Entry> {
        self.entries.iter_mut().filter(move |entry| entry.path().starts_with(path))
    }

    /// Replace the bands of the group at `path` by one band.
    fn band(&mut self, path: &[usize], levels: Range<usize>) {
        self.notes.bands.retain(|band| band.path != path);
        if !levels.is_empty() {
            self.notes.bands.push(Band::new(path.to_vec(), levels));
        }
        self.notes
            .bands
            .sort_by(|a, b| a.path.cmp(&b.path).then(a.levels.start.cmp(&b.levels.start)));
    }

    /// Move the notes of the groups below `path`, and of the later levels of its group.
    fn shift(&mut self, path: &[usize], start: usize, by: usize) {
        for band in &mut self.notes.bands {
            if band.path.len() > path.len() && band.path.starts_with(path) {
                band.levels = band.levels.start + by..band.levels.end + by;
            }
        }
        for mark in &mut self.notes.marks {
            if mark.path.starts_with(path)
                && (mark.depth > start || mark.moves && mark.depth == start)
            {
                mark.depth += by;
            }
        }
    }

    fn apply(&mut self, edit: &Edit) -> Result<()> {
        match edit {
            Edit::Split { path, depth, filters, unordered } => {
                self.split(path, *depth, filters, *unordered)
            }
            Edit::Tile { path, sizes } => self.tile(path, sizes),
            Edit::Interchange { path, a, b } => self.interchange(path, *a, *b),
            Edit::Strip { statements, level, size } => self.strip(statements, *level, *size),
            Edit::Mark { path, level, name } => {
                let group = group(&self.entries, path)?;
                if level.is_some_and(|level| level >= group.len()) {
                    return Err(invalid("missing loop level"));
                }
                let depth = group.start + level.unwrap_or_default();
                let (path, name, moves) = (path.clone(), name.clone(), level.is_some());
                self.notes.marks.push(Mark { path, depth, name, moves });
                Ok(())
            }
        }
    }

    fn tile(&mut self, path: &[usize], sizes: &[u32]) -> Result<()> {
        let Range { start, end } = self.movable(path)?;
        if sizes.len() > end - start || sizes.contains(&0) {
            return Err(invalid("invalid tile sizes"));
        }
        for entry in self.members(path) {
            let levels = entry.levels[start..].iter().zip(sizes);
            let outer: Vec<_> = levels.map(|(level, &size)| tile(level, size)).collect();
            entry.insert(start, outer);
        }
        self.shift(path, start, sizes.len());
        self.band(path, start..end + sizes.len());
        Ok(())
    }

    fn interchange(&mut self, path: &[usize], a: usize, b: usize) -> Result<()> {
        let group = self.movable(path)?;
        if a.max(b) >= group.len() {
            return Err(invalid("missing loop level"));
        }
        for entry in self.members(path) {
            entry.levels.swap(group.start + a, group.start + b);
        }
        let (a, b) = (group.start + a, group.start + b);
        for mark in self.notes.marks.iter_mut().filter(|mark| mark.moves && mark.path == path) {
            mark.depth = match mark.depth {
                depth if depth == a => b,
                depth if depth == b => a,
                depth => depth,
            };
        }
        self.band(path, group);
        Ok(())
    }

    fn strip(&mut self, statements: &[Name], level: usize, size: u32) -> Result<()> {
        self.movable(&[])?;
        let chosen: BTreeSet<_> = statements.iter().copied().collect();
        if chosen.len() != statements.len() {
            return Err(invalid("strip needs distinct statements"));
        }
        let known: BTreeSet<_> = self.entries.iter().map(|entry| entry.space.name()).collect();
        if let Some(name) = chosen.difference(&known).next() {
            return Err(invalid(format!("unknown statement {name}")));
        }
        let end = self.entries.first().map_or(0, |entry| entry.tail);
        if self.entries.iter().any(|entry| !entry.branches.is_empty() || entry.tail != end) {
            return Err(invalid("strip needs one tail position and no branches"));
        }
        if level >= end || size == 0 {
            return Err(invalid("invalid tile sizes"));
        }
        for entry in &mut self.entries {
            if chosen.contains(&entry.space.name()) {
                let outer = tile(&entry.levels[level], size);
                entry.insert(level, [outer]);
            } else {
                entry.insert(end, [Level::constant(0)]);
            }
        }
        self.shift(&[], level, 1);
        self.band(&[], 0..end + 1);
        Ok(())
    }

    fn split(
        &mut self,
        path: &[usize],
        depth: usize,
        filters: &[Set],
        unordered: bool,
    ) -> Result<()> {
        let Range { start, end } = self.movable(path)?;
        let entries = std::mem::take(&mut self.entries).into_iter();
        let (members, rest): (Vec<_>, _) =
            entries.partition(|entry| entry.path().starts_with(path));
        self.entries = rest;
        if members.iter().any(|entry| entry.branches.len() > path.len()) {
            return Err(invalid("split needs a terminal group"));
        }
        let at = depth.saturating_add(path.len());
        if at < start || at > end {
            return Err(invalid("missing child prefix"));
        }
        if filters.len() < 2 || filters.iter().any(|filter| filter.spaces().next().is_none()) {
            return Err(invalid("a split needs at least two nonempty children"));
        }
        // The final check of the times finds overlaps and missing instances.
        let instances: Set = members.iter().map(Entry::active).collect();
        if !filters.iter().cloned().collect::<Set>().is_subset(&instances)? {
            return Err(invalid("a split filter leaves its group"));
        }
        self.band(path, start..at);
        for (child, filter) in filters.iter().enumerate() {
            let others = self.entries.len();
            for entry in &members {
                let Some(share) = filter.points_in(&entry.space) else { continue };
                let mut part = entry.clone().restrict(share)?;
                if entry.is_vacant() || part.domain().feasible()? {
                    part.branch(depth, child, unordered)?;
                    self.entries.push(part);
                }
            }
            if self.entries.len() > others {
                let path: Vec<_> = path.iter().copied().chain([child]).collect();
                self.band(&path, at + 1..end + 1);
            }
        }
        Ok(())
    }
}

impl Schedule {
    /// Apply all edits, then check the result once against the rules. A failure leaves this
    /// schedule as it is.
    pub fn edit(&self, edits: &[Edit]) -> Result<Self> {
        if edits.is_empty() {
            return Ok(self.clone());
        }
        let mut draft = Draft::start(self);
        for edit in edits {
            runtime::check()?;
            draft.apply(edit)?;
        }
        draft.commit(self)
    }

    /// The edit that gives each list of statements its own child after the first `depth`
    /// levels. The lists partition the statements of one group.
    pub fn split(&self, depth: usize, children: &[&[Name]], unordered: bool) -> Result<Edit> {
        let Some(&first) = children.first().and_then(|child| child.first()) else {
            return Err(invalid("expected nonempty children at a schedule prefix"));
        };
        let path = self.path(first)?;
        let mut listed = BTreeSet::new();
        let mut filters = Vec::new();
        for child in children {
            for &name in *child {
                if !listed.insert(name) || self.path(name)? != path {
                    return Err(invalid("children must partition a single parent"));
                }
            }
            let entries = self.times.entries();
            let chosen = entries.filter(|entry| child.contains(&entry.space.name()));
            filters.push(chosen.map(Entry::active).collect());
        }
        Ok(Edit::Split { path, depth, filters, unordered })
    }

    /// The path of the group that contains the only occurrence of a statement.
    pub fn path(&self, statement: Name) -> Result<Vec<usize>> {
        let entries = self.times.entries().filter(|entry| entry.space.name() == statement);
        let mut paths = entries.map(Entry::path);
        let first = paths.next().ok_or_else(|| invalid("unknown statement"))?;
        if paths.any(|path| path != first) {
            return Err(invalid("statement has multiple occurrences, specify a child path"));
        }
        Ok(first)
    }
}
