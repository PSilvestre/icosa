//! Atomic tree rewrites. Domain changes check their own occurrence problem.
use super::{Band, Draft, Edit, Entry, Level, Schedule, group, tile};
use crate::schedule::Dependences;
use crate::{Error, Relation, Result, Set, invalid, runtime};

use std::collections::{BTreeMap, BTreeSet};

/// One change in a batch. Paths and zero-based band ordinals refer to the current draft.
#[derive(Clone, Debug)]
#[non_exhaustive]
pub enum Rewrite {
    /// Existing whole-group edits, including refinement by a partition of filters.
    Legacy(Edit),
    /// Divide a band after the first `at` members.
    SplitBand { path: Vec<usize>, band: usize, at: usize },
    /// Join this band with its immediate successor.
    MergeBands { path: Vec<usize>, band: usize },
    /// Insert outer tile levels in this band alone.
    TileBand { path: Vec<usize>, band: usize, sizes: Vec<u32> },
    /// Make the fork a set or a sequence.
    Branch { path: Vec<usize>, unordered: bool },
    /// Give each old child index once, in its new position.
    Reorder { path: Vec<usize>, children: Vec<usize> },
    /// Cut the source child and insert it before or after a child at a compatible prefix.
    Graft { source: Vec<usize>, target: Vec<usize>, after: bool },
    /// Remove the fork below a group, fusing its children at the shared prefix.
    Splice { path: Vec<usize> },
    /// Replace the levels below a prefix with a schedule on exactly its instances.
    Replace { path: Vec<usize>, subtree: Box<Schedule> },
    /// Prove a condition over the anonymous prefix tuple at the start of a group.
    Guard { path: Vec<usize>, condition: Set },
    /// Prove a parameter condition for the whole domain.
    Context { condition: Set },
    /// Use a finite contraction onto the current domain. Only pure reads may repeat.
    Expand { candidate: Box<Schedule>, contraction: Relation, effects: Box<Dependences> },
    /// Insert occurrences at the indicated prefix, with their own checked effects.
    Extend {
        candidate: Box<Schedule>,
        placement: Relation,
        depth: usize,
        effects: Box<Dependences>,
    },
}

fn active<'a>(entries: impl IntoIterator<Item = &'a Entry>, path: &[usize]) -> Result<Set> {
    let mut members = entries.into_iter().filter(|entry| entry.path().starts_with(path)).peekable();
    if !path.is_empty() && members.peek().is_none() {
        return Err(invalid("unknown schedule path"));
    }
    Ok(members.map(Entry::active).collect())
}

impl Schedule {
    /// Every group in pre-order. The empty path is the root.
    pub fn paths(&self) -> Vec<Vec<usize>> {
        let mut paths = BTreeSet::from([vec![]]);
        for entry in self.times.entries() {
            let path = entry.path();
            paths.extend((1..=path.len()).map(|n| path[..n].to_vec()));
        }
        paths.into_iter().collect()
    }

    /// Instances that reach this group.
    pub fn filter(&self, path: &[usize]) -> Result<Set> {
        let names =
            crate::algebra::aligned(self.times.parameters(), self.problem.domain().parameters());
        active(self.times.entries(), path)?.align_params(&names)
    }

    pub(in crate::schedule) fn rewrite_group(&self, edits: &[Rewrite]) -> Result<Self> {
        let mut draft = Draft::start(self);
        for edit in edits {
            runtime::check()?;
            draft.rewrite(edit)?;
        }
        draft.commit(self)
    }
}

impl Draft {
    fn rewrite(&mut self, edit: &Rewrite) -> Result<()> {
        match edit {
            Rewrite::Legacy(edit) => self.apply(edit),
            Rewrite::SplitBand { path, band, at } => {
                let i = self.band_index(path, *band)?;
                let levels = &mut self.notes.bands[i].levels;
                if *at == 0 || *at >= levels.len() {
                    return Err(invalid("split needs two nonempty bands"));
                }
                let right = levels.start + at..levels.end;
                levels.end = right.start;
                self.notes.bands.insert(i + 1, Band::new(path.clone(), right));
                Ok(())
            }
            Rewrite::MergeBands { path, band } => {
                let i = self.band_index(path, *band)?;
                let j = self.band_index(path, *band + 1)?;
                if self.notes.bands[i].levels.end != self.notes.bands[j].levels.start {
                    return Err(invalid("only adjacent bands can be merged"));
                }
                self.notes.bands[i].levels.end = self.notes.bands[j].levels.end;
                self.notes.bands.remove(j);
                Ok(())
            }
            Rewrite::TileBand { path, band, sizes } => self.tile_band(path, *band, sizes),
            Rewrite::Branch { path, unordered } => {
                let (at, _) = self.fork(path)?;
                for entry in self.members(path) {
                    entry.levels[at].unordered = *unordered;
                }
                Ok(())
            }
            Rewrite::Reorder { path, children } => self.reorder(path, children),
            Rewrite::Graft { source, target, after } => self.graft(source, target, *after),
            Rewrite::Splice { path } => self.splice(path),
            Rewrite::Replace { path, subtree } => self.replace(path, subtree),
            Rewrite::Context { condition } => {
                let domain = active(&self.entries, &[])?;
                if !domain.is_subset(&domain.assuming(condition)?)? {
                    return Err(invalid("context excludes parameter values of the domain"));
                }
                Ok(())
            }
            Rewrite::Guard { path, condition } => {
                let depth = group(&self.entries, path)?.start;
                let prefix: Relation =
                    self.members(path).map(|e| e.prefix(depth)).collect::<Result<_>>()?;
                if !prefix.range()?.is_subset(condition)? {
                    return Err(invalid("guard excludes a reachable prefix"));
                }
                self.notes.anchors.push(super::Anchor {
                    path: path.clone(),
                    depth,
                    options: vec![],
                    prefix,
                });
                Ok(())
            }
            Rewrite::Expand { .. } | Rewrite::Extend { .. } => unreachable!(),
        }
    }

    fn band_index(&self, path: &[usize], ordinal: usize) -> Result<usize> {
        let group = self.movable(path)?;
        let mut bands = self
            .notes
            .bands
            .iter()
            .enumerate()
            .filter(|(_, band)| band.path == path)
            .map(|(i, band)| (band.levels.clone(), i))
            .collect::<Vec<_>>();
        bands.sort_by_key(|(levels, _)| levels.start);
        if bands.windows(2).any(|pair| pair[0].0.end > pair[1].0.start) {
            return Err(invalid("overlapping bands are ambiguous"));
        }
        let (levels, i) = bands.get(ordinal).ok_or_else(|| invalid("missing schedule band"))?;
        if levels.is_empty() || levels.start < group.start || levels.end > group.end {
            return Err(invalid("band does not fit every member of the group"));
        }
        Ok(*i)
    }

    fn tile_band(&mut self, path: &[usize], ordinal: usize, sizes: &[u32]) -> Result<()> {
        let i = self.band_index(path, ordinal)?;
        let levels = self.notes.bands[i].levels.clone();
        let n = sizes.len();
        if n == 0 || n > levels.len() || sizes.contains(&0) {
            return Err(invalid("invalid tile sizes"));
        }
        for entry in self.members(path) {
            let outer: Vec<_> = entry.levels[levels.clone()]
                .iter()
                .zip(sizes)
                .map(|(level, &size)| tile(level, size))
                .collect();
            entry.insert(levels.start, outer);
        }
        self.shift(path, levels.start, n);
        for band in &mut self.notes.bands {
            if band.path == path && band.levels.start >= levels.end {
                band.levels = band.levels.start + n..band.levels.end + n;
            }
        }
        self.notes.bands[i].levels.end += n;
        Ok(())
    }

    fn fork(&self, path: &[usize]) -> Result<(usize, Vec<usize>)> {
        let at = self.movable(path)?.end;
        let mut children = BTreeSet::new();
        for entry in &self.entries {
            let place = entry.path();
            if place.starts_with(path) {
                if entry.branches.get(path.len()) != Some(&at) {
                    return Err(invalid("expected a common fork"));
                }
                children.insert(place[path.len()]);
            }
        }
        Ok((at, children.into_iter().collect()))
    }

    fn remap(&mut self, depth: usize, moves: &BTreeMap<Vec<usize>, Vec<usize>>) {
        let update_path = |path: &mut [usize]| {
            if let Some(prefix) = path.get(..depth).and_then(|p| moves.get(p)) {
                path[..depth].copy_from_slice(prefix);
            }
        };
        for entry in &mut self.entries {
            if let Some(prefix) = entry.path().get(..depth).and_then(|p| moves.get(p)) {
                for (&at, &child) in entry.branches.iter().zip(prefix) {
                    entry.levels[at].value = Level::constant(child).value;
                }
            }
        }
        for band in &mut self.notes.bands {
            update_path(&mut band.path);
        }
        for mark in &mut self.notes.marks {
            update_path(&mut mark.path);
        }
        for anchor in &mut self.notes.anchors {
            update_path(&mut anchor.path);
        }
    }

    fn reorder(&mut self, path: &[usize], children: &[usize]) -> Result<()> {
        let (_, expected) = self.fork(path)?;
        let mut given = children.to_vec();
        given.sort_unstable();
        if given != expected {
            return Err(invalid("expected a permutation of the children"));
        }
        let child = |i| [path, &[i]].concat();
        let moves = children.iter().enumerate().map(|(i, &old)| (child(old), child(i))).collect();
        self.remap(path.len() + 1, &moves);
        Ok(())
    }

    fn graft(&mut self, source: &[usize], target: &[usize], after: bool) -> Result<()> {
        let Some((&cut, from)) = source.split_last() else {
            return Err(invalid("cannot cut the root"));
        };
        let Some((&beside, to)) = target.split_last() else {
            return Err(invalid("cannot graft beside the root"));
        };
        if source == target || from.len() != to.len() {
            return Err(invalid("graft needs two distinct nodes at compatible prefixes"));
        }
        let (left, mut old) = self.fork(from)?;
        let (right, new) = self.fork(to)?;
        if left != right || !old.contains(&cut) || !new.contains(&beside) {
            return Err(invalid("incompatible source and target"));
        }
        old.retain(|&child| child != cut);
        if from == to {
            let at = old.iter().position(|&i| i == beside).unwrap();
            old.insert(at + usize::from(after), cut);
            return self.reorder(from, &old);
        }
        if self.notes.marks.iter().any(|m| m.path == from || m.path == to) {
            return Err(Error::Unsupported("cannot change the scope of a parent mark"));
        }
        let prefix = |path: &[usize]| -> Result<_> {
            let mut members = self.entries.iter().filter(|entry| entry.path().starts_with(path));
            let sample = members.next().ok_or_else(|| invalid("missing child"))?;
            let shape = |entry: &Entry| {
                entry
                    .branches
                    .iter()
                    .take(source.len())
                    .map(|&at| (at, entry.levels[at].unordered))
                    .collect::<Vec<_>>()
            };
            let signature = shape(sample);
            if members.any(|entry| shape(entry) != signature) {
                return Err(invalid("inconsistent branch positions"));
            }
            Ok(signature)
        };
        if old.len() < 2 || prefix(source)? != prefix(target)? {
            return Err(invalid("graft would leave a unary fork or change the prefix shape"));
        }
        let mut moves = BTreeMap::new();
        for (i, child) in old.into_iter().enumerate() {
            moves.insert([from, &[child]].concat(), [from, &[i]].concat());
        }
        let at = new.iter().position(|&i| i == beside).unwrap() + usize::from(after);
        for (i, child) in new.into_iter().enumerate() {
            let next = i + usize::from(i >= at);
            moves.insert([to, &[child]].concat(), [to, &[next]].concat());
        }
        moves.insert(source.to_vec(), [to, &[at]].concat());
        self.remap(source.len(), &moves);
        Ok(())
    }

    fn splice(&mut self, path: &[usize]) -> Result<()> {
        let (at, _) = self.fork(path)?;
        let child = |p: &[usize]| p.len() > path.len() && p.starts_with(path);
        if self.notes.marks.iter().any(|m| child(&m.path))
            || self.notes.anchors.iter().any(|a| child(&a.path))
        {
            return Err(Error::Unsupported("splicing would change the scope of a mark or anchor"));
        }
        for entry in self.members(path) {
            entry.levels.remove(at);
            entry.branches.remove(path.len());
            for branch in &mut entry.branches[path.len()..] {
                *branch -= 1;
            }
            entry.tail -= 1;
        }
        for band in &mut self.notes.bands {
            if child(&band.path) {
                band.path.remove(path.len());
                band.levels = band.levels.start - 1..band.levels.end - 1;
            }
        }
        self.notes.bands.sort_by(|a, b| (&a.path, a.levels.start).cmp(&(&b.path, b.levels.start)));
        self.notes.bands.dedup();
        if self
            .notes
            .bands
            .windows(2)
            .any(|pair| pair[0].path == pair[1].path && pair[0].levels.end > pair[1].levels.start)
        {
            return Err(invalid("splicing would overlap distinct bands"));
        }
        Ok(())
    }

    fn replace(&mut self, path: &[usize], subtree: &Schedule) -> Result<()> {
        let depth = self.movable(path)?.start;
        if !active(&self.entries, path)?.is_equal(subtree.problem.domain())? {
            return Err(invalid("subtree must cover exactly the replaced instances"));
        }
        if subtree.has_effects()
            || !subtree.notes.anchors.is_empty()
            || self.notes.marks.iter().any(|m| m.path.starts_with(path))
            || self.notes.anchors.iter().any(|a| a.path.starts_with(path))
        {
            return Err(Error::Unsupported("cannot discard subtree metadata or effects"));
        }
        let old = std::mem::take(&mut self.entries);
        for entry in old {
            if !entry.path().starts_with(path) {
                self.entries.push(entry);
                continue;
            }
            if entry.covered.is_some() {
                return Err(Error::Unsupported("a replacement prefix must use explicit levels"));
            }
            for part in subtree.times.of(&entry.space) {
                runtime::check()?;
                let mut replacement = part.clone().restrict(entry.domain())?;
                if !replacement.domain().feasible()? {
                    continue;
                }
                replacement.insert(0, entry.levels[..depth].iter().cloned());
                replacement.branches.splice(..0, entry.branches[..path.len()].iter().copied());
                self.entries.push(replacement);
            }
        }
        self.notes.bands.retain(|band| !band.path.starts_with(path));
        for mut band in subtree.notes.bands.clone() {
            band.path.splice(..0, path.iter().copied());
            band.levels = band.levels.start + depth..band.levels.end + depth;
            self.notes.bands.push(band);
        }
        for mut mark in subtree.notes.marks.clone() {
            mark.path.splice(..0, path.iter().copied());
            mark.depth += depth;
            self.notes.marks.push(mark);
        }
        Ok(())
    }
}
