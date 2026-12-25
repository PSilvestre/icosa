//! Groups of statements and the links between them.
use super::{Hyperplane, Kind, Row, Solved, links::Link, width};
use crate::schedule::search::Graph;
use crate::{Int, Result, Values};
use std::collections::BTreeMap;

/// The number of groups behind consecutive group numbers.
pub(super) fn count(ids: &[usize]) -> usize {
    ids.iter().max().map_or(0, |id| id + 1)
}

pub(super) fn components(n: usize, links: &[Link], align: bool) -> Vec<usize> {
    let edges = links.iter().flat_map(|e| {
        let pair = (e.a, e.b);
        match e.kind {
            Kind::Before => [Some(pair), None],
            Kind::Align if align => [Some((e.b, e.a)), Some(pair)],
            _ => [None, None],
        }
    });
    crate::solver::components(n, edges.flatten())
}

// Keep link order when following ties or extracting a candidate group.
pub(super) struct Incidence<'a> {
    links: &'a [Link],
    edges: Vec<smallvec::SmallVec<[usize; 4]>>,
}

impl<'a> Incidence<'a> {
    pub(super) fn new(n: usize, links: &'a [Link]) -> Self {
        let mut edges = vec![smallvec::SmallVec::new(); n];
        for (i, e) in links.iter().enumerate() {
            edges[e.a].push(i);
            if e.a != e.b {
                edges[e.b].push(i);
            }
        }
        Self { links, edges }
    }

    pub(super) fn incident(&self, s: usize) -> impl Iterator<Item = &Link> {
        self.edges[s].iter().map(|&i| &self.links[i])
    }

    pub(super) fn internal(&self, members: &[usize]) -> Vec<Link> {
        let mut selected = Vec::new();
        for (a, &s) in members.iter().enumerate() {
            for &index in &self.edges[s] {
                let edge = &self.links[index];
                if edge.a == s
                    && let Ok(b) = members.binary_search(&edge.b)
                {
                    selected.push((index, a, b));
                }
            }
        }
        selected.sort_unstable();
        selected.into_iter().map(|(i, a, b)| Link { a, b, ..self.links[i].clone() }).collect()
    }
}

/// A plane that moves with one iterator, or a constant when `axis` is not an iterator.
pub(super) fn plane(n: usize, axis: usize, rate: i64) -> Hyperplane {
    let mut coefficients = vec![0; n];
    if let Some(coefficient) = coefficients.get_mut(axis) {
        *coefficient = rate;
    }
    Hyperplane { coefficients, offset: 0, parameters: Values::new() }
}

// Start at the earliest feasible times. Delaying one group can only
// violate outgoing lower bounds. Preserve each rule's own worst gap,
// then minimize incident absolute distances by clipping the median.
pub(super) fn tighten(ids: &[usize], links: &[Link], times: &mut [i64]) {
    let mut edges = vec![vec![]; times.len()];
    for rule in links.chunk_by(|a, b| a.rule == b.rule) {
        let slack = if rule[0].kind == Kind::Before {
            -1
        } else {
            rule.iter().map(|e| (times[ids[e.a]] - times[ids[e.b]]).abs()).max().unwrap()
        };
        for e in rule {
            let (a, b) = (ids[e.a], ids[e.b]);
            if a == b {
                continue;
            }
            edges[a].push((b, slack));
            if slack >= 0 {
                edges[b].push((a, slack));
            }
        }
    }
    let end = *times.iter().max().unwrap();
    let mut neighbors = Vec::new();
    for (i, outgoing) in edges.iter().enumerate().rev() {
        neighbors.clear();
        let mut hi = end;
        for &(j, d) in outgoing {
            hi = hi.min(times[j] + d);
            if d >= 0 {
                neighbors.push(times[j]);
            }
        }
        if !neighbors.is_empty() {
            let mid = (neighbors.len() - 1) / 2;
            times[i] = (*neighbors.select_nth_unstable(mid).1).clamp(times[i], hi);
        }
    }
}

// Cross-group validity requires a strictly positive distance. The ordered
// component numbers give a feasible upper bound for the common proximity
// radius. Minimize it without serializing unrelated components.
pub(super) fn spacing(ids: &[usize], links: &[Link]) -> Result<Vec<i64>> {
    let count = count(ids);
    let limit = u32::try_from(count - 1).unwrap();
    let fit = |radius: u32| {
        let mut graph = Graph::new(count, limit);
        let near = -Int::from(radius);
        for e in links {
            let (a, b) = (ids[e.a], ids[e.b]);
            if a == b {
                continue;
            }
            if e.kind == Kind::Before {
                graph.add(a, b, &1.into());
            } else {
                graph.add(a, b, &near);
                graph.add(b, a, &near);
            }
        }
        graph.solve()
    };
    let (mut lo, mut hi) = (0, limit);
    let mut times = fit(hi)?.unwrap();
    if links.iter().any(|e| e.kind != Kind::Before && ids[e.a] != ids[e.b]) {
        while lo < hi {
            let mid = u32::midpoint(lo, hi);
            if let Some(solution) = fit(mid)? {
                times = solution;
                hi = mid;
            } else {
                lo = mid + 1;
            }
        }
    }
    if lo > 0 {
        tighten(ids, links, &mut times);
    }
    Ok(ids.iter().map(|&i| times[i]).collect())
}

/// Move every statement along one axis at `rate`. Zero keeps every statement at one time.
/// Past the last axis, count from the innermost one.
pub(super) fn direction(dims: &[usize], axis: usize, rate: i64) -> Row {
    let dim = width(dims);
    let along = |&d: &usize| {
        let index = if axis >= dim { d.checked_sub(axis - dim + 1).unwrap_or(d) } else { axis };
        plane(d, index, rate)
    };
    dims.iter().map(along).collect()
}

/// Group statements joined by any links. Groups are numbered by their first statement.
pub(super) fn connected(n: usize, links: &[Link]) -> Vec<usize> {
    let edges = links.chunk_by(|a, b| a.rule == b.rule).flat_map(|rule| {
        rule.iter().flat_map(move |e| {
            // A named maximum over disjoint pairs still couples those pairs.
            let a = if e.goal().is_some() { rule[0].a } else { e.a };
            [(a, e.a), (e.a, a), (a, e.b), (e.b, a)]
        })
    });
    let mut ids = crate::solver::components(n, edges);
    let mut numbers = BTreeMap::new();
    for id in &mut ids {
        let next = numbers.len();
        *id = *numbers.entry(*id).or_insert(next);
    }
    ids
}

/// One group of a partition.
#[derive(Default)]
pub(super) struct Group {
    /// The statements of the group, by position.
    pub(super) members: Vec<usize>,
    pub(super) dims: Vec<usize>,
    /// The links inside the group, by position in the group.
    pub(super) links: Vec<Link>,
}

pub(super) fn partition(dims: &[usize], links: Vec<Link>, ids: &[usize]) -> Vec<Group> {
    let mut groups = Vec::new();
    groups.resize_with(count(ids), Group::default);
    let mut positions = Vec::with_capacity(ids.len());
    for (s, &id) in ids.iter().enumerate() {
        positions.push(groups[id].members.len());
        groups[id].members.push(s);
        groups[id].dims.push(dims[s]);
    }
    for mut e in links {
        let id = ids[e.a];
        if ids[e.b] == id {
            (e.a, e.b) = (positions[e.a], positions[e.b]);
            groups[id].links.push(e);
        }
    }
    groups
}

/// Combine the solves of the groups of a partition. Each part lists its statements by position.
pub(super) fn join(dims: &[usize], parts: Vec<(Vec<usize>, Solved)>) -> Solved {
    let mut out = Solved { ranks: vec![0; dims.len()], ..Solved::default() };
    let height = parts.iter().map(|(_, b)| b.rows.len()).max().unwrap_or(0);
    out.rows.resize(height, direction(dims, 0, 0));
    let mut base = 0;
    for (members, part) in parts {
        for (&s, rank) in members.iter().zip(part.ranks) {
            out.ranks[s] = rank + base;
        }
        base += members.len();
        out.starts.extend(part.starts);
        for (row, local) in out.rows.iter_mut().zip(part.rows) {
            for (&s, plane) in members.iter().zip(local) {
                row[s] = plane;
            }
        }
    }
    out.starts.sort_unstable();
    out.starts.dedup();
    out
}
