//! Discover directions across statements and check their offsets against the scoped links.
use super::groups::{Incidence, components, direction, plane};
use super::links::{Link, distances, required, restrict};
use super::route::Solver;
use super::{Candidate, Hyperplane, Kind, Row, offset_graph, offsets, place, width};
use crate::{Int, Result, algebra::Side};
use std::collections::BTreeSet;

type Axis = (usize, i64);

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Scope {
    /// A fusion proposal needs a loop common to every statement.
    All,
    /// Within an alignment group, other statements can stay at fixed times.
    Aligned,
}

pub(super) enum Cut {
    Project(Candidate),
    Prefix(Row),
}

/// A row and the links that it leaves tied.
type Step = (Row, Vec<Link>);

impl Solver<'_> {
    /// The first axis from `start` whose loop the statements can share, with its row.
    pub(super) fn shared_loop(
        &mut self,
        dims: &[usize],
        links: &[Link],
        start: usize,
        scope: Scope,
    ) -> Result<Option<(usize, Row)>> {
        if self.opts.scalar_only() || (scope == Scope::All && dims.contains(&0)) {
            return Ok(None);
        }
        let max = self.opts.max_offset;
        let dim = width(dims);
        // A fixed endpoint can have as many coordinates as a producer.
        // Look for a moving pair before giving up on an alignment group.
        let attempts = if scope == Scope::Aligned { dims.len() } else { 1 };
        let mut index = None;
        for axis in start..dim {
            let mut axes = Vec::new();
            let mut moving = 0;
            let seeds = (0..dims.len()).rev().filter(|&s| dims[s] == dim);
            for s in seeds.take(attempts) {
                self.trial()?;
                let graph = index.get_or_insert_with(|| Incidence::new(dims.len(), links));
                axes = followed(dims, graph, [(s, axis)], |_| true)?;
                moving = axes.iter().filter(|(_, rate)| *rate != 0).count();
                if moving >= 2 {
                    break;
                }
            }
            let partial = moving < dims.len();
            if partial && (scope == Scope::All || moving < 2) {
                continue;
            }
            let planes = signed(dims, &axes, 1);
            if !self.opts.accepts(&planes) {
                continue;
            }
            let ids = components(dims.len(), links, false);
            let joint = links.iter().filter(|e| e.kind != Kind::Near || ids[e.a] != ids[e.b]);
            let mut row = offsets(joint, &planes, max)?;
            if row.is_none() && links.iter().any(|e| e.kind == Kind::Align) {
                row = offsets(links.iter().filter(|e| e.kind != Kind::Near), &planes, max)?;
            }
            if row.is_none() && partial {
                row = offsets(required(links), &planes, max)?;
            }
            if let Some(row) = row {
                return Ok(Some((axis, row)));
            }
        }
        Ok(None)
    }

    // Try the common leading coordinate first. If alignment spans different
    // axes, a legal shared prefix can keep the local schedules intact.
    pub(super) fn across_cut(
        &mut self,
        dims: &[usize],
        links: &[Link],
        times: &[i64],
    ) -> Result<Option<Cut>> {
        let crossing = |e: &&Link| e.kind == Kind::Near && times[e.a] != times[e.b];
        let distance = |e: &Link| Int::from(times[e.a].abs_diff(times[e.b]));
        let gap: Int = links.iter().filter(crossing).map(distance).sum();
        if gap == Int::ZERO || width(dims) == 0 || self.opts.scalar_only() {
            return Ok(None);
        }
        let max = self.opts.max_offset;
        self.trial()?;
        if let Some(candidate) = improve(links, &direction(dims, 0, 1), max, gap.clone())? {
            return Ok(Some(Cut::Project(candidate)));
        }
        if !links.iter().any(|e| e.kind == Kind::Align) {
            return Ok(None);
        }
        let endpoints = links.iter().filter(crossing).filter(|e| dims[e.a] > 0 && dims[e.b] > 0);
        let Some(seed) = endpoints.flat_map(|e| [e.a, e.b]).max_by_key(|&s| (dims[s], s)) else {
            return Ok(None);
        };
        self.trial()?;
        let graph = Incidence::new(dims.len(), links);
        let axes = followed(dims, &graph, [(seed, 0)], |_| true)?;
        if !links.iter().filter(crossing).any(|e| axes[e.a].1 != 0 && axes[e.b].1 != 0) {
            return Ok(None);
        }
        if axes.iter().zip(dims).all(|(&axis, &d)| axis == (0, i64::from(d > 0))) {
            return Ok(None);
        }
        let planes = signed(dims, &axes, 1);
        if !self.opts.accepts(&planes) {
            return Ok(None);
        }
        Ok(improve(links, &planes, max, gap)?.map(|c| Cut::Prefix(c.planes)))
    }

    /// Find a legal direction that removes a link and return the remaining ties.
    pub(super) fn carrying(&mut self, dims: &[usize], links: &[Link]) -> Result<Option<Step>> {
        let dim = width(dims);
        for axis in 0..dim * 2 {
            if let Some(found) = self.either_sign(links, |sign| direction(dims, axis, sign))? {
                return Ok(Some(found));
            }
        }
        // The followed loops cost a bound per link and axis: compute them when they are needed.
        let graph = Incidence::new(dims.len(), links);
        let widest = (0..dims.len()).rfind(|&s| dims[s] == dim);
        let mut loops = Vec::with_capacity(dim);
        for axis in 0..dim {
            let seed = widest.map(|s| (s, axis));
            let axes = followed(dims, &graph, seed, |kind| kind == Kind::Before)?;
            if let Some(found) = self.either_sign(links, |sign| signed(dims, &axes, sign))? {
                return Ok(Some(found));
            }
            loops.push(axes);
        }
        for (i, base) in loops.iter().enumerate() {
            for (_, other) in loops.iter().enumerate().filter(|(j, _)| *j != i) {
                if let Some(row) = self.skewed(dims, links, base, other)?
                    && let Some(found) = advance(links, row)?
                {
                    return Ok(Some(found));
                }
            }
        }
        shifted(dims, &graph, |axes| self.either_sign(links, |sign| signed(dims, axes, sign)))
    }

    /// Try a direction forward, then backward.
    fn either_sign(&mut self, links: &[Link], planes: impl Fn(i64) -> Row) -> Result<Option<Step>> {
        for sign in [1, -1] {
            self.trial()?;
            let planes = planes(sign);
            if self.opts.accepts(&planes)
                && let Some(row) = sparse_axis(links, planes, self.opts.max_offset)?
                && let Some(found) = advance(links, row)?
            {
                return Ok(Some(found));
            }
        }
        Ok(None)
    }

    // One loop plus the least multiple of another that keeps every required order. The distance
    // around a cycle is concave in the factor, so a violated cycle gives either a lower bound for
    // the factor or a proof that no larger factor helps.
    fn skewed(
        &mut self,
        dims: &[usize],
        links: &[Link],
        base: &[Axis],
        other: &[Axis],
    ) -> Result<Option<Row>> {
        let opts = self.opts;
        let limit = i64::from(opts.max_coefficient.unwrap_or(u32::MAX));
        let links: Vec<&Link> = required(links).collect();
        let planes = |factor: i64| -> Option<Row> {
            let mut planes = signed(dims, base, 1);
            for (h, &(axis, rate)) in planes.iter_mut().zip(other) {
                if let Some(coefficient) = h.coefficients.get_mut(axis) {
                    *coefficient = coefficient.checked_add(factor.checked_mul(rate)?)?;
                }
            }
            Some(planes)
        };
        let mut factor = 1;
        while factor <= limit {
            self.trial()?;
            let Some(now) = planes(factor) else { return Ok(None) };
            if !opts.accepts(&now) {
                return Ok(None);
            }
            let ranges = distances(&links, &now)?;
            let Some(graph) = offset_graph(&links, &ranges, dims.len(), opts.max_offset) else {
                return Ok(None);
            };
            if let Some(offsets) = graph.solve()? {
                return Ok(Some(place(now, offsets)));
            }
            let Some(cycle) = graph.cycle() else { return Ok(None) };
            let missing = -cycle_distance(&cycle, &links, &now)?;
            let Some(next) = planes(factor + 1) else { return Ok(None) };
            let gain = cycle_distance(&cycle, &links, &next)? + &missing;
            if missing <= Int::ZERO || gain <= Int::ZERO {
                return Ok(None);
            }
            let Ok(step) = i64::try_from(&((missing + &gain - Int::ONE) / gain)) else {
                return Ok(None);
            };
            factor = factor.saturating_add(step);
        }
        Ok(None)
    }
}

// Preserve alignment and require a smaller sum of worst proximity gaps.
fn improve(
    links: &[Link],
    planes: &[Hyperplane],
    max: u32,
    mut gain: Int,
) -> Result<Option<Candidate>> {
    let kept = links.iter().filter(|e| e.kind != Kind::Near);
    let Some(planes) = offsets(kept, planes, max)? else { return Ok(None) };
    let mut ranges = Vec::with_capacity(links.len());
    for e in links {
        let Some(range) = e.distance(&planes)? else { return Ok(None) };
        if e.kind == Kind::Near {
            let (Some(lo), Some(hi)) = (&range.min, &range.max) else { return Ok(None) };
            let shift = Int::from(planes[e.b].offset - planes[e.a].offset);
            gain -= (hi + &shift).max(-lo - shift);
            if gain <= Int::ZERO {
                return Ok(None);
            }
        }
        ranges.push(range);
    }
    Ok(Some(Candidate { planes, ranges }))
}

// Use a row only if it orders some link.
fn advance(links: &[Link], row: Row) -> Result<Option<Step>> {
    let mut tied = links.to_vec();
    restrict(&mut tied, std::slice::from_ref(&row))?;
    Ok((tied.len() < links.len()).then_some((row, tied)))
}

// Distinct ranges on required links can identify a loop even when
// each link separately fixes its coordinate and shows no motion.
fn shifted(
    dims: &[usize],
    graph: &Incidence<'_>,
    mut attempt: impl FnMut(&[Axis]) -> Result<Option<Step>>,
) -> Result<Option<Step>> {
    let mut seeds = Vec::new();
    for (s, &dim) in dims.iter().enumerate() {
        for axis in 0..dim {
            if changes(graph, s, dim, axis)? {
                seeds.push((s, axis));
            }
        }
    }
    if seeds.is_empty() {
        return Ok(None);
    }
    let follow = |starts: &[(usize, usize)]| {
        followed(dims, graph, starts.iter().copied(), |kind| kind == Kind::Before)
    };
    let combined = attempt(&follow(&seeds)?)?;
    if combined.is_some() || seeds.len() == 1 {
        return Ok(combined);
    }
    // Guards can distinguish both an outer loop and a recurrence inside it.
    // Follow each loop separately, skipping seeds already reached on that axis.
    while let Some(&seed) = seeds.first() {
        let axes = follow(&[seed])?;
        if let Some(found) = attempt(&axes)? {
            return Ok(Some(found));
        }
        seeds.retain(|&(s, axis)| axes[s].0 != axis);
    }
    Ok(None)
}

fn changes(graph: &Incidence<'_>, s: usize, dim: usize, axis: usize) -> Result<bool> {
    let input = plane(dim, axis, -1).coefficients;
    let output = plane(dim, axis, 1).coefficients;
    let mut first = None;
    for e in graph.incident(s).filter(|e| e.kind == Kind::Before) {
        // The distance is output minus input. Negating the input selects its value.
        for (endpoint, a, b) in [(e.a, &input[..], &[][..]), (e.b, &[][..], &output[..])] {
            if endpoint == s
                && let Some(bounds) = e.pairs.range(a, b)?
            {
                let range = (bounds.min, bounds.max);
                if *first.get_or_insert_with(|| range.clone()) != range {
                    return Ok(true);
                }
            }
        }
    }
    Ok(false)
}

fn signed(dims: &[usize], axes: &[Axis], sign: i64) -> Row {
    dims.iter().zip(axes).map(|(&d, &(axis, own))| plane(d, axis, sign * own)).collect()
}

// The tuple width denotes an unassigned axis. Each statement contributes
// its first seed to a joint direction, and can supply other seeds individually.
fn followed(
    dims: &[usize],
    graph: &Incidence<'_>,
    seeds: impl IntoIterator<Item = (usize, usize)>,
    follows: impl Fn(Kind) -> bool,
) -> Result<Vec<Axis>> {
    let mut axes: Vec<Axis> = dims.iter().map(|&d| (d, 0)).collect();
    let mut frontier = Vec::new();
    for (s, axis) in seeds {
        if axes[s].0 == dims[s] {
            axes[s] = (axis, 1);
            frontier.push(s);
        }
    }
    while let Some(known) = frontier.pop() {
        let moving = axes[known];
        let from = plane(dims[known], moving.0, moving.1).coefficients;
        for e in graph.incident(known).filter(|e| follows(e.kind)) {
            let next = if e.a == known { e.b } else { e.a };
            if axes[next].0 == dims[next]
                && let Some(chosen) = partner(e, known, moving, &from, dims[next])?
            {
                axes[next] = chosen;
                frontier.push(next);
            }
        }
    }
    Ok(axes)
}

// Follow the neighbour with the greatest reduction in spread. A fixed
// endpoint cannot reduce it. Reversing an axis preserves its own spread.
fn partner(
    link: &Link,
    known: usize,
    moving: Axis,
    from: &[i64],
    dim: usize,
) -> Result<Option<Axis>> {
    let spread = |a: &[i64], b: &[i64]| -> Result<Option<Int>> {
        let bounds = if link.a == known { link.pairs.range(a, b) } else { link.pairs.range(b, a) }?;
        Ok(bounds.and_then(|b| b.min.zip(b.max)).map(|(lo, hi)| hi - lo))
    };
    let Some(alone) = spread(from, &[])? else { return Ok(None) };
    if alone == Int::ZERO {
        return Ok(None);
    }
    let mut best = None;
    let mut most = Int::ZERO;
    let candidates = (0..dim).flat_map(|axis| {
        ratios(link, known, moving, axis).into_iter().map(move |rate| (axis, rate))
    });
    for (axis, rate) in candidates {
        let mut to = plane(dim, axis, rate).coefficients;
        let Some(own) = spread(&[], &to)? else { continue };
        if own == Int::ZERO {
            continue;
        }
        for signed in [rate, -rate] {
            to[axis] = signed;
            let Some(joint) = spread(from, &to)? else { continue };
            if joint <= *(&alone).max(&own) {
                let gain = &alone + &own - joint;
                if gain > most {
                    most = gain;
                    best = Some((axis, signed));
                }
            }
        }
    }
    Ok(best)
}

// Try unit speed and every integral rate relating the two axes on the link.
fn ratios(link: &Link, known: usize, (i, own): Axis, axis: usize) -> BTreeSet<i64> {
    let (near, far) =
        if link.a == known { (Side::Input, Side::Output) } else { (Side::Output, Side::Input) };
    let stated = link.pairs.clauses().iter().flatten().filter_map(|atom| {
        let step = i128::from(i64::try_from(atom.0.coefficient(near.var(i))?).ok()?);
        let other = i64::try_from(atom.0.coefficient(far.var(axis))?).ok()?;
        let scaled = i128::from(own) * i128::from(other);
        if scaled % step != 0 {
            return None;
        }
        i64::try_from((scaled / step).abs()).ok()
    });
    stated.chain([1]).collect()
}

// The least distance around a cycle of required orders, along the planes.
fn cycle_distance(cycle: &[usize], links: &[&Link], planes: &[Hyperplane]) -> Result<Int> {
    let mut total = Int::ZERO;
    for (&a, &b) in cycle.iter().zip(cycle.iter().cycle().skip(1)) {
        let mut least = None;
        for e in links.iter().filter(|e| e.a == a && e.b == b) {
            let min = e.distance(planes)?.and_then(|bounds| bounds.min);
            least = least.into_iter().chain(min).min();
        }
        total += least.unwrap_or(Int::ZERO);
    }
    Ok(total)
}

// Offsets that keep every required order along the planes. A statement on a positive cycle can
// leave the direction: its coefficient becomes zero, so it keeps one time along this row. Each
// round removes one statement.
fn sparse_axis(links: &[Link], mut planes: Row, max: u32) -> Result<Option<Row>> {
    let links: Vec<&Link> = required(links).collect();
    let mut ranges = distances(&links, &planes)?;
    for _ in 0..=planes.len() {
        let Some(graph) = offset_graph(&links, &ranges, planes.len(), max) else {
            return Ok(None);
        };
        if let Some(offsets) = graph.solve()? {
            return Ok(Some(place(planes, offsets)));
        }
        let Some(cycle) = graph.cycle() else { return Ok(None) };
        let moving = cycle.into_iter().filter(|&s| !planes[s].is_constant());
        let Some((dim, s)) = moving.map(|s| (planes[s].coefficients.len(), s)).min() else {
            return Ok(None);
        };
        planes[s] = plane(dim, 0, 0);
        for (e, range) in links.iter().zip(&mut ranges).filter(|(e, _)| e.a == s || e.b == s) {
            *range = e.distance(&planes)?;
        }
    }
    Ok(None)
}
