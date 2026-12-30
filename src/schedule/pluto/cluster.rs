//! Decompose validity into ordered components. Try a common loop before
//! committing to a scalar row that separates the components.
use super::axes::{Cut, Scope};
use super::dense::fits;
use super::groups::{Group, Incidence, components, count, direction, join, partition, spacing};
use super::links::{Link, required, restrict};
use super::state::{DEPTH, Pass, Solver, Start};
use super::{Kind, Next, Row, Solved, explain, place, sinks, stalled, width};
use crate::{Cap, Error, Result, algebra::Side, name::Var, runtime};
use std::collections::BTreeSet;

/// The statements that greedy fusion can join in one group.
const FUSION: usize = 64;

#[derive(Clone, Copy)]
struct Level {
    fusion: usize,
    depth: usize,
    pass: Pass,
}

impl Solver<'_> {
    /// Solve by ordered components.
    pub(super) fn solve(
        &mut self,
        dims: &[usize],
        mut links: Vec<Link>,
        start: Start,
        pass: Pass,
    ) -> Result<Solved> {
        let (fusion, loops) = match start {
            Start::Separate => (1, vec![]),
            Start::Automatic if !self.carry => {
                (FUSION, self.shared_loops(dims, &mut links, Scope::All)?)
            }
            Start::Automatic | Start::Fallback => (FUSION, vec![]),
        };
        self.inside(dims, links, loops, Level { fusion, depth: 0, pass })
    }

    /// Group the components of the required order, and fuse them up to `limit` statements.
    pub(super) fn groups(
        &mut self,
        dims: &[usize],
        links: &[Link],
        limit: usize,
    ) -> Result<Vec<usize>> {
        let n = dims.len();
        let mut ids = components(n, links, limit > 1);
        if limit > 1 {
            // Alignment requests can join whole components at the outer level.
            // Recompute the interior from validity alone so preferences cannot
            // impose cycles or prevent strict ordering within a group.
            if count(&ids) <= 1 {
                ids = components(n, links, false);
            }
            self.fuse(dims, &mut ids, links, limit)?;
        }
        Ok(ids)
    }

    // Move a component into an earlier group with a locality link that can share
    // a loop with it. All its predecessors must still precede that group or
    // belong to it. Avoid increasing the longest path to the group when adding
    // incoming edges.
    fn fuse(
        &mut self,
        dims: &[usize],
        ids: &mut [usize],
        links: &[Link],
        limit: usize,
    ) -> Result<()> {
        let mut parts = vec![vec![]; count(ids)];
        for (s, &i) in ids.iter().enumerate() {
            parts[i].push(s);
        }
        let mut pred = vec![vec![]; parts.len()];
        let mut near = vec![vec![]; parts.len()];
        for e in links {
            let (a, b) = (ids[e.a], ids[e.b]);
            if a != b {
                if e.kind == Kind::Before {
                    pred[b].push(a);
                } else {
                    near[a.max(b)].push(a.min(b));
                }
            }
        }
        let mut group = vec![0; parts.len()];
        let mut depth = Vec::new();
        let mut members: Vec<Vec<usize>> = Vec::new();
        let mut index = None;
        let mut shares = |existing: &[usize], new: &[usize]| -> Result<bool> {
            let mut joined = [existing, new].concat();
            joined.sort_unstable();
            let inner_dims: Vec<_> = joined.iter().map(|&s| dims[s]).collect();
            if width(&inner_dims) == 0 {
                return Ok(true);
            }
            let graph = index.get_or_insert_with(|| Incidence::new(dims.len(), links));
            let inner = graph.internal(&joined);
            Ok(self.shared_loop(&inner_dims, &inner, 0, Scope::All)?.is_some())
        };
        for (i, mut part) in parts.into_iter().enumerate() {
            let incoming = pred[i].iter().map(|&j| group[j]);
            let last = incoming.clone().max().unwrap_or(0);
            let target = near[i]
                .iter()
                .map(|&j| group[j])
                .filter(|&k| k >= last && members[k].len() + part.len() <= limit)
                .max_by_key(|&k| depth[k]);
            if let Some(k) = target
                && incoming.clone().all(|j| k == j || depth[j] < depth[k])
                && shares(&members[k], &part)?
            {
                group[i] = k;
                members[k].append(&mut part);
            } else {
                depth.push(incoming.map(|j| depth[j] + 1usize).max().unwrap_or(0));
                group[i] = members.len();
                members.push(part);
            }
        }
        for i in ids {
            *i = group[*i];
        }
        Ok(())
    }

    /// Accept shared loops in axis order and restrict the links only for accepted rows.
    fn shared_loops(
        &mut self,
        dims: &[usize],
        links: &mut Vec<Link>,
        scope: Scope,
    ) -> Result<Vec<Row>> {
        let mut rows = Vec::new();
        let mut start = 0;
        while let Some((axis, row)) = self.shared_loop(dims, links, start, scope)? {
            restrict(links, std::slice::from_ref(&row))?;
            rows.push(row);
            start = axis + 1;
        }
        Ok(rows)
    }

    /// Solve ties inside the accepted loops. Merging projects out fixed axes so
    /// the same inner order applies at each outer step.
    fn inside(
        &mut self,
        dims: &[usize],
        mut links: Vec<Link>,
        loops: Vec<Row>,
        level: Level,
    ) -> Result<Solved> {
        if loops.is_empty() {
            return self.split(dims, links, level);
        }
        let fixed = |s: usize| -> BTreeSet<usize> {
            let single = loops.iter().filter_map(|row| {
                let mut used = (0..dims[s]).filter(|&i| row[s].coefficients[i] != 0);
                used.next().filter(|_| level.pass.merge && used.next().is_none())
            });
            single.collect()
        };
        let fixed: Vec<BTreeSet<usize>> = (0..dims.len()).map(fixed).collect();
        self.merged |= fixed.iter().any(|axes| !axes.is_empty());
        let open: Vec<usize> = dims.iter().zip(&fixed).map(|(d, fixed)| d - fixed.len()).collect();
        let hidden = |e: &mut Link| -> Result<()> {
            let sides = [(Side::Input, &fixed[e.a]), (Side::Output, &fixed[e.b])];
            let vars = sides.iter().flat_map(|(side, axes)| axes.iter().map(|&i| side.var(i)));
            let shift = |x: Var| {
                let moved = sides.iter().find_map(|(side, axes)| {
                    side.index(x).map(|i| side.var(i - axes.range(..i).count()))
                });
                moved.unwrap_or(x)
            };
            e.pairs = e.pairs.derive((**e.pairs).clone().project(vars)?.rename(shift));
            Ok(())
        };
        runtime::map(links.iter_mut(), hidden)?;
        let mut out = self.split(&open, links, level)?;
        for row in &mut out.rows {
            for (plane, axes) in row.iter_mut().zip(&fixed) {
                for &i in axes {
                    plane.coefficients.insert(i, 0);
                }
            }
        }
        out.rows.splice(0..0, loops);
        out.starts = (0..out.rows.len()).collect();
        Ok(out)
    }

    fn sparse(&mut self, dims: &[usize], links: &[Link], next: Level) -> Result<Solved> {
        // A fused group with no open coordinates can still have a legal
        // statement order. A cyclic group falls through to the dense fallback.
        if width(dims) == 0 {
            return Solved::default().ranked(dims.len(), links, &[]);
        }
        if self.opts.scalar_only() {
            return Err(stalled("iterator coefficients are disabled", links));
        }
        if let Some((row, tied)) = self.carrying(dims, links)? {
            return self.inside(dims, tied, vec![row], next);
        }
        Err(stalled("no sparse direction carries a required order", links))
    }

    fn split(
        &mut self,
        dims: &[usize],
        mut links: Vec<Link>,
        Level { fusion, depth, pass }: Level,
    ) -> Result<Solved> {
        explain::rows(0);
        if depth > DEPTH {
            return Err(Error::cap(Cap::ComponentRecursion));
        }
        let next = Level { fusion: FUSION, depth: depth + 1, pass };
        let ids = self.groups(dims, &links, fusion)?;
        if count(&ids) <= 1 {
            if required(&links).next().is_none() {
                return self.local(dims, vec![]);
            }
            let result = self.sparse(dims, &links, next);
            // The model can still order components that no fixed direction orders.
            let failed = depth == 0 && pass.modelled;
            if !matches!(result, Err(Error::Stalled)) || failed || !fits(dims, &links) {
                return result;
            }
            explain::transition(Some(&Error::Stalled), Next::Route("model", pass.merge));
            let solved = self.model(dims, &links, pass.last)?;
            explain::transition(None, Next::Route("directions", pass.merge));
            return Ok(solved);
        }
        let times = spacing(&ids, &links)?;
        let allow_placement = fusion > 1 && pass.merge && !self.carry;
        let mut prefix = None;
        if allow_placement && depth == 0 {
            match self.across_cut(dims, &links, &times)? {
                Some(Cut::Project(candidate)) => {
                    self.merged = true;
                    let row = candidate.apply(&mut links)?;
                    return self.inside(dims, links, vec![row], next);
                }
                Some(Cut::Prefix(row)) => prefix = Some(row),
                None => {}
            }
        }
        if times.iter().any(|&t| t > i64::from(self.opts.max_offset)) {
            return Err(stalled("component spacing exceeds the offset bound", &links));
        }
        let sinks = if allow_placement { sinks::collect(dims, &links, &times) } else { Vec::new() };
        self.merged |= prefix.is_some() || !sinks.is_empty();
        let mut parts = Vec::new();
        for Group { members, dims: group, links: mut edges } in partition(dims, links, &ids) {
            // A cut separates groups. It does not prevent the statements
            // inside a group from sharing an iteration.
            let loops = if group.len() > 1 {
                // Alignment can join statements even if only a subset shares a loop.
                // Greedy fusion requires a common loop for the whole group.
                let aligned = pass.merge && edges.iter().any(|e| e.kind == Kind::Align);
                self.merged |= aligned;
                let scope = if aligned { Scope::Aligned } else { Scope::All };
                self.shared_loops(&group, &mut edges, scope)?
            } else {
                Vec::new()
            };
            // Without a shared loop, the group must split into its components.
            let inner = if loops.is_empty() { Level { fusion: 1, ..next } } else { next };
            let part = self.inside(&group, edges, loops, inner)?;
            parts.push((members, part));
        }
        let mut out = join(dims, parts);
        out.rows.insert(0, place(direction(dims, 0, 0), times));
        self.place_sinks(&mut out.rows, &sinks)?;
        if let Some(row) = prefix {
            // The prefix is weakly legal. The original suffix still orders
            // all ties, and exact copies of the prefix cannot break a tie.
            out.rows.retain(|r| *r != row);
            out.rows.insert(0, row);
        }
        out.starts = (0..out.rows.len()).collect();
        Ok(out)
    }
}
