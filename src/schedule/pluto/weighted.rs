//! Split only additive objectives. Inside a large connected component,
//! fix a direction and optimize one offset ceiling per named rule.
use super::dense::fits;
use super::links::{Link, required, restrict};
use super::state::{DEPTH, Pass, Solver, Start, gives_way, is_spent};
use super::{Candidate, Kind, Next, Row, Solved, explain, groups, place, stalled, width};
use crate::{
    Cap, Error, Int, Result,
    schedule::search::{Score, Search},
    solver::Bounds,
};

/// The statements that a scalar row of a weighted search can keep at one time.
const CLUSTER: usize = 4;

#[derive(Clone, Copy)]
enum Direction<'a> {
    /// One time for each group of at most this many statements.
    Groups(usize),
    Axis(usize, i64),
    Proposal(&'a Row),
}

impl Solver<'_> {
    pub(super) fn weighted(
        &mut self,
        dims: &[usize],
        mut links: Vec<Link>,
        start: Start,
        pass: Pass,
    ) -> Result<Solved> {
        match start {
            Start::Automatic => return self.recurse(dims, links, 0, pass),
            Start::Fallback => return self.decompose(dims, links, 0, pass),
            Start::Separate => {}
        }
        if dims.is_empty() {
            return Ok(Solved::default());
        }
        let (_, candidate) = self
            .priced(dims, &links, Direction::Groups(1))?
            .ok_or_else(|| stalled("no scalar row separates the weighted components", &links))?;
        let row = candidate.apply(&mut links)?;
        Ok(prepend(row, self.recurse(dims, links, 0, pass)?))
    }

    fn recurse(
        &mut self,
        dims: &[usize],
        links: Vec<Link>,
        depth: usize,
        pass: Pass,
    ) -> Result<Solved> {
        explain::rows(depth);
        if depth > DEPTH {
            return Err(Error::cap(Cap::ComponentRecursion));
        }
        // A new dense model would search all iterator dimensions again
        // when a sparse prefix has already carried some dependences.
        if links.is_empty() {
            return self.local(dims, links);
        }
        if depth == 0 && fits(dims, &links) {
            match self.model(dims, &links, pass.last) {
                Err(error) if gives_way(&error) => {
                    explain::transition(Some(&error), Next::Route("directions", pass.merge));
                }
                result => return result,
            }
        }
        self.decompose(dims, links, depth, pass)
    }

    fn decompose(
        &mut self,
        dims: &[usize],
        mut links: Vec<Link>,
        depth: usize,
        pass: Pass,
    ) -> Result<Solved> {
        let ids = groups::connected(dims.len(), &links);
        if groups::count(&ids) > 1 {
            let mut parts = Vec::new();
            for group in groups::partition(dims, links, &ids) {
                let part = self.recurse(&group.dims, group.links, depth, pass)?;
                parts.push((group.members, part));
            }
            return Ok(groups::join(dims, parts));
        }
        if required(&links).next().is_none() {
            let mut out = self.local(dims, vec![])?;
            for (i, row) in out.rows.iter_mut().enumerate() {
                let (_, fitted) = self
                    .priced(dims, &links, Direction::Axis(i, 1))?
                    .ok_or_else(|| stalled("no offsets fit the proposed axis", &links))?;
                *row = fitted.planes;
            }
            return Ok(out);
        }
        let row = self.cheapest(dims, &links, pass)?.apply(&mut links)?;
        Ok(prepend(row, self.recurse(dims, links, depth + 1, pass)?))
    }

    /// The cheapest direction that carries a whole required link.
    fn cheapest(&mut self, dims: &[usize], links: &[Link], pass: Pass) -> Result<Candidate> {
        let before = required(links).count();
        let dim = if self.opts.scalar_only() { 0 } else { width(dims) };
        let end = if dims.iter().all(|&d| d == dim) { dim } else { 2 * dim };
        let axes = (0..end).flat_map(|i| [Direction::Axis(i, 1), Direction::Axis(i, -1)]);
        let mut best = None;
        let groups = [Direction::Groups(1), Direction::Groups(CLUSTER)];
        for direction in groups.into_iter().chain(axes) {
            let Some((score, row)) = self.priced(dims, links, direction)? else { continue };
            let after = row.remaining(links);
            if after >= before {
                continue;
            }
            let key = (if self.carry { after } else { 0 }, score, after);
            if best.as_ref().is_none_or(|(k, _)| key < *k) {
                best = Some((key, row));
            }
        }
        if let Some((_, answer)) = best {
            return Ok(answer);
        }
        // Different validity components may need different directions.
        // Use a legal proposal to select the slopes and edges to carry, then
        // fit all offsets together with the original named objectives.
        let validity = required(links).cloned().collect();
        let pass = Pass { modelled: false, ..pass };
        for proposal in self.solve(dims, validity, Start::Separate, pass)?.rows {
            if let Some((_, row)) = self.priced(dims, links, Direction::Proposal(&proposal))?
                && row.remaining(links) < before
            {
                return Ok(row);
            }
        }
        Err(stalled("no weighted direction or component proposal carries an order", links))
    }

    /// Fit the offsets of a legal solve to all preferences and keep its directions. A refitted
    /// row ties no pair that the old one separates, so the rows after it stay legal.
    pub(super) fn reprice(
        &mut self,
        dims: &[usize],
        mut links: Vec<Link>,
        mut solved: Solved,
    ) -> Result<Solved> {
        for e in &mut links {
            e.named = true;
        }
        restrict(&mut links, &[])?;
        for row in &mut solved.rows {
            let fitted = match self.priced(dims, &links, Direction::Proposal(&*row)) {
                // The orders are met, so without an answer the offsets stay as they are.
                Err(error) if gives_way(&error) || is_spent(&error) => None,
                fitted => fitted?,
            };
            if let Some((_, fitted)) = fitted {
                *row = fitted.apply(&mut links)?;
            } else {
                restrict(&mut links, std::slice::from_ref(&*row))?;
            }
        }
        // A row fits the pairs that the rows before it leave, so it can start a band.
        solved.starts = (0..solved.rows.len()).collect();
        Ok(solved)
    }

    // A scalar row strictly separates groups. A signed axis can leave ties for
    // later rows. In both cases the graph prices the complete set of active links.
    fn priced(
        &mut self,
        dims: &[usize],
        links: &[Link],
        direction: Direction<'_>,
    ) -> Result<Option<(Score, Candidate)>> {
        self.trial()?;
        let scalar = matches!(direction, Direction::Groups(_));
        let mut ids: Vec<usize> = (0..dims.len()).collect();
        let planes = match direction {
            Direction::Groups(limit) => {
                ids = self.groups(dims, links, limit)?;
                groups::direction(dims, 0, 0)
            }
            Direction::Axis(axis, sign) => groups::direction(dims, axis, sign),
            Direction::Proposal(row) => row.clone(),
        };
        let count = groups::count(&ids);
        // Compress gaps between occupied scalar positions without increasing
        // any cost or losing a strict edge.
        let last = u32::try_from(count - 1).unwrap_or(u32::MAX);
        let max = self.opts.max_offset.min(if scalar { last } else { u32::MAX });
        let mut search = Search::new(max);
        let mut ranges = Vec::with_capacity(links.len());
        for rule in links.chunk_by(|a, b| a.rule == b.rule) {
            let mut soft = vec![];
            for e in rule {
                let (a, b) = (ids[e.a], ids[e.b]);
                // Links without points are gone, so two constant planes stay at distance zero.
                let bounds = if planes[e.a].is_constant() && planes[e.b].is_constant() {
                    Bounds { min: Some(Int::ZERO), max: Some(Int::ZERO) }
                } else {
                    let reason = "the proposed direction has no distance range";
                    e.distance(&planes)?.ok_or_else(|| stalled(reason, std::slice::from_ref(e)))?
                };
                if e.kind == Kind::Before {
                    let Some(min) = &bounds.min else { return Ok(None) };
                    if a == b && *min < Int::ZERO {
                        return Ok(None);
                    }
                    let strict = match direction {
                        Direction::Groups(_) => a != b,
                        Direction::Axis(..) => false,
                        // Carry the edges that the proposal carries.
                        Direction::Proposal(row) => {
                            *min > Int::from(row[e.a].offset - row[e.b].offset)
                        }
                    };
                    search.require(a, b, Int::from(strict) - min);
                } else {
                    soft.push((a, b, bounds.clone()));
                }
                ranges.push(bounds);
            }
            if let Some(goal) = rule[0].goal() {
                search.prefer(rule[0].kind, goal, soft);
            }
        }
        let Some((score, mut times)) = search.fit(count, &mut self.budget)? else {
            return Ok(None);
        };
        if scalar {
            groups::tighten(&ids, links, &mut times);
        }
        let planes = place(planes, ids.into_iter().map(|id| times[id]).collect());
        Ok(Some((score, Candidate { planes, ranges })))
    }
}

fn prepend(row: Row, mut out: Solved) -> Solved {
    out.rows.insert(0, row);
    for start in &mut out.starts {
        *start += 1;
    }
    out.starts.insert(0, 0);
    out
}
