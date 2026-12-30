//! Search all coefficients of a row together, for a problem or for one component of it. The unit
//! row needs no search, so it comes first.
use super::{
    Fusion, Kind, Row, Solved, explain,
    groups::{self, Group},
    links::{Link, required, restrict},
    offsets, place, stalled,
    state::Solver,
    width,
};
use crate::schedule::search::Graph;
use crate::{Cap, Error, Result, runtime};
use std::{collections::HashSet, sync::Arc};

/// The largest [`size`] of a problem that starts with the dense model. The model is much slower
/// than the component search, but it can keep a tileable band that components cut.
const DENSE_SIZE: usize = 48;
/// The work units of a dense model that another attempt can follow.
const DENSE_WORK: usize = 8_192;
/// The work units of a dense model for each unit of [`AffineOptions::budget`] left.
const BRANCH_WORK: usize = 1_024;

pub(super) const SPENT: &str = "the coefficient model spent its share of the work";

/// The size of the dense model of `links`: the slopes and the offset of each statement, and each
/// distinct link. A rule that repeats the pairs of another one adds rows only as a named goal.
fn size(dims: &[usize], links: &[Link]) -> usize {
    let key = |e: &Link| (e.a, e.b, e.kind as u8, Arc::as_ptr(&e.pairs), e.goal().map(|_| e.rule));
    let distinct: HashSet<_> = links.iter().map(key).collect();
    dims.iter().map(|d| d + 1).sum::<usize>() + distinct.len()
}

/// Whether the dense model of `links` is small enough to try.
pub(super) fn fits(dims: &[usize], links: &[Link]) -> bool {
    size(dims, links) <= DENSE_SIZE
}

impl Solver<'_> {
    /// The unit row, if every preference has distance zero along it. It then meets the lower
    /// bound of each objective.
    pub(super) fn unit(&self, dims: &[usize], links: &[Link]) -> Result<Option<Solved>> {
        if self.carry || self.opts.scalar_only() || dims.is_empty() || dims.iter().any(|&d| d != 1)
        {
            return Ok(None);
        }
        let planes = groups::direction(dims, 0, 1);
        let Some(row) = offsets(links.iter(), &planes, self.opts.max_offset)? else {
            return Ok(None);
        };
        let mut ties = links.to_vec();
        restrict(&mut ties, std::slice::from_ref(&row))?;
        let out = Solved { rows: vec![row], starts: vec![0], ..Solved::default() };
        out.ranked(dims.len(), &ties, &[]).map(Some)
    }

    /// Solve all links together with dense rows. `None`: another attempt follows, and this one
    /// spent its share of the work.
    pub(super) fn dense(
        &mut self,
        dims: &[usize],
        links: &[Link],
        last: bool,
    ) -> Result<Option<Solved>> {
        if self.budget == 0 {
            return Err(Error::cap(Cap::AffineRows));
        }
        let budget = self.budget.saturating_mul(BRANCH_WORK);
        let share = if last { budget } else { budget.min(DENSE_WORK) };
        let result = runtime::with_budget(share, || self.local(dims, links.to_vec()));
        if matches!(result, Ok(None)) {
            if last {
                return Err(Error::cap(Cap::AffineRankBranches));
            }
            self.undecided = self.undecided.max(dims.len());
        } else if dims.len() >= self.undecided {
            self.undecided = 0;
        }
        result
    }

    /// Solve one component, or the links that a prefix leaves, without a component search.
    pub(super) fn model(&mut self, dims: &[usize], links: &[Link], last: bool) -> Result<Solved> {
        match self.unit(dims, links) {
            Ok(Some(out)) => return Ok(out),
            Ok(None) | Err(Error::Stalled) => {}
            Err(error) => return Err(error),
        }
        self.dense(dims, links, last)?.ok_or_else(|| stalled(SPENT, links))
    }

    /// Dense rows. Without links, each iterator is a row.
    pub(super) fn local(&mut self, dims: &[usize], mut links: Vec<Link>) -> Result<Solved> {
        explain::rows(0);
        let out = if self.carry {
            self.carry_all(dims, &mut links)?
        } else if links.is_empty() {
            let dim = width(dims);
            if dim > 0 && self.opts.scalar_only() {
                return Err(stalled("iterator coefficients are disabled", &links));
            }
            let rows = (0..dim).map(|axis| groups::direction(dims, axis, 1)).collect();
            let starts = if dim > 0 { vec![0] } else { vec![] };
            Solved { rows, starts, ..Solved::default() }
        } else {
            self.bands(dims, &mut links)?
        };
        out.ranked(dims.len(), &links, &[])
    }

    fn bands(&mut self, dims: &[usize], links: &mut Vec<Link>) -> Result<Solved> {
        let mut out = Solved::default();
        let mut start = 0;
        for _ in 0..width(dims) {
            explain::rows(out.rows.len());
            let row = loop {
                if self.budget == 0 {
                    return Err(Error::cap(Cap::AffineRows));
                }
                if let Some(row) = self.next_row(dims, links, &out.rows)? {
                    break row;
                }
                if start == out.rows.len() {
                    return Err(stalled("no independent affine row extends the prefix", links));
                }
                restrict(links, &out.rows[start..])?;
                start = out.rows.len();
            };
            if start == out.rows.len() {
                out.starts.push(start);
            }
            out.rows.push(row);
        }
        restrict(links, &out.rows[start..])?;
        Ok(out)
    }

    fn carry_all(&mut self, dims: &[usize], links: &mut Vec<Link>) -> Result<Solved> {
        let mut out = Solved::default();
        restrict(links, &[])?;
        let mut before = required(links).count();
        while before > 0 {
            explain::rows(out.rows.len());
            // A scalar assignment can carry every hard edge in a DAG. When
            // scoring preferences, other full-carry rows may have a lower cost.
            let scalar = || {
                let mut graph = Graph::new(dims.len(), self.opts.max_offset);
                for e in links.iter() {
                    graph.add(e.a, e.b, &1.into());
                }
                graph.solve()
            };
            let row = if !self.opts.goals.explicit()
                && let Some(times) = scalar()?
            {
                place(groups::direction(dims, 0, 0), times)
            } else {
                self.next_row(dims, links, &[])?
                    .ok_or_else(|| stalled("no row carries a required piece", links))?
            };
            restrict(links, std::slice::from_ref(&row))?;
            let after = required(links).count();
            if after == before {
                return Err(stalled("the chosen row left every required piece tied", links));
            }
            before = after;
            out.starts.push(out.rows.len());
            out.rows.push(row);
        }
        Ok(out)
    }

    /// The next dense row. It extends the band `rows`, or carries the most required pieces.
    fn next_row(&mut self, dims: &[usize], links: &[Link], rows: &[Row]) -> Result<Option<Row>> {
        if !self.carry
            && self.opts.fusion == Fusion::Auto
            && !self.opts.goals.explicit()
            && let Some(row) = self.coincident(dims, links, rows)?
        {
            return Ok(Some(row));
        }
        self.fit(dims, links, rows, width(dims), true)
    }

    // At zero distance the shared envelope is optimal. The remaining costs add
    // across groups. Keep the rank deadline of the full band in every group.
    fn coincident(&mut self, dims: &[usize], links: &[Link], rows: &[Row]) -> Result<Option<Row>> {
        let height = width(dims);
        let ids = groups::connected(dims.len(), links);
        if groups::count(&ids) <= 1 {
            return Ok(None);
        }
        let mut row = groups::direction(dims, 0, 0);
        for Group { members, dims, mut links } in groups::partition(dims, links.to_vec(), &ids) {
            for e in links.iter_mut().filter(|e| e.kind == Kind::Near) {
                e.kind = Kind::Align;
            }
            let prefix: Vec<Row> =
                rows.iter().map(|r| members.iter().map(|&s| r[s].clone()).collect()).collect();
            let Some(part) = self.fit(&dims, &links, &prefix, height, false)? else {
                return Ok(None);
            };
            for (s, plane) in members.into_iter().zip(part) {
                row[s] = plane;
            }
        }
        Ok(Some(row))
    }
}
