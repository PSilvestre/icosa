//! Choose the searches of one affine solve and try them in order. A search that stalls or meets
//! a limit of its own gives way to the next one.
use super::{
    AffineOptions, Fusion, Kind, Row, Solved,
    explain::{self, Next},
    groups::{self, Group},
    links::{Link, required, restrict},
    offsets, place, stalled, width,
};
use crate::algebra::{Side, Space};
use crate::name::Var;
use crate::schedule::search::Graph;
use crate::{Cap, Error, Limit, Result, Set, Work, runtime};
use std::collections::{BTreeSet, HashSet};
use std::sync::Arc;

/// The largest [`size`] of a problem that starts with the dense model. The model is much slower
/// than the component search, but it can keep a tileable band that components cut.
const DENSE_SIZE: usize = 48;
/// The work units of a dense model that another attempt can follow.
const DENSE_WORK: usize = 8_192;
/// The work units of a dense model for each unit of [`AffineOptions::budget`] left.
const BRANCH_WORK: usize = 1_024;
/// The nesting of rows and components in a component search.
pub(super) const DEPTH: usize = 64;
/// The statements that greedy fusion can join in one group.
pub(super) const FUSION: usize = 64;
/// The statements that a scalar row of a weighted search can keep at one time.
pub(super) const CLUSTER: usize = 4;

const SPENT: &str = "the coefficient model spent its share of the work";

/// Whether [`Solver::budget`] ran out.
pub(super) fn is_spent(error: &Error) -> bool {
    error.hit_cap(&[
        Cap::AffineRows,
        Cap::AffineRankBranches,
        Cap::ComponentDirections,
        Cap::ClockFeasibilityChecks,
    ])
}

/// Whether another search can still settle the problem. The work of the request, cancellation
/// and the budget of the solve end every search.
pub(super) fn gives_way(error: &Error) -> bool {
    matches!(error, Error::Stalled | Error::Limit(Limit::Workspace { .. } | Limit::Cap(_)))
        && !is_spent(error)
}

/// How a component search starts.
#[derive(Clone, Copy)]
pub(super) enum Start {
    /// With a scalar row that separates the components.
    Separate,
    /// With the loops that all statements share.
    Automatic,
    /// With fused components, after the dense model failed.
    Fallback,
}

#[derive(Clone, Copy)]
enum Search {
    /// The first axis of every statement, if it meets every preference exactly.
    Unit,
    /// All coefficients of a row together.
    Dense,
    Components(Start),
}

impl Search {
    /// The name in a search report.
    fn strategy(self) -> &'static str {
        match self {
            Self::Dense => "model",
            Self::Components(Start::Separate) => "scalar",
            Self::Unit | Self::Components(_) => "directions",
        }
    }
}

/// What one component search may do.
#[derive(Clone, Copy)]
pub(super) struct Pass {
    /// Keep one inner order across the steps of a fixed axis, and move statements across cuts.
    pub(super) merge: bool,
    /// The dense model of the whole problem would fail again.
    pub(super) modelled: bool,
    /// No other attempt follows, so a dense model has no share of its own.
    pub(super) last: bool,
}

/// One affine solve. All attempts spend the same trial budget.
pub(super) struct Solver<'a> {
    pub(super) opts: &'a AffineOptions,
    pub(super) budget: usize,
    /// Carry as many required pieces as possible on each row.
    pub(super) carry: bool,
    /// Whether [`Pass::merge`] changed a component search. If not, a pass without it is the same.
    pub(super) merged: bool,
    /// The statements of the largest model that spent its share. It is not known to stall.
    undecided: usize,
}

/// The attempts that gave way.
#[derive(Default)]
struct Misses {
    /// The error of the last attempt, until the report has it.
    last: Option<Error>,
    /// The first limit.
    limit: Option<Limit>,
}

impl Misses {
    fn enter(&mut self, strategy: &'static str, merge: bool) {
        match self.last.take() {
            Some(error) => explain::transition(Some(&error), Next::Route(strategy, merge)),
            None => explain::route(strategy),
        }
    }

    fn record(&mut self, error: Error) {
        if let Error::Limit(reason) = error {
            self.limit.get_or_insert(reason);
        }
        self.last = Some(error);
    }

    /// A limit leaves more to try than a stall, so it decides the error.
    fn close(self, undecided: bool) -> Error {
        let error = self.last.expect("a search of a plan solves or fails");
        explain::transition(Some(&error), Next::Done);
        let limit = self.limit.or(undecided.then_some(Limit::cap(Cap::AffineRankBranches)));
        limit.map_or(error, Error::Limit)
    }
}

/// Find rows for `links`. If no search meets the required orders together with the preferences,
/// find rows for the orders alone and fit the preferences to their directions.
pub(super) fn solve(
    domain: &Set,
    links: Vec<Link>,
    opts: &AffineOptions,
    carry: bool,
) -> Result<Solved> {
    if opts.budget == 0 {
        return Err(Error::cap(Cap::AffineRows));
    }
    let dims: Vec<usize> = domain.spaces().map(Space::arity).collect();
    let mut solver = Solver { opts, budget: opts.budget, carry, merged: false, undecided: 0 };
    let mut misses = Misses::default();
    let relax = opts.fusion != Fusion::Joint && links.iter().any(|e| e.kind != Kind::Before);
    let searches = plan(domain, &dims, &links, opts, carry)?;
    if let Some(out) = solver.attempt(&dims, &links, &searches, !relax, &mut misses)? {
        return Ok(out);
    }
    if relax {
        let hard: Vec<Link> = required(&links).cloned().collect();
        let searches = plan(domain, &dims, &hard, opts, carry)?;
        if let Some(out) = solver.attempt(&dims, &hard, &searches, true, &mut misses)? {
            return solver.reprice(&dims, links, out);
        }
    }
    Err(misses.close(solver.undecided > 0))
}

/// The searches for `links` in order, and whether each one may merge.
fn plan(
    domain: &Set,
    dims: &[usize],
    links: &[Link],
    opts: &AffineOptions,
    carry: bool,
) -> Result<Vec<(Search, bool)>> {
    let model = [(Search::Unit, true), (Search::Dense, true)];
    let start = match opts.fusion {
        Fusion::Joint => return Ok(model.to_vec()),
        Fusion::Separate => Start::Separate,
        Fusion::Auto if !fits(dims, links) => Start::Automatic,
        // Named goals decide the fusion of two phases themselves.
        Fusion::Auto
            if !carry
                && opts.max_offset > 0
                && links.iter().all(|e| e.goal().is_none())
                && barrier(domain, links)? =>
        {
            Start::Separate
        }
        Fusion::Auto => Start::Fallback,
    };
    let first: &[_] = match start {
        Start::Separate => &[],
        Start::Automatic => &model[..1],
        Start::Fallback => &model[..],
    };
    let components = [true, false].map(|merge| (Search::Components(start), merge));
    Ok(first.iter().copied().chain(components).collect())
}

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

/// Whether every producer must precede every consumer, across the whole domain.
/// A partial product (including a pointwise pipeline) is no reason to cut.
fn barrier(domain: &Set, links: &[Link]) -> Result<bool> {
    let sources: BTreeSet<_> = required(links).map(|e| e.a).collect();
    let n = domain.spaces().len();
    if sources.is_empty() || sources.len() == n || required(links).any(|e| sources.contains(&e.b)) {
        return Ok(false);
    }
    if links.iter().any(|e| e.kind == Kind::Align) || domain.spaces().any(|s| s.arity() == 0) {
        return Ok(false);
    }
    let spaces: Vec<_> = domain.space_views().map(|(_, f)| f).collect();
    let mut complete = BTreeSet::new();
    for e in required(links) {
        let [a] = spaces[e.a].clauses() else { return Ok(false) };
        let target = crate::algebra::rename(spaces[e.b], Side::Input, Side::Output);
        let [b] = target.clauses() else { return Ok(false) };
        let covered = |a_test: &crate::solver::Atom| {
            !a_test.0.variables().any(Var::is_local) && (a.contains(a_test) || b.contains(a_test))
        };
        if e.pairs.clauses().iter().any(|row| row.iter().all(covered)) && e.pairs.occupied()? {
            complete.insert((e.a, e.b));
        }
    }
    Ok(complete.len() == sources.len() * (n - sources.len()))
}

impl Solver<'_> {
    pub(super) fn trial(&mut self) -> Result<()> {
        let left = self.budget.checked_sub(1);
        self.budget = left.ok_or(Error::cap(Cap::ComponentDirections))?;
        runtime::charge(Work::Direction, 1)
    }

    /// The rows of the first search that finds any. `last`: nothing follows these searches.
    fn attempt(
        &mut self,
        dims: &[usize],
        links: &[Link],
        searches: &[(Search, bool)],
        last: bool,
        misses: &mut Misses,
    ) -> Result<Option<Solved>> {
        let (mut failed, mut spent) = (false, false);
        self.merged = false;
        for (i, &(search, merge)) in searches.iter().enumerate() {
            let last = last && i + 1 == searches.len();
            let differs = merge || self.merged || last && self.undecided > 0;
            if !differs {
                continue;
            }
            misses.enter(search.strategy(), merge);
            let result = match search {
                Search::Unit => self.unit(dims, links),
                Search::Dense => self.dense(dims, links, last),
                Search::Components(start) => {
                    let pass = Pass { merge, modelled: failed || (spent && !last), last };
                    self.components(dims, links.to_vec(), start, pass).map(Some)
                }
            };
            match (result, search) {
                (Ok(Some(out)), _) => return Ok(Some(out)),
                (Ok(None), Search::Dense) => {
                    spent = true;
                    misses.record(stalled(SPENT, links));
                }
                (Ok(None), _) => {}
                (Err(error), _) if gives_way(&error) => {
                    failed |= matches!(search, Search::Dense);
                    misses.record(error);
                }
                (Err(error), _) => return Err(error),
            }
        }
        Ok(None)
    }

    /// The unit row, if every preference has distance zero along it. It then meets the lower
    /// bound of each objective.
    fn unit(&self, dims: &[usize], links: &[Link]) -> Result<Option<Solved>> {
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
    fn dense(&mut self, dims: &[usize], links: &[Link], last: bool) -> Result<Option<Solved>> {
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

    fn components(
        &mut self,
        dims: &[usize],
        mut links: Vec<Link>,
        start: Start,
        mut pass: Pass,
    ) -> Result<Solved> {
        let (count, named) = (links.len(), links.iter().any(|e| e.goal().is_some()));
        restrict(&mut links, &[])?;
        // The dense model can succeed once the links without pairs are gone.
        pass.modelled &= links.len() == count;
        if named {
            self.weighted(dims, links, start, pass)
        } else {
            self.solve(dims, links, start, pass)
        }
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
