//! Affine scheduling over the dual cones of the scoped relations.
mod axes;
mod cluster;
mod coefficients;
mod groups;
mod rows;
mod sinks;
mod weighted;
use super::{
    Goals, Kind, Problem, Schedule,
    explain::{self, Next},
    goals,
    loops::dot,
    search::Graph,
};
use crate::algebra::{PairView, Side, Sign, Space, where_signs};
use crate::name::Var;
use crate::solver::{Bounds, Formula};
use crate::{Affine, Error, Int, LimitReason, Name, Result, Set, Values, Work, invalid, runtime};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::sync::{Arc, Mutex, Weak};

/// How to handle strongly connected components of the required order.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Fusion {
    /// Choose a dense or decomposed search. A dense workspace limit can
    /// trigger decomposition under the same request.
    #[default]
    Auto,
    /// Keep a single coefficient model within the solver workspace allowance.
    Joint,
    /// Carry dependencies between components on a scalar outer row.
    Separate,
}

/// Per-solve settings for Pluto and Feautrier. The budget covers rank and
/// preference branches across all rows as well as sparse axis trials.
#[derive(Clone, Debug, PartialEq, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Pluto {
    /// Override the default objectives for named soft rules.
    pub goals: Goals,
    pub fusion: Fusion,
    /// Greedily extend each permutable band for the selected row order.
    pub maximize_band_depth: bool,
    /// Absolute bound on each iterator and parameter coefficient.
    #[serde(deserialize_with = "Option::deserialize")]
    pub max_coefficient: Option<u32>,
    /// Allow parameters in timestamps. Domain parameters remain symbolic.
    pub parametric: bool,
    /// Upper bound on the sum of absolute iterator coefficients per statement and row.
    pub max_norm: u32,
    pub max_offset: u32,
    pub budget: usize,
}

impl Default for Pluto {
    fn default() -> Self {
        Self {
            goals: Goals::new(),
            fusion: Fusion::Auto,
            maximize_band_depth: false,
            max_coefficient: None,
            parametric: true,
            max_norm: u32::MAX,
            max_offset: u32::MAX,
            budget: 100_000,
        }
    }
}

impl Pluto {
    /// Whether every plane of a row stays within the configured bounds.
    fn accepts(&self, row: &[Hyperplane]) -> bool {
        row.iter().all(|h| {
            let add = |sum: u64, a: &i64| sum.saturating_add(a.unsigned_abs());
            h.coefficients.iter().fold(0, add) <= u64::from(self.max_norm)
                && (0..=i64::from(self.max_offset)).contains(&h.offset)
                && (self.parametric || h.parameters.is_empty())
                && self.max_coefficient.is_none_or(|k| {
                    h.coefficients.iter().all(|a| a.unsigned_abs() <= u64::from(k))
                        && h.parameters.values().all(|v| num_traits::Signed::abs(v) <= Int::from(k))
                })
        })
    }

    /// Whether the bounds force every iterator coefficient to zero.
    fn scalar_only(&self) -> bool {
        self.max_coefficient == Some(0) || self.max_norm == 0
    }
}

/// One affine schedule coordinate for a statement.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Hyperplane {
    pub coefficients: Vec<i64>,
    pub offset: i64,
    pub parameters: Values,
}

impl Hyperplane {
    /// The time of this plane at the coordinates of `side`.
    pub(super) fn expression(&self, side: Side) -> Affine {
        let axes = self.coefficients.iter().enumerate().map(|(i, &a)| (side.var(i), Int::from(a)));
        let parameters = self.parameters.iter().map(|(&x, c)| (Var::Parameter(x), c.clone()));
        Affine::from_coefficients(Int::from(self.offset), axes.chain(parameters))
    }
    fn gap(&self, other: &Self) -> Affine {
        other.expression(Side::Output) - self.expression(Side::Input)
    }
    fn is_constant(&self) -> bool {
        self.parameters.is_empty() && self.coefficients.iter().all(|&c| c == 0)
    }
}

/// One schedule row inside a solve: a plane for each statement, by position.
type Row = Vec<Hyperplane>;

/// The rows and ranks of a solve, indexed by statement position. `ranks[i]` is
/// the final tie position of statement `i`.
#[derive(Debug, Default)]
struct Solved {
    rows: Vec<Row>,
    starts: Vec<usize>,
    ranks: Vec<usize>,
}

type Direction = smallvec::SmallVec<[i64; 2]>;

/// The key of the distance along two planes, and whether it stands for the opposite distance.
/// Opposite directions share one key. Trailing zeros add nothing to a distance.
fn oriented(source: &[i64], sink: &[i64]) -> ([Direction; 2], bool) {
    let terms = || source.iter().chain(sink);
    let negative = terms().find(|&&a| a != 0).is_some_and(|&a| a < 0);
    let flip = negative && terms().all(|&a| a != i64::MIN);
    let key = [source, sink].map(|plane| {
        let width = plane.iter().rposition(|&a| a != 0).map_or(0, |i| i + 1);
        plane[..width].iter().map(|&a| if flip { -a } else { a }).collect()
    });
    (key, flip)
}

/// Necessary tests for a row to be nonnegative on the related points of a link.
struct Certificate {
    /// Integral generators over the requested axes, each ending in its constant.
    generators: BTreeSet<Vec<Int>>,
    /// A fractional vertex needs counterexample refinement.
    incomplete: bool,
}

/// The point sets of one solve. Links with equal points share their proofs,
/// including links between different statements.
#[derive(Default)]
struct Table(Mutex<HashMap<Formula, Arc<Pairs>>>);

impl Table {
    fn share(self: &Arc<Self>, points: Formula) -> Arc<Pairs> {
        let unproved = |points: &Formula| {
            let (table, points) = (Arc::downgrade(self), points.clone());
            Arc::new(Pairs { table, points, facts: Mutex::default() })
        };
        self.0.lock().unwrap().entry(points).or_insert_with_key(unproved).clone()
    }
}

/// Related points and what the solve has proved about them.
struct Pairs {
    table: Weak<Table>,
    points: Formula,
    // The lock covers lookups and insertions only. A proof can start parallel work.
    facts: Mutex<Facts>,
}

#[derive(Default)]
struct Facts {
    occupied: Option<bool>,
    ranges: HashMap<[Direction; 2], Option<Bounds>>,
    // Keyed by the ordered axes, so each coefficient layout has its own entry.
    certificates: BTreeMap<Vec<Var>, Arc<Certificate>>,
}

impl std::ops::Deref for Pairs {
    type Target = Formula;

    fn deref(&self) -> &Formula {
        &self.points
    }
}

impl Pairs {
    /// The proofs of other points in the same solve.
    fn derive(&self, points: Formula) -> Arc<Self> {
        self.table.upgrade().expect("a solve owns its table").share(points)
    }

    fn occupied(&self) -> Result<bool> {
        if let Some(known) = self.facts.lock().unwrap().occupied {
            return Ok(known);
        }
        let found = self.points.feasible()?;
        self.facts.lock().unwrap().occupied = Some(found);
        Ok(found)
    }

    /// The range of the distance from the source to the sink along two planes without their
    /// offsets; `None` when nothing is related.
    fn range(&self, source: &[i64], sink: &[i64]) -> Result<Option<Bounds>> {
        let (key, flip) = oriented(source, sink);
        let turn = |range: Option<Bounds>| match range {
            Some(b) if flip => Some(Bounds { min: b.max.map(|x| -x), max: b.min.map(|x| -x) }),
            range => range,
        };
        if let Some(range) = self.facts.lock().unwrap().ranges.get(&key) {
            return Ok(turn(range.clone()));
        }
        let distance = dot(sink, Side::Output, sink.len()) - dot(source, Side::Input, source.len());
        let range = self.points.image_bounds(&distance)?;
        self.facts.lock().unwrap().ranges.insert(key, turn(range.clone()));
        Ok(range)
    }

    /// The certificate over `axes` in this order. Only a completed one is kept.
    fn certificate(&self, axes: &[Var]) -> Result<Arc<Certificate>> {
        if let Some(found) = self.facts.lock().unwrap().certificates.get(axes) {
            return Ok(found.clone());
        }
        let (generators, incomplete) = self.points.certificates(axes)?;
        let found = Arc::new(Certificate { generators, incomplete });
        self.facts.lock().unwrap().certificates.insert(axes.to_vec(), found.clone());
        Ok(found)
    }
}

#[derive(Clone)]
struct Link {
    rule: usize,
    // Component partitioning renumbers both endpoints.
    origin: [Name; 3],
    goal: Option<(u32, u32)>,
    kind: Kind,
    a: usize,
    b: usize,
    pairs: Arc<Pairs>,
}

impl Link {
    /// The range of the distance along `planes` without their offsets.
    fn distance(&self, planes: &[Hyperplane]) -> Result<Option<Bounds>> {
        let (a, b) = (&planes[self.a], &planes[self.b]);
        if a.parameters == b.parameters {
            return self.pairs.range(&a.coefficients, &b.coefficients);
        }
        self.pairs.image_bounds(&(a.gap(b) - Affine::constant(b.offset - a.offset)))
    }
}

fn required(links: &[Link]) -> impl Iterator<Item = &Link> {
    links.iter().filter(|e| e.kind == Kind::Before)
}

/// The largest iterator count of a statement.
fn width(dims: &[usize]) -> usize {
    dims.iter().copied().max().unwrap_or(0)
}

/// The distance of each link along parameter-free `planes`. Prove distinct ones in parallel, then
/// read them for every link, so the work does not depend on the timing of the workers.
fn distances(links: &[&Link], planes: &[Hyperplane]) -> Result<Vec<Option<Bounds>>> {
    let mut seen = HashSet::new();
    let mut distinct = links.to_vec();
    distinct.retain(|e| {
        let [a, b] = [e.a, e.b].map(|s| &planes[s].coefficients);
        seen.insert((Arc::as_ptr(&e.pairs), oriented(a, b).0))
    });
    runtime::map(distinct.into_iter(), |e| e.distance(planes).map(drop)).collect::<Result<()>>()?;
    links.iter().map(|e| e.distance(planes)).collect()
}

fn stalled(reason: &'static str, links: &[Link]) -> Error {
    let open = required(links).filter(|e| !e.pairs.clauses().is_empty());
    explain::stalled(reason, open.map(|e| e.origin))
}

struct Candidate {
    planes: Vec<Hyperplane>,
    ranges: Vec<Bounds>,
}

impl Candidate {
    fn shift(&self, e: &Link) -> Int {
        Int::from(self.planes[e.a].offset - self.planes[e.b].offset)
    }

    // A feasible hard edge has nonnegative distance. Its integer minimum
    // is attained, so equality here is equivalent to a nonempty tie.
    fn remaining(&self, links: &[Link]) -> usize {
        links
            .iter()
            .zip(&self.ranges)
            .filter(|(e, r)| e.kind == Kind::Before && r.min == Some(self.shift(e)))
            .count()
    }

    fn apply(self, links: &mut Vec<Link>) -> Result<Row> {
        let mut kept = Vec::new();
        for (mut e, r) in links.drain(..).zip(&self.ranges) {
            let shift = self.shift(&e);
            if r.min.as_ref().is_some_and(|lo| *lo > shift)
                || r.max.as_ref().is_some_and(|hi| *hi < shift)
            {
                continue;
            }
            if r.min.as_ref() != Some(&shift) || r.max.as_ref() != Some(&shift) {
                let gap = self.planes[e.a].gap(&self.planes[e.b]);
                e.pairs = e.pairs.derive(where_signs(&e.pairs, [(gap, Sign::Zero)])?);
                // A soft interval can straddle zero without containing it.
                if e.kind != Kind::Before && !e.pairs.occupied()? {
                    continue;
                }
            }
            kept.push(e);
        }
        *links = kept;
        Ok(self.planes)
    }
}

fn restrict(links: &mut Vec<Link>, rows: &[Row]) -> Result<()> {
    if !rows.is_empty() {
        let tie = |link: &mut Link| -> Result<()> {
            let ties = rows.iter().map(|row| (row[link.a].gap(&row[link.b]), Sign::Zero));
            link.pairs = link.pairs.derive(where_signs(&link.pairs, ties)?);
            Ok(())
        };
        runtime::map(links.iter_mut(), tie).collect::<Result<()>>()?;
    }
    let mut seen = HashSet::new();
    let mut distinct: Vec<&Pairs> = links.iter().map(|e| &*e.pairs).collect();
    distinct.retain(|pairs| seen.insert(std::ptr::from_ref(*pairs)));
    runtime::map(distinct.into_iter(), |pairs| pairs.occupied().map(drop))
        .collect::<Result<()>>()?;
    links.retain(|e| e.pairs.occupied().expect("the pairs of every link are tested"));
    Ok(())
}

// If the unit direction attains zero distance and exact alignment, it
// already meets both objective lower bounds. Avoid a dense dictionary.
fn unit(dims: &[usize], links: &[Link], options: &Pluto) -> Result<Option<Row>> {
    if options.scalar_only() || dims.iter().any(|&d| d != 1) {
        return Ok(None);
    }
    offsets(links.iter(), &groups::direction(dims, 0, 1), options.max_offset)
}

/// Offsets for `planes` that keep every required distance nonnegative and every other one zero.
fn offsets<'a>(
    links: impl Iterator<Item = &'a Link>,
    planes: &[Hyperplane],
    max: u32,
) -> Result<Option<Row>> {
    let links: Vec<&Link> = links.collect();
    let Some(graph) = offset_graph(&links, &distances(&links, planes)?, planes.len(), max) else {
        return Ok(None);
    };
    Ok(graph.solve()?.map(|offsets| place(planes.to_vec(), offsets)))
}

/// Difference constraints on the offsets of `count` statements, given the distance of each
/// link along their planes. `None` if a needed bound is infinite.
fn offset_graph(
    links: &[&Link],
    distances: &[Option<Bounds>],
    count: usize,
    max: u32,
) -> Option<Graph> {
    let mut graph = Graph::new(count, max);
    for (e, distance) in links.iter().zip(distances) {
        let Some(Bounds { min, max }) = distance else { continue };
        let min: &Int = min.as_ref()?;
        graph.add(e.a, e.b, &-min);
        if e.kind != Kind::Before {
            graph.add(e.b, e.a, max.as_ref()?);
        }
    }
    Some(graph)
}

fn place(mut planes: Row, offsets: Vec<i64>) -> Row {
    for (h, offset) in planes.iter_mut().zip(offsets) {
        h.offset = offset;
    }
    planes
}

// A parameter with one value over the whole domain is a constant of the search. As an unknown,
// it adds a column and its multipliers to every link of a dense solve.
fn fixed_parameters(domain: &Set) -> Result<Values> {
    let mut fixed = Values::new();
    'parameter: for &x in domain.parameters() {
        let mut known = None;
        for (_, f) in domain.space_views() {
            let Some(bounds) = f.image_bounds(&Affine::parameter(x))? else { continue };
            let (Some(lo), Some(hi)) = (bounds.min, bounds.max) else { continue 'parameter };
            if lo != hi || *known.get_or_insert_with(|| lo.clone()) != lo {
                continue 'parameter;
            }
        }
        if let Some(value) = known {
            fixed.insert(x, value);
        }
    }
    Ok(fixed)
}

/// Which rows a solve looks for.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Rows {
    /// Rows that no required pair crosses backwards, in permutable bands.
    Pluto,
    /// Rows that carry as many required pieces as possible.
    Feautrier,
}

/// Search for rows and check them against the original rules. The check is not part of the
/// recorded search.
pub(super) fn synthesize(problem: &Problem, options: &Pluto, scheduler: Rows) -> Result<Schedule> {
    if options.goals.weighted() {
        return Err(invalid("only a shared clock accepts weights"));
    }
    let Solved { rows, starts, ranks } = solve(problem, options, scheduler == Rows::Feautrier)?;
    explain::transition(None, Next::Done);
    let bands = rows::bands(&starts, rows.len())?;
    rows::checked(problem.clone(), &rows, bands, &ranks)
}

fn solve(problem: &Problem, options: &Pluto, feautrier: bool) -> Result<Solved> {
    let (domain, ids) = (problem.domain(), &problem.0.ids);
    let goals::Resolved { objectives, priority } =
        options.goals.resolve(domain, problem.rules())?;
    let table = Arc::new(Table::default());
    let mut links = Vec::new();
    let fixed = fixed_parameters(domain)?;
    let custom = options.goals.explicit();
    for (index, (kind, rule, weight)) in objectives.into_iter().enumerate() {
        let soft = kind != Kind::Before;
        if feautrier && soft && !custom {
            continue;
        }
        let goal = (custom && soft).then_some(weight);
        for PairView { source: a, target: b, points } in rule.search_pairs().pair_views() {
            let f = crate::algebra::bind_known(points, &fixed);
            let edge = |pairs: Formula| Link {
                rule: index,
                origin: [rule.name(), a.name(), b.name()],
                goal,
                kind,
                a: ids[&a.name()],
                b: ids[&b.name()],
                pairs: table.share(pairs),
            };
            if feautrier && !soft && f.clauses().len() != 1 {
                links.extend(f.clauses().iter().map(|r| edge(Formula::all(r.clone()))));
            } else {
                links.push(edge(f));
            }
        }
    }
    let refined = options.maximize_band_depth || !priority.is_empty();
    let mut hard: Vec<Link> = if refined { required(&links).cloned().collect() } else { vec![] };
    let mut out = build(domain, links, options, feautrier)?;
    explain::rows(out.rows.len());
    if !out.rows.iter().all(|row| options.accepts(row)) {
        return Err(stalled(
            "a candidate row exceeds the configured coefficient or offset bounds",
            &[],
        ));
    }
    if options.maximize_band_depth {
        out.deepen(&hard)?;
    }
    if !priority.is_empty() {
        restrict(&mut hard, &out.rows)?;
        out = out.ranked(ids.len(), &hard, &priority)?;
    }
    Ok(out)
}

impl Solved {
    /// Order the statements that tie on every row by `priority`, then by position.
    fn ranked(mut self, count: usize, links: &[Link], priority: &[usize]) -> Result<Self> {
        explain::rows(self.rows.len());
        let ties: Vec<_> = required(links).map(|e| (e.a, e.b)).collect();
        let order = goals::ranks(count, &ties, priority).ok_or_else(|| {
            let reason = if priority.is_empty() {
                "no statement order separates the remaining ties"
            } else {
                "no priority order separates the remaining ties"
            };
            stalled(reason, links)
        })?;
        self.ranks = vec![0; count];
        for (rank, s) in order.into_iter().enumerate() {
            self.ranks[s] = rank;
        }
        Ok(self)
    }

    fn deepen(&mut self, required: &[Link]) -> Result<()> {
        let mut active = required.to_vec();
        self.starts.clear();
        let mut start = 0;
        for (i, row) in self.rows.iter().enumerate() {
            for e in &active {
                let gap = row[e.a].gap(&row[e.b]);
                if e.pairs.image_bounds(&gap)?.is_some_and(|b| b.min.is_none_or(|v| v < Int::ZERO))
                {
                    restrict(&mut active, &self.rows[start..i])?;
                    start = i;
                    break;
                }
            }
            if start == i {
                self.starts.push(i);
            }
        }
        Ok(())
    }
}

/// One affine solve. Every row producer and every fallback spends the same trial budget.
struct Solver<'a> {
    opts: &'a Pluto,
    budget: usize,
    carry: bool,
    merge: bool,
    // Only a failure under a projection or optional placement can change on retry.
    retry: bool,
    // The dense model may already have been tried on the links of the component search.
    dense_failure: Option<Error>,
}

#[derive(Clone, Copy)]
enum Start {
    Separate,
    Automatic,
    Fallback,
}

impl Start {
    fn route(self) -> &'static str {
        match self {
            Self::Separate => "scalar",
            Self::Automatic | Self::Fallback => "directions",
        }
    }
}

// Estimate the size of the coefficient search before allocating a dense dictionary.
fn small(dims: &[usize], links: &[Link]) -> bool {
    const DENSE_LIMIT: usize = 48;
    dims.iter().map(|d| d + 1).sum::<usize>() + links.len() <= DENSE_LIMIT
}

fn recoverable(error: &Error) -> bool {
    matches!(error, Error::Stalled) || error.hit_cap(crate::linear::PIVOT_CAPS)
}

// Every producer must precede every consumer, across the whole domain.
// A partial product (including a pointwise pipeline) is no reason to cut.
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

// Explicit fusion selects one route. Joint solves the dense model and Separate
// starts the component search. Automatic fusion tries the unit row on a large
// problem and the dense model on a small one unless a phase cut is mandatory.
// A dense workspace limit, or a
// recoverable dense failure under default Pluto goals, continues with components
// and keeps the dense error for a stall on the same links.
fn build(domain: &Set, mut links: Vec<Link>, opts: &Pluto, carry: bool) -> Result<Solved> {
    let dims = &domain.spaces().map(Space::arity).collect::<Vec<_>>();
    let budget = opts.budget;
    if budget == 0 {
        return Err(Error::Limit(LimitReason::AffineRows));
    }
    let mut solver = Solver { opts, budget, carry, merge: true, retry: false, dense_failure: None };
    let custom = opts.goals.explicit();
    let start = match opts.fusion {
        Fusion::Separate => Start::Separate,
        Fusion::Auto if !small(dims, &links) => {
            if !carry {
                explain::route("directions");
                if let Some(row) = unit(dims, &links, opts)? {
                    restrict(&mut links, std::slice::from_ref(&row))?;
                    let out = Solved { starts: vec![0], rows: vec![row], ..Solved::default() };
                    return out.ranked(dims.len(), &links, &[]);
                }
            }
            Start::Automatic
        }
        Fusion::Auto
            if !carry
                && !custom
                && !opts.goals.weighted()
                && opts.max_offset > 0
                && barrier(domain, &links)? =>
        {
            Start::Separate
        }
        Fusion::Auto => {
            explain::route("model");
            match solver.local(dims, links.clone()) {
                Err(error)
                    if !links.is_empty()
                        && (matches!(error, Error::Limit(LimitReason::Workspace { .. }))
                            || (!custom && !carry && recoverable(&error))) =>
                {
                    solver.dense_failure = Some(error);
                    Start::Fallback
                }
                result => return result,
            }
        }
        Fusion::Joint => {
            explain::route("model");
            return solver.local(dims, links);
        }
    };
    if let Some(error) = &solver.dense_failure {
        explain::transition(Some(error), Next::Route(start.route(), true));
    } else {
        explain::route(start.route());
    }
    let before = links.len();
    restrict(&mut links, &[])?;
    solver.dense_failure = solver.dense_failure.filter(|_| !custom && before == links.len());
    if custom { solver.weighted(dims, links, start) } else { solver.run(dims, links, start) }
}

impl Solver<'_> {
    fn trial(&mut self) -> Result<()> {
        let left = self.budget.checked_sub(1);
        self.budget = left.ok_or(Error::Limit(LimitReason::ComponentDirections))?;
        runtime::charge(Work::Direction)
    }

    fn run(&mut self, dims: &[usize], links: Vec<Link>, start: Start) -> Result<Solved> {
        match self.solve(dims, links.clone(), start) {
            Err(error) if self.retry && recoverable(&error) => {
                explain::transition(Some(&error), Next::Route(start.route(), false));
                if self.budget == 0 {
                    return Err(Error::Limit(LimitReason::AffineRows));
                }
                self.merge = false;
                self.solve(dims, links, start)
            }
            result => result,
        }
    }

    fn after_sparse(
        &mut self,
        result: Result<Solved>,
        dims: &[usize],
        links: Vec<Link>,
        depth: usize,
    ) -> Result<Solved> {
        if !matches!(result, Err(Error::Stalled)) || !small(dims, &links) {
            return result;
        }
        // A filtered or smaller problem can have a different dense solution.
        if depth == 0
            && let Some(error) = &self.dense_failure
        {
            if let Error::Limit(reason) = error {
                explain::transition(Some(&Error::Stalled), Next::Done);
                return Err(Error::Limit(*reason));
            }
            return result;
        }
        explain::transition(Some(&Error::Stalled), Next::Route("model", self.merge));
        let solved = self.local(dims, links)?;
        self.retry = false;
        explain::transition(None, Next::Route("directions", self.merge));
        Ok(solved)
    }

    /// Solve all links together with dense rows. Without links, each iterator is a row.
    fn local(&mut self, dims: &[usize], mut links: Vec<Link>) -> Result<Solved> {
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
                    return Err(Error::Limit(LimitReason::AffineRows));
                }
                if out.rows.is_empty()
                    && let Some(row) = unit(dims, links, self.opts)?
                {
                    break row;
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
}
