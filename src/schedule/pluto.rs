//! Affine scheduling over the dual cones of the scoped relations.
mod axes;
mod cluster;
mod coefficients;
mod groups;
mod links;
mod route;
mod rows;
mod sinks;
mod weighted;
use super::{
    Goals, Kind, Problem, Schedule,
    explain::{self, Next},
    goals,
    search::Graph,
};
use crate::algebra::{PairView, Side, Sign, where_signs};
use crate::name::Var;
use crate::solver::{Bounds, Formula};
use crate::{Affine, Error, Int, Result, Set, Values, invalid};
use links::{Link, Table, distances, required, restrict};
use std::sync::Arc;

/// How to handle strongly connected components of the required order.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Fusion {
    /// Start with one coefficient model on a small problem and with components on a large one.
    /// A model that stalls, or that reaches a cap of its own or the workspace limit, gives way
    /// to components under the same request.
    #[default]
    Auto,
    /// Keep a single coefficient model within the solver workspace allowance.
    Joint,
    /// Carry dependencies between components on a scalar outer row.
    Separate,
}

/// Per-solve settings for Pluto and Feautrier.
#[derive(Clone, Debug, PartialEq, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Pluto {
    /// Override the default objectives for named soft rules.
    pub goals: Goals,
    pub fusion: Fusion,
    /// Absolute bound on each iterator and parameter coefficient.
    #[serde(deserialize_with = "Option::deserialize")]
    pub max_coefficient: Option<u32>,
    /// Allow parameters in timestamps. Domain parameters remain symbolic.
    pub parametric: bool,
    pub max_offset: u32,
    /// Rank and preference branches and sparse axis trials, across all rows and attempts. It
    /// also bounds the integer search of a coefficient model, by a fixed amount per unit.
    pub budget: usize,
}

impl Default for Pluto {
    fn default() -> Self {
        Self {
            goals: Goals::new(),
            fusion: Fusion::Auto,
            max_coefficient: None,
            parametric: true,
            max_offset: u32::MAX,
            budget: 100_000,
        }
    }
}

impl Pluto {
    /// Whether every plane of a row stays within the configured bounds.
    fn accepts(&self, row: &[Hyperplane]) -> bool {
        row.iter().all(|h| {
            (0..=i64::from(self.max_offset)).contains(&h.offset)
                && (self.parametric || h.parameters.is_empty())
                && self.max_coefficient.is_none_or(|k| {
                    h.coefficients.iter().all(|a| a.unsigned_abs() <= u64::from(k))
                        && h.parameters.values().all(|v| num_traits::Signed::abs(v) <= Int::from(k))
                })
        })
    }

    /// Whether the bounds force every iterator coefficient to zero.
    fn scalar_only(&self) -> bool {
        self.max_coefficient == Some(0)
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

fn stalled(reason: &'static str, links: &[Link]) -> Error {
    let open = required(links).filter(|e| !e.pairs.clauses().is_empty());
    explain::stalled(reason, open.map(|e| e.origin))
}

/// The largest iterator count of a statement.
fn width(dims: &[usize]) -> usize {
    dims.iter().copied().max().unwrap_or(0)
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
    for (index, (kind, rule, cost)) in objectives.into_iter().enumerate() {
        let soft = kind != Kind::Before;
        if feautrier && soft && !options.goals.explicit() {
            continue;
        }
        for PairView { source: a, target: b, points } in rule.search_pairs().pair_views() {
            let f = crate::algebra::bind_known(points, &fixed);
            let edge = |pairs: Formula| Link {
                rule: index,
                origin: [rule.name(), a.name(), b.name()],
                kind,
                cost,
                named: options.goals.explicit(),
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
    let mut hard: Vec<Link> =
        if priority.is_empty() { vec![] } else { required(&links).cloned().collect() };
    let mut out = route::solve(domain, links, options, feautrier)?;
    explain::rows(out.rows.len());
    if !out.rows.iter().all(|row| options.accepts(row)) {
        return Err(stalled(
            "a candidate row exceeds the configured coefficient or offset bounds",
            &[],
        ));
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
}
