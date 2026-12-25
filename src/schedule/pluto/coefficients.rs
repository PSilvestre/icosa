//! Affine Farkas constraints from integral generators, refined with
//! counterexamples when the rational relaxation has fractional vertices.
use super::{
    Fusion, Hyperplane, Kind, Link, Pluto, Row, Solver,
    groups::{self, Group},
    required, width,
};
use crate::{
    Affine, Error, Int, LimitReason, Matrix, Name, Optimum, Rational, Result, Simplex,
    algebra::{Side, Sign},
    matrix::{dot, negate},
    name::{Assignment, Var},
    runtime::Workspace,
    solver::{Atom, Formula},
};
use num_traits::{One, Signed, Zero};
use std::collections::{BTreeMap, BTreeSet, btree_map::Entry};

type Form = Vec<Int>;
// Each distinct constraint owns its reservation. Duplicate rows release theirs.
type Constraints = BTreeMap<Form, Workspace>;
type Alternative = (Form, Workspace);

fn zeros(width: usize) -> Result<Form> {
    let mut row = Form::new();
    row.try_reserve_exact(width).map_err(|_| Error::ALLOCATION)?;
    row.resize(width, Int::zero());
    Ok(row)
}

/// One row of the lexicographic objective, most significant first.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Tier {
    /// Feautrier's count of carried pieces, negated for minimization.
    Carried,
    /// The proximity and alignment costs at one goal priority. The shared
    /// proximity bound of the default goals has priority zero.
    Goal(u32, Cost),
    /// Absolute iterator coefficients.
    Norm,
    /// Absolute parameter coefficients and offsets.
    Shift,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Cost {
    /// Weight of the proximity rules that drop their bound.
    Dropped,
    /// Growth coefficients of the remaining bounds.
    Growth,
    /// Their constant terms and the weight of each missed alignment.
    Distance,
}

#[derive(Clone, Copy, Default)]
struct Columns {
    offset: usize,
    slope: usize,
}

/// Assign offsets from sources to sinks and pivot on consumer slopes first.
/// Keep statement IDs for links and the reconstructed row.
fn columns(
    dims: &[usize],
    links: &[Link],
    mut slopes: impl FnMut(usize) -> Result<usize>,
) -> Result<Vec<Columns>> {
    if !required(links).any(|e| e.a != e.b) {
        return dims
            .iter()
            .enumerate()
            .map(|(offset, &d)| Ok(Columns { offset, slope: slopes(d)? }))
            .collect();
    }
    let ids = groups::components(dims.len(), links, false);
    let mut order = (0..dims.len()).collect::<Vec<_>>();
    order.sort_unstable_by_key(|&s| (ids[s], s));
    let mut columns = vec![Columns::default(); dims.len()];
    for (offset, &s) in order.iter().enumerate() {
        columns[s].offset = offset;
    }
    for group in order.chunk_by(|&a, &b| ids[a] == ids[b]).rev() {
        for &s in group {
            columns[s].slope = slopes(dims[s])?;
        }
    }
    Ok(columns)
}

/// The dense model of one row. A constraint `r` holds at `x` if `r . (x, 1) >= 0`. Its product
/// with `x` alone leaves out the constant.
struct Model {
    params: Vec<Name>,
    size: usize,
    /// The common origin of the offsets. The columns before it
    /// store signed differences from it. Bounds and costs apply to the reconstructed offsets.
    origin: usize,
    columns: Vec<Columns>,
    /// The end of the slopes. The first carried indicator or the shared proximity bound follows.
    extra: usize,
    /// The switch of each named rule, across all pairs. It permits missing an
    /// alignment or dropping a proximity bound that has no finite affine
    /// envelope. The bound follows its switch.
    switches: BTreeMap<usize, usize>,
    /// Constraints that hold while their switch is zero.
    conditional: BTreeMap<usize, Constraints>,
    hard: Constraints,
    align: Constraints,
    near: Constraints,
    rank: Vec<Vec<Alternative>>,
    tiers: BTreeMap<Tier, Form>,
    /// The priced tiers in order, once every constraint is known.
    objectives: Vec<Form>,
    workspace: Workspace,
}

impl Model {
    fn new(dims: &[usize], links: &[Link], carry: bool) -> Result<Self> {
        let params: Vec<Name> = links
            .iter()
            .flat_map(|e| e.pairs.variables())
            .filter_map(|x| if let Var::Parameter(name) = x { Some(name) } else { None })
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect();
        let named: Vec<_> = links
            .chunk_by(|a, b| a.rule == b.rule)
            .filter_map(|rule| Some((&rule[0], rule[0].goal?)))
            .collect();
        let mut size = 0usize;
        let mut take = |columns: usize| -> Result<usize> {
            let start = size;
            size = start.checked_add(columns).ok_or(Error::ALLOCATION)?;
            Ok(start)
        };
        // Relative offsets come first.
        take(dims.len())?;
        let origin = dims.len().saturating_sub(1);
        let columns =
            columns(dims, links, |d| take(d.saturating_add(params.len()).saturating_mul(2)))?;
        let bound = params.len() + 1;
        let extra = take(if carry {
            required(links).count()
        } else if named.is_empty() {
            bound
        } else {
            0
        })?;
        let mut switches = BTreeMap::new();
        for (e, _) in &named {
            switches.insert(e.rule, take(if e.kind == Kind::Near { 1 + bound } else { 1 })?);
        }
        // Each reconstructed offset needs two inequalities except a nonnegative origin.
        let cells = size
            .checked_add(origin)
            .and_then(|n| n.checked_add(1))
            .and_then(|n| n.checked_mul(dims.len() + origin))
            .ok_or(Error::ALLOCATION)?;
        let mut workspace = Workspace::for_model(cells)?;
        // Reserve three tiers for each priority, and four for the carried count
        // or shared bound, the norm and the shift. Finishing releases the unpriced ones.
        let priorities: BTreeSet<_> = named.iter().map(|&(_, (priority, _))| priority).collect();
        let tiers = 3 * priorities.len() + 4;
        workspace.resize(size.checked_mul(tiers).ok_or(Error::ALLOCATION)?)?;
        let mut model = Self {
            params,
            size,
            origin,
            columns,
            extra,
            switches,
            conditional: BTreeMap::new(),
            hard: Constraints::new(),
            align: Constraints::new(),
            near: Constraints::new(),
            rank: (0..dims.len()).map(|_| Vec::new()).collect(),
            tiers: BTreeMap::new(),
            objectives: vec![],
            workspace,
        };
        if !carry && named.is_empty() {
            model.envelope(extra, 0, 1)?;
        }
        for (e, (priority, weight)) in named {
            model.price(e, priority, weight)?;
        }
        Ok(model)
    }

    fn tier(&mut self, tier: Tier) -> Result<&mut Form> {
        Ok(match self.tiers.entry(tier) {
            Entry::Vacant(slot) => slot.insert(zeros(self.size)?),
            Entry::Occupied(slot) => slot.into_mut(),
        })
    }

    fn price(&mut self, e: &Link, priority: u32, weight: u32) -> Result<()> {
        let switch = self.switches[&e.rule];
        self.cap([switch], 1)?;
        if e.kind == Kind::Align {
            self.tier(Tier::Goal(priority, Cost::Distance))?[switch] = weight.into();
            return Ok(());
        }
        self.tier(Tier::Goal(priority, Cost::Dropped))?[switch] = weight.into();
        self.envelope(switch + 1, priority, weight)
    }

    // A bound stores one growth coefficient per parameter, then its constant.
    fn envelope(&mut self, start: usize, priority: u32, weight: u32) -> Result<()> {
        let end = start + self.params.len();
        self.tier(Tier::Goal(priority, Cost::Growth))?[start..end].fill(weight.into());
        self.tier(Tier::Goal(priority, Cost::Distance))?[end] = weight.into();
        Ok(())
    }

    fn blank(&self) -> Result<(Form, Workspace)> {
        let mut space = self.workspace.fork();
        space.resize(self.size + 1)?;
        Ok((zeros(self.size + 1)?, space))
    }

    fn require(
        &mut self,
        terms: impl IntoIterator<Item = (usize, i64)>,
        constant: u32,
    ) -> Result<()> {
        let (mut row, lease) = self.blank()?;
        for (i, coefficient) in terms {
            row[i] = coefficient.into();
        }
        row[self.size] = constant.into();
        self.hard.insert(row, lease);
        Ok(())
    }

    fn cap(&mut self, columns: impl IntoIterator<Item = usize>, max: u32) -> Result<()> {
        self.require(columns.into_iter().map(|i| (i, -1)), max)
    }

    fn offset_columns(&self, id: usize) -> impl Iterator<Item = usize> + Clone + use<> {
        let column = self.columns[id].offset;
        std::iter::once(self.origin).chain((column != self.origin).then_some(column))
    }

    // A slope is p - n for nonnegative integers p, n. Its minimum cost
    // p + n is |p - n|. Only the difference enters gaps and rank tests.
    fn slope(&self, id: usize, k: usize) -> [usize; 2] {
        let p = self.columns[id].slope + 2 * k;
        [p, p + 1]
    }

    /// Bound and price the plane of one statement.
    fn statement(&mut self, id: usize, dim: usize, opts: &Pluto) -> Result<()> {
        let offset = self.offset_columns(id);
        self.cap(offset.clone(), opts.max_offset)?;
        if self.columns[id].offset != self.origin {
            self.require(offset.clone().map(|i| (i, 1)), 0)?;
        }
        for i in offset {
            self.tier(Tier::Shift)?[i] += 1;
        }
        let start = self.columns[id].slope;
        let iterators = start..start + 2 * dim;
        let parameters = iterators.end..iterators.end + 2 * self.params.len();
        if opts.max_norm != u32::MAX {
            self.cap(iterators.clone(), opts.max_norm)?;
        }
        for k in 0..dim + self.params.len() {
            let fixed = k >= dim && !opts.parametric;
            let limit = if fixed { Some(0) } else { opts.max_coefficient };
            if let Some(limit) = limit {
                self.cap(self.slope(id, k), limit)?;
            }
        }
        self.tier(Tier::Norm)?[iterators].fill(Int::one());
        self.tier(Tier::Shift)?[parameters].fill(Int::one());
        Ok(())
    }

    fn require_independence(
        &mut self,
        id: usize,
        dim: usize,
        rows: &[Row],
        height: usize,
    ) -> Result<()> {
        // Kernel construction holds the old rows, transposes, Hermite basis and transforms.
        let mut scratch = self.workspace.fork();
        let cells = rows
            .len()
            .checked_add(dim)
            .and_then(|n| n.checked_mul(dim))
            .and_then(|n| n.checked_mul(3))
            .ok_or(Error::ALLOCATION)?;
        scratch.resize(cells)?;
        let mut prev = Matrix::zeros(0, dim);
        for row in rows {
            prev.push_row(row[id].coefficients.iter().map(|&a| a.into()));
        }
        let kernel = prev.kernel()?.transpose();
        drop(prev);
        let open = kernel.shape().0;
        scratch.resize(open * dim)?;
        if open == 0 {
            for k in 0..dim {
                self.cap(self.slope(id, k), 0)?;
            }
            return Ok(());
        }
        // A statement with fewer open loops than rows left can stay constant in this row.
        // A direction that it does not need can skew the loops of the statements around it.
        if rows.len() + open < height {
            return Ok(());
        }
        // The triangle inequality gives a necessary cut for any independent
        // integer row. The signed alternatives still exclude cancellation.
        let mut alternatives = Vec::new();
        let (mut cut, space) = self.blank()?;
        for direction in kernel.rows() {
            for sign in [1, -1] {
                let (mut row, lease) = self.blank()?;
                for (i, coefficient) in direction.iter().enumerate() {
                    let [p, n] = self.slope(id, i);
                    row[p] = coefficient * sign;
                    row[n] = -&row[p];
                    if row[p] > cut[p] {
                        cut[p] = row[p].clone();
                        cut[n] = row[p].clone();
                    }
                }
                row[self.size] = -Int::one();
                alternatives.push((row, lease));
            }
        }
        cut[self.size] = -Int::one();
        // Branch on missing directions in the same order as the offset columns.
        self.rank[self.columns[id].offset] = alternatives;
        self.hard.insert(cut, space);
        Ok(())
    }

    fn variables(&self, dims: &[usize], e: &Link) -> Vec<Var> {
        Side::Input
            .vars(dims[e.a])
            .chain(Side::Output.vars(dims[e.b]))
            .chain(self.params.iter().map(|&x| Var::Parameter(x)))
            .collect()
    }

    fn dependence(
        &mut self,
        dims: &[usize],
        e: &Link,
        indicator: Option<usize>,
        g: &[Int],
    ) -> Result<()> {
        let bound = self.distance_bound(e);
        let (mut gap, space) = self.blank()?;
        let (input, rest) = g.split_at(dims[e.a]);
        let (output, common) = rest.split_at(dims[e.b]);
        let (constant, parameters) = common.split_last().unwrap();
        for (id, coords, sign) in [(e.a, input, -1), (e.b, output, 1)] {
            for (k, value) in coords.iter().chain(parameters).enumerate() {
                let [positive, negative] = self.slope(id, k);
                let delta = value * sign;
                gap[positive] += &delta;
                gap[negative] -= delta;
            }
            gap[self.columns[id].offset] += constant * sign;
        }
        // The common origin cancels in every timestamp difference.
        gap[self.origin] = Int::zero();
        if let Some(i) = indicator {
            gap[i] -= constant;
        }
        if e.kind == Kind::Before {
            self.hard.insert(gap, space);
            return Ok(());
        }
        let (mut opposite, other) = self.blank()?;
        for (x, y) in opposite.iter_mut().zip(&gap) {
            *x = -y;
        }
        let rows = match self.switches.get(&e.rule) {
            Some(&switch) => self.conditional.entry(switch).or_default(),
            None if e.kind == Kind::Align => &mut self.align,
            None => &mut self.near,
        };
        for (mut row, lease) in [(gap, space), (opposite, other)] {
            if e.kind == Kind::Near {
                row[bound..bound + common.len()].clone_from_slice(common);
            }
            rows.insert(row, lease);
        }
        Ok(())
    }

    fn distance_bound(&self, e: &Link) -> usize {
        self.switches.get(&e.rule).map_or(self.extra, |switch| switch + 1)
    }

    /// A related pair on which `row` breaks the constraint that `point` must meet for `e`.
    fn violation(
        &self,
        e: &Link,
        indicator: Option<usize>,
        row: &[Hyperplane],
        point: &[Int],
    ) -> Result<Option<Assignment>> {
        if self.switches.get(&e.rule).is_some_and(|&switch| !point[switch].is_zero()) {
            return Ok(None);
        }
        let gap = row[e.a].gap(&row[e.b]);
        let valid = match e.kind {
            Kind::Before => {
                let minimum = indicator.map_or_else(Int::zero, |i| point[i].clone());
                Formula::all([Atom::ge(gap - Affine::constant(minimum))])
            }
            Kind::Align => Sign::Zero.predicate(gap),
            Kind::Near => {
                let bound = self.distance_bound(e);
                let growth = self.params.iter().map(|&x| Var::Parameter(x));
                let limit = Affine::from_coefficients(
                    point[bound + self.params.len()].clone(),
                    growth.zip(point[bound..].iter().cloned()),
                );
                Formula::all([Atom::ge(limit.clone() - gap.clone()), Atom::ge(limit + gap)])
            }
        };
        e.pairs.minus(&valid)?.sample()
    }

    /// Constrain the row on every link. Return those that a certificate does not settle, with
    /// their carried indicators.
    fn connect<'l>(
        &mut self,
        dims: &[usize],
        links: &'l [Link],
        carry: bool,
    ) -> Result<Vec<(&'l Link, Option<usize>)>> {
        let mut pending = Vec::new();
        let mut indicators = self.extra..self.size;
        for e in links {
            let carried = carry && e.kind == Kind::Before;
            let indicator = if carried { indicators.next() } else { None };
            if let Some(i) = indicator {
                self.cap([i], 1)?;
                self.tier(Tier::Carried)?[i] = -Int::one();
            }
            let certificate = e.pairs.certificate(&self.variables(dims, e))?;
            for g in &certificate.generators {
                self.dependence(dims, e, indicator, g)?;
            }
            if certificate.incomplete {
                pending.push((e, indicator));
            }
        }
        Ok(pending)
    }

    fn finish_objectives(&mut self) -> Result<()> {
        self.rank.retain(|choices| !choices.is_empty());
        let tiers = std::mem::take(&mut self.tiers).into_values();
        self.objectives = tiers.filter(|row| row.iter().any(|x| !x.is_zero())).collect();
        self.workspace.resize(self.objectives.len() * self.size)
    }

    /// The best point, and whether it meets the alignments and the proximity bounds. Only a
    /// relaxed search can drop them.
    fn optimize(&self, budget: &mut usize, relax: bool) -> Result<Option<(Form, bool, bool)>> {
        let choices = |preferred: &Constraints| -> &'static [bool] {
            if relax && !preferred.is_empty() { &[true, false] } else { &[true] }
        };
        for &align in choices(&self.align) {
            for &near in choices(&self.near) {
                let mut program = Simplex::with_workspace(
                    self.size,
                    self.origin,
                    self.columns.len()..self.extra,
                    self.workspace.fork(),
                )?;
                let rows = self
                    .hard
                    .keys()
                    .chain(self.align.keys().take_while(|_| align))
                    .chain(self.near.keys().take_while(|_| near));
                for row in rows {
                    program.constrain(row)?;
                }
                if let Some(point) = self.search(program, budget)? {
                    return Ok(Some((point, align, near)));
                }
            }
        }
        Ok(None)
    }

    // An independent integer row has a signed kernel product of at least one.
    fn missing_rank(&self, point: &[Rational]) -> Option<&[Alternative]> {
        let misses = |(row, _): &Alternative| {
            row.iter()
                .zip(point)
                .filter(|(a, _)| !a.is_zero())
                .map(|(a, x)| x * a)
                .sum::<Rational>()
                < Rational::one()
        };
        self.rank.iter().find(|r| r.iter().all(misses)).map(Vec::as_slice)
    }

    fn split_rank(
        &self,
        mut node: Simplex,
        choices: &[Alternative],
        stack: &mut Vec<Simplex>,
        cost: Option<&[Int]>,
    ) -> Result<()> {
        let cost = cost.filter(|_| choices.len() > 2);
        let mut branches = Vec::with_capacity(choices.len());
        for (row, _) in choices.iter().rev() {
            let mut branch = node.try_clone()?;
            branch.constrain(row)?;
            let bound = match cost.map(|cost| branch.maximize(cost)).transpose()? {
                Some(Optimum::Finite { value, .. }) => Some(value),
                _ => None,
            };
            branches.push((bound, branch));
            // Disjoint branches avoid visiting the same solution twice.
            let mut complement = negate(row);
            complement[self.size] -= 1;
            node.constrain(&complement)?;
        }
        // Maximize negated cost. Pop the smallest relaxed cost first,
        // keeping the original direction order on ties and without a cost.
        branches.sort_by(|a, b| a.0.cmp(&b.0));
        stack.extend(branches.into_iter().map(|(_, branch)| branch));
        Ok(())
    }

    fn search(&self, lp: Simplex, budget: &mut usize) -> Result<Option<Form>> {
        let mut best: Option<(Form, Form)> = None;
        let mut stack = vec![lp];
        // Unpriced tiers are gone, so the first row is the leading cost of this model.
        let cost = self.objectives.first().filter(|_| !self.rank.is_empty());
        let cost = cost.map(|row| negate(row));
        while let Some(mut node) = stack.pop() {
            *budget = budget.checked_sub(1).ok_or(Error::Limit(LimitReason::AffineRankBranches))?;
            crate::runtime::charge(crate::Work::AffineNode)?;
            if let Some((score, _)) = &best
                && !self.improves(&node, score)?
            {
                continue;
            }
            let priority = cost.as_deref().filter(|_| best.is_none());
            // An integral leading cost can still hide fractional coefficients.
            // Resolve missing rank before fitting the remaining integer objectives.
            if let Some(first) = &cost {
                match node.maximize(first)? {
                    Optimum::Empty => continue,
                    Optimum::Unbounded => {}
                    Optimum::Finite { value, point } => {
                        if (!value.is_integer()
                            || point[..self.extra].iter().any(|v| !v.is_integer()))
                            && let Some(choices) = self.missing_rank(&point)
                        {
                            self.split_rank(node, choices, &mut stack, priority)?;
                            continue;
                        }
                    }
                }
            }
            // Branches can reuse the relaxed basis. Only the integer solve
            // fixes objective values that may exclude a later branch.
            let Some(point) = node.try_clone()?.lex_min(&self.objectives)? else { continue };
            let score: Form = self.objectives.iter().map(|row| dot(row, &point)).collect();
            if best.as_ref().is_some_and(|(s, _)| s <= &score) {
                continue;
            }
            let conditional = self.conditional.iter().find(|(i, rows)| {
                point[**i].is_zero() && rows.keys().any(|r| dot(r, &point).is_negative())
            });
            // Branch on the exact disjunction instead of guessing a big M
            // for unbounded parameters. Explore the protected rule first.
            if let Some((&switch, rows)) = conditional {
                let mut missed = node.try_clone()?;
                let (mut miss, _lease) = self.blank()?;
                miss[switch] = Int::one();
                miss[self.size] = -Int::one();
                missed.constrain(&miss)?;
                stack.push(missed);
                // Make the two branches disjoint.
                miss[self.size] = Int::zero();
                miss[switch] = -Int::one();
                node.constrain(&miss)?;
                for row in rows.keys() {
                    node.constrain(row)?;
                }
                stack.push(node);
            } else if let Some(choices) = self
                .rank
                .iter()
                .find(|choices| choices.iter().all(|(row, _)| dot(row, &point).is_zero()))
            {
                self.split_rank(node, choices, &mut stack, priority)?;
            } else {
                best = Some((score, point));
            }
        }
        Ok(best.map(|(_, p)| p))
    }

    // Whether the rational relaxation of `node` admits a leaf with a better score than `best`.
    fn improves(&self, node: &Simplex, best: &Form) -> Result<bool> {
        let mut bound = node.try_clone()?;
        for (objective, value) in self.objectives.iter().zip(best) {
            let mut row = negate(objective);
            let least = match bound.maximize(&row)? {
                Optimum::Empty => return Ok(false),
                Optimum::Unbounded => return Ok(true),
                Optimum::Finite { value, .. } => (-value).ceil().to_integer(),
            };
            if &least != value {
                return Ok(&least < value);
            }
            row.push(value.clone());
            bound.constrain(&row)?;
        }
        Ok(false)
    }

    fn extract(&self, dims: &[usize], point: &[Int]) -> Result<Row> {
        let small = |x: &Int| {
            i64::try_from(x).map_err(|_| Error::Limit(LimitReason::ScheduleCoefficientWidth))
        };
        let mut row = Row::with_capacity(dims.len());
        for (id, &d) in dims.iter().enumerate() {
            let slope = |k| {
                let [p, n] = self.slope(id, k);
                &point[p] - &point[n]
            };
            let coefficients = (0..d).map(|k| small(&slope(k))).collect::<Result<Vec<_>>>()?;
            let parameters = self
                .params
                .iter()
                .copied()
                .zip((d..).map(slope))
                .filter(|(_, c)| !c.is_zero())
                .collect();
            let columns = self.offset_columns(id);
            let offset = small(&columns.map(|i| &point[i]).sum())?;
            row.push(Hyperplane { coefficients, offset, parameters });
        }
        Ok(row)
    }
}

impl Solver<'_> {
    /// The next dense row. It extends the band `rows`, or carries the most required pieces.
    pub(super) fn next_row(
        &mut self,
        dims: &[usize],
        links: &[Link],
        rows: &[Row],
    ) -> Result<Option<Row>> {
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

    /// Fit one dense row. In a band of `height` rows it must be independent of `rows`, but a
    /// carrying row can repeat a direction. Unless `relax` is set, the row must meet every
    /// alignment and the shared proximity bound.
    fn fit(
        &mut self,
        dims: &[usize],
        links: &[Link],
        rows: &[Row],
        height: usize,
        relax: bool,
    ) -> Result<Option<Row>> {
        let mut m = Model::new(dims, links, self.carry)?;
        for (id, &dim) in dims.iter().enumerate() {
            m.statement(id, dim, self.opts)?;
            if !self.carry {
                m.require_independence(id, dim, rows, height)?;
            }
        }
        let pending = m.connect(dims, links, self.carry)?;
        m.finish_objectives()?;
        // Each counterexample rules out the current coefficients. Search and
        // retries share the caller's budget, even when preferences are relaxed.
        while let Some((point, align, near)) = m.optimize(&mut self.budget, relax)? {
            let row = m.extract(dims, &point)?;
            let mut refined = false;
            for &(e, indicator) in &pending {
                if (e.kind == Kind::Align && !align) || (e.kind == Kind::Near && !near) {
                    continue;
                }
                if let Some(mut values) = m.violation(e, indicator, &row, &point)? {
                    let names = m.variables(dims, e).into_iter();
                    let mut g: Form =
                        names.map(|x| values.remove(&x).unwrap_or_default()).collect();
                    g.push(Int::one());
                    m.dependence(dims, e, indicator, &g)?;
                    crate::runtime::charge(crate::Work::Refinement)?;
                    refined = true;
                }
            }
            if !refined {
                return Ok(Some(row));
            }
        }
        Ok(None)
    }
}
