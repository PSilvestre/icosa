//! Difference constraints admit integral optima by graph relaxation.
//! Index zero anchors the additive degree of freedom.
use super::{Affine, Atom, Bounds, Clause, Formula, Test};
use crate::Int;
use crate::name::{Assignment, Var};
use num_traits::Zero;
use smallvec::SmallVec;
use std::collections::VecDeque;

#[derive(Clone, Copy)]
struct Visit {
    depth: usize,
    queued: bool,
}

pub(crate) struct Network(Vec<SmallVec<[(usize, i64); 2]>>);

impl Network {
    pub(crate) fn new(n: usize) -> Self {
        Self(vec![SmallVec::new(); n])
    }
    pub(crate) fn clear(&mut self) {
        for edges in &mut self.0 {
            edges.clear();
        }
    }
    pub(crate) fn add(&mut self, a: usize, b: usize, d: i64) {
        self.0[a].push((b, d));
    }

    // Copy each original edge once, skipping edges between shared vertices.
    fn duplicate_edges(&mut self, other: &[usize]) {
        for (i, &j) in other.iter().enumerate() {
            for k in 0..self.0[i].len() {
                let (v, d) = self.0[i][k];
                if i != j || v != other[v] {
                    self.add(j, other[v], d);
                }
            }
        }
    }

    // With no source, initialize every vertex at zero to detect positive
    // cycles anywhere. With a source, unreachable vertices stay at -∞.
    // A path has at most n edges before cycle detection. Its signed 64-bit
    // edge weights therefore accumulate exactly in a signed 128-bit word.
    fn relax(&self, source: Option<usize>) -> Option<Vec<i128>> {
        let n = self.0.len();
        let mut offsets = vec![0; n];
        let mut visits = vec![Visit { depth: 0, queued: source.is_none() }; n];
        let mut work: VecDeque<_> = if let Some(s) = source {
            offsets.fill(i128::MIN);
            offsets[s] = 0;
            visits[s].queued = true;
            VecDeque::from([s])
        } else {
            (0..n).collect()
        };
        while let Some(a) = work.pop_front() {
            visits[a].queued = false;
            for &(b, d) in &self.0[a] {
                let next = offsets[a] + i128::from(d);
                if next <= offsets[b] {
                    continue;
                }
                visits[b].depth = visits[a].depth + 1;
                if visits[b].depth >= n {
                    return None;
                }
                offsets[b] = next;
                if !visits[b].queued {
                    visits[b].queued = true;
                    work.push_back(b);
                }
            }
        }
        Some(offsets)
    }
    pub(crate) fn solve(&self) -> Option<Vec<i128>> {
        self.relax(None)
    }

    /// The vertices of one positive cycle, in order, or `None` if there is none.
    pub(crate) fn positive_cycle(&self) -> Option<Vec<usize>> {
        let n = self.0.len();
        let mut offsets = vec![0i128; n];
        let mut parent = vec![usize::MAX; n];
        let mut last = None;
        for _ in 0..n {
            last = None;
            for a in 0..n {
                for &(b, d) in &self.0[a] {
                    let next = offsets[a] + i128::from(d);
                    if next > offsets[b] {
                        offsets[b] = next;
                        parent[b] = a;
                        last = Some(b);
                    }
                }
            }
            last?;
        }
        // A vertex still improving after n rounds leads back into a cycle within n steps.
        let mut v = last?;
        for _ in 0..n {
            v = parent[v];
        }
        let mut cycle = vec![v];
        let mut u = parent[v];
        while u != v {
            cycle.push(u);
            u = parent[u];
        }
        cycle.reverse();
        Some(cycle)
    }
    fn bound(&self, a: usize, b: usize) -> Option<Int> {
        let value = self.relax(Some(a))?[b];
        (value != i128::MIN).then(|| Int::from(value))
    }
}

/// The variables of a difference graph in order. Variable `k` is vertex `k + 1`.
struct Axes(Vec<Var>);

// Decode x_b - x_a. A missing term denotes the fixed zero vertex.
fn endpoints(f: &Affine) -> Option<(Option<Var>, Option<Var>)> {
    let (mut a, mut b) = (None, None);
    for (x, c) in f.iter() {
        match i64::try_from(c) {
            Ok(1) if b.is_none() => b = Some(x),
            Ok(-1) if a.is_none() => a = Some(x),
            _ => return None,
        }
    }
    Some((a, b))
}

fn distance(Atom(f, test): &Atom) -> Option<i64> {
    if !matches!(test, Test::Equal | Test::Nonnegative) {
        return None;
    }
    i64::try_from(f.intercept()).ok()?.checked_neg()
}

/// A distance between two variables. A missing one is the fixed zero vertex.
struct Edge {
    from: Option<Var>,
    to: Option<Var>,
    distance: i64,
    equal: bool,
}

impl Edge {
    fn of(atom: &Atom) -> Option<Self> {
        let distance = distance(atom)?;
        let (from, to) = endpoints(&atom.0)?;
        Some(Self { from, to, distance, equal: atom.1 == Test::Equal })
    }
}

/// Whether the difference graph states the atom exactly.
pub(super) fn constrains(atom: &Atom) -> bool {
    Edge::of(atom).is_some()
}

impl Axes {
    /// The graph of `edges`, with a vertex also for each variable of `more`.
    fn network(edges: &[Edge], more: impl IntoIterator<Item = Var>) -> (Self, Network) {
        let ends = edges.iter().flat_map(|edge| edge.from.into_iter().chain(edge.to));
        let mut vars: Vec<Var> = ends.chain(more).collect();
        vars.sort_unstable();
        vars.dedup();
        let axes = Self(vars);
        let mut graph = Network::new(axes.0.len() + 1);
        for edge in edges {
            let (a, b) = (axes.vertex(edge.from), axes.vertex(edge.to));
            graph.add(a, b, edge.distance);
            if edge.equal {
                graph.add(b, a, -edge.distance);
            }
        }
        (axes, graph)
    }

    /// The graph of the difference constraints among `atoms`, and whether these are all atoms.
    fn relaxation<'a>(atoms: impl Iterator<Item = &'a Atom>) -> (Self, Network, bool) {
        let mut exact = true;
        let mut edges = Vec::new();
        for atom in atoms {
            let edge = Edge::of(atom);
            exact &= edge.is_some();
            edges.extend(edge);
        }
        let (axes, graph) = Self::network(&edges, []);
        (axes, graph, exact)
    }

    /// The graph of a clause of difference constraints alone.
    fn graph(row: &Clause, more: impl IntoIterator<Item = Var>) -> Option<(Self, Network)> {
        let edges = row.iter().map(Edge::of).collect::<Option<Vec<_>>>()?;
        Some(Self::network(&edges, more))
    }

    fn position(&self, x: Var) -> Option<usize> {
        self.0.binary_search(&x).ok().map(|k| k + 1)
    }

    /// The vertex of a variable of the graph, or the zero vertex.
    fn vertex(&self, x: Option<Var>) -> usize {
        x.map_or(0, |x| self.position(x).expect("a variable of the graph"))
    }
}

// A positive cycle in the difference constraints rules out the whole pair.
// A feasible relaxation proves intersection only if it included every atom.
pub(super) fn intersects(left: &[Atom], right: &[Atom]) -> Option<bool> {
    if let Ok(answer) = compact(left, right) {
        return answer;
    }
    let (_, graph, exact) = Axes::relaxation(left.iter().chain(right));
    match graph.solve() {
        None => Some(false),
        Some(_) => exact.then_some(true),
    }
}

// Short intersections need only feasibility. Scan a bounded edge list in
// place, avoiding adjacency lists, a queue and an allocated name index.
// On overflow use the ordinary network.
fn compact(left: &[Atom], right: &[Atom]) -> Result<Option<bool>, General> {
    const ATOMS: usize = 32;
    // A connected graph needs at most one more vertex than constraints.
    const VERTICES: usize = ATOMS + 1;
    if left.len() + right.len() > ATOMS {
        return Err(General);
    }
    let mut vertices = [Var::Input(0); VERTICES];
    let mut n = 1;
    let mut index = |x| {
        let Some(x) = x else { return Ok(0) };
        if let Some(i) = vertices[1..n].iter().position(|&y| y == x) {
            return Ok(i + 1);
        }
        *vertices.get_mut(n).ok_or(General)? = x;
        n += 1;
        Ok(n - 1)
    };
    let mut edges = SmallVec::<[(usize, usize, i64); 2 * ATOMS]>::new();
    let mut residual = SmallVec::<[&Atom; ATOMS]>::new();
    for atom in left.iter().chain(right) {
        let Some((d, (a, b))) = distance(atom).zip(endpoints(&atom.0)) else {
            residual.push(atom);
            continue;
        };
        let (a, b) = (index(a)?, index(b)?);
        edges.push((a, b, d));
        if atom.1 == Test::Equal {
            edges.push((b, a, -d));
        }
    }
    // A strict improvement on pass n requires a positive cycle.
    let mut values = [0_i128; VERTICES];
    for _ in 0..n {
        let mut changed = false;
        for &(a, b, d) in &edges {
            let next = values[a] + i128::from(d);
            if next > values[b] {
                values[b] = next;
                changed = true;
            }
        }
        if !changed {
            // Translate the fixed vertex to zero and set absent variables to zero.
            // Failure on an omitted test leaves the intersection undecided.
            let holds = |Atom(f, test): &Atom| {
                let mut value = f.intercept().clone();
                for (x, a) in f.iter() {
                    if let Some(i) = vertices[1..n].iter().position(|&v| v == x) {
                        value += a * (values[i + 1] - values[0]);
                    }
                }
                test.holds(&value)
            };
            return Ok(residual.iter().copied().all(holds).then_some(true));
        }
    }
    Ok(Some(false))
}

impl Formula {
    // A cheap sufficient check for disjoint guards. Never start a second
    // solver search as a side effect of this probe. The locals of two
    // formulas have separate scopes, even when their numbers match.
    pub(crate) fn separated_by_bounds(&self, other: &Self) -> crate::Result<bool> {
        if self.has_locals() && other.has_locals() {
            return Ok(false);
        }
        for left in self.clauses() {
            for right in other.clauses() {
                crate::runtime::charge(crate::Work::Sample, 1)?;
                if !matches!(compact(left, right), Ok(Some(false))) {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }

    // Two copies of a difference network can share the fixed coordinates
    // directly. Only the tested axes, which `side` selects, and existential
    // locals may differ.
    pub(crate) fn difference_conflict(
        &self,
        side: impl Fn(Var) -> bool,
        arity: usize,
    ) -> crate::Result<Option<bool>> {
        let [row] = self.clauses() else { return Ok(None) };
        let Some((axes, mut graph)) = Axes::graph(row, []) else { return Ok(None) };
        let mut other: Vec<_> = (0..graph.0.len()).collect();
        let mut candidates = Vec::new();
        for (x, i) in axes.0.into_iter().zip(1..) {
            if side(x) {
                candidates.push(i);
            }
            if side(x) || x.is_local() {
                other[i] = graph.0.len();
                graph.0.push(SmallVec::new());
            }
        }
        // An absent coordinate is free on every feasible assignment.
        if candidates.len() < arity {
            crate::runtime::charge(crate::Work::Sample, 1)?;
            return Ok(Some(graph.solve().is_some()));
        }
        graph.duplicate_edges(&other);
        // The copies are interchangeable, so one strict direction suffices.
        for i in candidates {
            crate::runtime::charge(crate::Work::Sample, 1)?;
            graph.add(i, other[i], 1);
            if graph.solve().is_some() {
                return Ok(Some(true));
            }
            graph.0[i].pop();
        }
        Ok(Some(false))
    }
}

pub(super) struct General;

// Paths from the fixed zero vertex bound every reachable coordinate from
// below. Their maxima satisfy all edges simultaneously. A feasible sample
// from the super-source can instead be strictly above a negative minimum.
pub(super) fn minimum(row: &Clause, vars: &[Var]) -> Result<Option<Vec<Int>>, General> {
    let (axes, graph) = Axes::graph(row, vars.iter().copied()).ok_or(General)?;
    if axes.0.len() != vars.len() {
        return Err(General);
    }
    let Some(dist) = graph.relax(Some(0)) else { return Ok(None) };
    if dist.contains(&i128::MIN) {
        // Let the general solver distinguish unbounded and inconsistent
        // disconnected components before returning any coordinates.
        return Err(General);
    }
    Ok(Some(vars.iter().map(|&x| Int::from(dist[axes.vertex(Some(x))])).collect()))
}

pub(super) fn sample(row: &Clause) -> Result<Option<Assignment>, General> {
    let (axes, graph) = Axes::graph(row, []).ok_or(General)?;
    Ok(graph
        .solve()
        .map(|v| axes.0.into_iter().zip(&v[1..]).map(|(x, n)| (x, Int::from(n - v[0]))).collect()))
}

pub(super) fn bounds(rows: &[Clause], expr: &Affine) -> Result<Option<Bounds>, General> {
    let mut result = None;
    for row in rows {
        let (from, to) = endpoints(expr).ok_or(General)?;
        let (axes, g) = Axes::graph(row, from.into_iter().chain(to)).ok_or(General)?;
        let (a, b) = (axes.vertex(from), axes.vertex(to));
        if g.solve().is_none() {
            continue;
        }
        let lo = g.bound(a, b).map(|x| expr.intercept() + x);
        let hi = g.bound(b, a).map(|x| expr.intercept() - x);
        Bounds::include(&mut result, lo, hi);
    }
    Ok(result)
}

impl Formula {
    /// Clear each bit whose two variables differ at some point. The difference graph of a clause
    /// answers every pair that it can prove, and one point of the clause the others.
    pub(crate) fn refine_equalities(
        &self,
        pairs: &[(Var, Var)],
        equal: &mut [bool],
        visits: &mut crate::runtime::Traversal,
    ) -> crate::Result<()> {
        let zero = Int::zero();
        for row in self.clauses() {
            visits.add(row.len().saturating_add(pairs.len()))?;
            crate::runtime::charge(crate::Work::Sample, 1)?;
            let (axes, graph, exact) = Axes::relaxation(row.iter());
            if graph.solve().is_none() {
                continue;
            }
            // Two variables are equal when the longest paths between them have length zero.
            let proved = |x: Var, y: Var| {
                let (Some(a), Some(b)) = (axes.position(x), axes.position(y)) else { return false };
                [(a, b), (b, a)].iter().all(|&(a, b)| graph.bound(a, b).as_ref() == Some(&zero))
            };
            for (k, &(x, y)) in pairs.iter().enumerate() {
                if !equal[k] || proved(x, y) {
                    continue;
                }
                if exact {
                    equal[k] = false;
                    continue;
                }
                // A relaxed counterexample may violate a floor or a congruence.
                let delta = Affine::variable(x) - Affine::variable(y);
                if let Some(point) = counterexample(row, delta)? {
                    visits.add(pairs.len() - k)?;
                    let value = |x: &Var| point.get(x).unwrap_or(&zero);
                    for ((left, right), bit) in pairs[k..].iter().zip(&mut equal[k..]) {
                        *bit &= value(left) == value(right);
                    }
                }
            }
            if !equal.contains(&true) {
                break;
            }
        }
        Ok(())
    }
}

fn counterexample(row: &Clause, delta: Affine) -> crate::Result<Option<Assignment>> {
    crate::runtime::expansion(row.len())?;
    let probe = super::simplify(row.iter().cloned().chain([Atom::ne(delta)]).collect());
    probe.map_or(Ok(None), |probe| Formula(vec![probe]).sample())
}
