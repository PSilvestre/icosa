//! Short closed walks with a single assignment for all steps.
use super::{Closure, Relation, Side, Space, cycle::strictly_ordered};
use crate::algebra::{Pieces, parameter_values};
use crate::name::Var;
use crate::runtime::Traversal;
use crate::solver::{Atom, Clause, Formula};
use crate::{Point, Result, Values, invalid};
use std::collections::BTreeMap;

pub(crate) enum Walk {
    Cycle(Vec<Point>, Values),
    Acyclic,
    Inconclusive,
}

type Step<'a> = (&'a Space, &'a Clause);

// Each output names the next point's input, including the wrap to point zero.
// Locals belong to a single step even when a clause appears more than once.
fn sample(path: &[Step<'_>], visits: &mut Traversal) -> Result<Option<(Vec<Point>, Values)>> {
    let mut ids = BTreeMap::new();
    let mut atoms = Vec::new();
    for (i, &(_, row)) in path.iter().enumerate() {
        let key = |x| match x {
            Var::Output(j) => ((i + 1) % path.len(), Var::Input(j)),
            _ => (i, x),
        };
        for Atom(expr, test) in row {
            visits.add(1 + expr.terms().len())?;
            for x in expr.variables() {
                let id =
                    u32::try_from(ids.len()).map_err(|_| invalid("too many path variables"))?;
                ids.entry(key(x)).or_insert(match x {
                    Var::Parameter(_) => x,
                    _ => Var::Temporary(id),
                });
            }
            atoms.push(Atom(expr.rename(|x| ids[&key(x)]), test.clone()));
        }
    }
    let Some(values) = Formula::all(atoms).sample()? else { return Ok(None) };
    let mut points = Vec::new();
    for (i, &(space, _)) in path.iter().enumerate() {
        visits.add(space.arity())?;
        let coordinates = Side::Input
            .vars(space.arity())
            .map(|x| ids.get(&(i, x)).and_then(|v| values.get(v)).cloned().unwrap_or_default())
            .collect();
        points.push(Point { space: space.clone(), coordinates });
    }
    Ok(Some((points, parameter_values(&values))))
}

/// Keep the breadth-first frontier while the caller tries another proof.
pub(crate) struct WalkSearch<'a> {
    next: BTreeMap<&'a Space, Vec<Step<'a>>>,
    frontier: Vec<(&'a Space, Vec<Step<'a>>)>,
    visits: Traversal,
    depth: usize,
    left: usize,
}

impl<'a> WalkSearch<'a> {
    pub(crate) fn new(input: &'a Relation, budget: usize) -> Result<Self> {
        let mut visits = Traversal::default();
        let mut next = BTreeMap::<_, Vec<_>>::new();
        for ((a, b), f) in &input.0 {
            visits.step()?;
            for row in f.clauses() {
                visits.step()?;
                next.entry(a).or_default().push((b, row));
            }
        }
        let frontier = next.keys().map(|&a| (a, Vec::new())).collect();
        let left = budget.saturating_sub(input.piece_count());
        Ok(Self { next, frontier, visits, depth: 0, left })
    }

    // Check every return at this depth before allocating longer paths.
    // The first feasible walk is simple. A repeated point would give
    // a shorter feasible walk already visited. A return forms one constraint
    // system, so its size counts against the allowance.
    fn find_return(&mut self) -> Result<Option<Walk>> {
        for (source, path) in &mut self.frontier {
            let start = path.first().map_or(*source, |step| step.0);
            for &(target, row) in self.next.get(source).into_iter().flatten() {
                self.visits.step()?;
                if target != start {
                    continue;
                }
                path.push((source, row));
                let atoms = path.iter().flat_map(|(_, row)| row.iter());
                let size = atoms.map(|Atom(expr, _)| 1 + expr.terms().len()).sum();
                let Some(rest) = self.left.checked_sub(size) else {
                    self.left = 0;
                    return Ok(Some(Walk::Inconclusive));
                };
                self.left = rest;
                if let Some((points, params)) = sample(path, &mut self.visits)? {
                    return Ok(Some(Walk::Cycle(points, params)));
                }
                path.pop();
            }
        }
        Ok(None)
    }

    fn extend(&mut self) -> Result<bool> {
        let mut layer = Vec::new();
        for (source, path) in self.frontier.drain(..) {
            let start = path.first().map_or(source, |step| step.0);
            for &(target, row) in self.next.get(source).into_iter().flatten() {
                self.visits.step()?;
                // Rotate to the least space. A return to a zero-dimensional
                // space already closes the walk at this binding.
                if target < start || (target == start && start.arity() == 0) {
                    continue;
                }
                let Some(rest) = self.left.checked_sub(self.depth) else {
                    self.left = 0;
                    return Ok(false);
                };
                self.left = rest;
                self.visits.add(self.depth)?;
                let extended = path.iter().copied().chain([(source, row)]).collect();
                layer.push((target, extended));
            }
        }
        self.frontier = layer;
        Ok(true)
    }

    pub(crate) fn advance(&mut self, max_len: usize) -> Result<Walk> {
        if self.left == 0 {
            return Ok(Walk::Inconclusive);
        }
        while self.depth < max_len {
            if self.depth > 0 && !self.extend()? {
                return Ok(Walk::Inconclusive);
            }
            if self.frontier.is_empty() {
                return Ok(Walk::Acyclic);
            }
            self.depth += 1;
            if let Some(end) = self.find_return()? {
                return Ok(end);
            }
        }
        Ok(Walk::Inconclusive)
    }
}

impl Closure {
    /// The strongly connected components without a strict progress proof. An instance cycle
    /// projects to a closed walk of spaces, which has no edge between two components.
    pub(crate) fn cycle_components(
        mut input: Relation,
        budget: usize,
    ) -> Result<Option<Vec<Relation>>> {
        if Self::allowance(&input, budget)?.is_none() {
            return Ok(None);
        }
        input.0.retain(|_, f| !f.clauses().is_empty());
        let mut visits = Traversal::default();
        let mut comparisons = budget;
        let mut ids = BTreeMap::new();
        for (a, b) in input.0.keys() {
            visits.step()?;
            for space in [a, b] {
                let id = ids.len();
                ids.entry(space.clone()).or_insert(id);
            }
        }
        visits.add(ids.len() + input.0.len())?;
        let edges = input.0.keys().map(|(a, b)| (ids[a], ids[b]));
        let component = crate::solver::components(ids.len(), edges);
        let mut groups = BTreeMap::<_, Pieces<_>>::new();
        for ((a, b), mut pairs) in input.0 {
            visits.step()?;
            let id = component[ids[&a]];
            if id == component[ids[&b]] {
                // Contained pieces multiply the number of paths at every step.
                let before = comparisons;
                pairs.absorb_within(&mut comparisons);
                visits.add(before - comparisons)?;
                groups.entry(id).or_default().insert((a, b), pairs);
            }
        }
        let mut pending = Vec::new();
        for pieces in groups.into_values() {
            let block = Relation::derived(pieces, &[]);
            if !strictly_ordered(&block, &mut visits)? {
                pending.push(block);
            }
        }
        Ok(Some(pending))
    }
}
