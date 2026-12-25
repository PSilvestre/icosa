//! Substitute affine outputs for composition and image tests.
use super::{Pair, Pieces, Relation, Side, Space};
use crate::name::Var;
use crate::solver::{Atom, Formula};
use crate::{Affine, Result};
use num_traits::{One, Signed, Zero};
use std::borrow::Cow;
use std::collections::BTreeMap;

// Image tests can use fresh variables for unresolved outputs. Composition
// needs every output defined to bypass existential elimination.
#[derive(Debug)]
pub(super) struct Endpoint {
    guard: Formula,
    outputs: Vec<Affine>,
}

/// A single-valued map with an expression for each output. A fully resolved map's guard
/// already describes its domain. Keep a separate projection only when the guard still
/// constrains an output witness.
#[derive(Debug)]
pub(crate) struct EndpointPair {
    left: Endpoint,
    projected: Option<Formula>,
}

impl EndpointPair {
    /// Prepare `map`, or `None` when an input has several outputs.
    pub(crate) fn single_valued(map: &Formula, arity: usize) -> Result<Option<Self>> {
        let left = Endpoint::prepare(map, arity);
        let mut projected = None;
        // Unit definitions for every output already prove uniqueness.
        // Otherwise keep the full proof across all clauses in this space.
        if left.outputs.iter().flat_map(Affine::variables).any(is_temporary) {
            projected = Some(if let Some(domain) = Endpoint::piecewise_domain(map, arity)? {
                domain
            } else if super::space::unique_in_space(map, Side::Output, arity)? {
                left.domain()?
            } else {
                return Ok(None);
            });
        }
        Ok(Some(Self { left, projected }))
    }

    /// The inputs that have an output.
    pub(crate) fn source(&self) -> &Formula {
        self.projected.as_ref().unwrap_or(&self.left.guard)
    }

    /// The guard and the value of each output. An output without one unit definition for the
    /// whole map is a temporary, which the guard constrains.
    pub(crate) fn expressions(&self) -> (&Formula, &[Affine]) {
        (&self.left.guard, &self.left.outputs)
    }
}

// Substitution additionally needs a unit pivot to avoid rounding.
fn definition(atom: &Atom) -> Option<(usize, Affine)> {
    let (i, x) = super::pivot(atom, Side::Output)?;
    let (a, rest) = atom.0.split(x);
    if !a.abs().is_one() {
        return None;
    }
    Some((i, rest * -a.signum()))
}

fn is_temporary(x: Var) -> bool {
    matches!(x, Var::Temporary(_))
}

/// The variable of output `i` that the source end of a pair leaves unresolved. The target
/// end uses the next one.
fn unresolved_output(i: usize) -> Affine {
    Affine::variable(Var::Temporary(2 * u32::try_from(i).unwrap()))
}

fn to_target(x: Var) -> Var {
    match x {
        Var::Input(i) => Var::Output(i),
        Var::Temporary(i) => Var::Temporary(i + 1),
        _ => x,
    }
}

/// The value of `x` where the coordinates of `side` have `values`.
fn substitute(x: Var, side: Side, values: &[Affine]) -> Affine {
    side.index(x).map_or_else(|| Affine::variable(x), |i| values[i].clone())
}

impl Endpoint {
    /// Prepare a map for the source end of a pair, whose inputs are the input coordinates.
    fn prepare(map: &Formula, arity: usize) -> Self {
        if let [row] = map.clauses() {
            return Self::resolve(row, arity, true).unwrap();
        }
        if let Some(endpoint) = Self::shared(map, arity) {
            return endpoint;
        }
        let outputs: Vec<_> = (0..arity).map(unresolved_output).collect();
        let guard = map.replace(|x| substitute(x, Side::Output, &outputs));
        Self { guard, outputs }
    }

    /// The same map for the target end, whose inputs are the output coordinates.
    fn at_target(&self) -> Self {
        let outputs = self.outputs.iter().map(|x| x.rename(to_target)).collect();
        Self { guard: self.guard.rename(to_target), outputs }
    }

    // Overlapping guards are harmless when every branch defines the
    // same affine tuple. Keep their union for endpoint coverage.
    fn shared(map: &Formula, arity: usize) -> Option<Self> {
        let (first, rest) = map.clauses().split_first()?;
        let mut endpoint = Self::resolve(first, arity, false)?;
        for row in rest {
            let branch = Self::resolve(row, arity, false)?;
            if branch.outputs != endpoint.outputs {
                return None;
            }
            endpoint.guard.append(branch.guard);
        }
        Some(endpoint)
    }

    // Defining equalities were substituted during preparation. Only the
    // remaining output coordinates still need existential elimination.
    fn domain(&self) -> Result<Formula> {
        unresolved(self.guard.clone())
    }

    // A defining equality can be dropped only when its output is
    // substituted everywhere else. Keep competing definitions as guards.
    fn resolve(row: &[Atom], arity: usize, partial: bool) -> Option<Self> {
        if !partial && row.len() < arity {
            return None;
        }
        let mut outputs = vec![None; arity];
        let mut guards = Vec::with_capacity(row.len().saturating_sub(arity));
        for atom in row {
            if let Some((i, value)) = definition(atom)
                && outputs[i].is_none()
            {
                outputs[i] = Some(value);
            } else {
                guards.push(atom.clone());
            }
        }
        let outputs = outputs
            .into_iter()
            .enumerate()
            .map(|(i, def)| def.or_else(|| partial.then(|| unresolved_output(i))))
            .collect::<Option<Vec<_>>>()?;
        for atom in &mut guards {
            if atom.0.variables().any(|x| matches!(x, Var::Output(_))) {
                atom.0 = atom.0.replace(&|x| substitute(x, Side::Output, &outputs));
            }
        }
        Some(Self { guard: Formula::all(guards), outputs })
    }

    // Independent affine branches with disjoint guards are single-valued.
    // Reuse the union of the guards as their exact domain. Bound the extra
    // pairwise checks before falling back to general uniqueness and projection.
    fn piecewise_domain(map: &Formula, arity: usize) -> Result<Option<Formula>> {
        if !(2..=8).contains(&map.clauses().len()) {
            return Ok(None);
        }
        let mut domain = Formula::default();
        let mut visits = crate::runtime::Traversal::default();
        for row in map.clauses() {
            visits.add(row.len())?;
            let Some(branch) = Self::resolve(row, arity, false) else {
                return Ok(None);
            };
            if !domain.separated_by_bounds(&branch.guard)? {
                return Ok(None);
            }
            domain.append(branch.guard);
        }
        Ok(Some(domain))
    }

    pub(super) fn function(map: &Formula, arity: usize) -> Option<Self> {
        let [row] = map.clauses() else { return None };
        Self::resolve(row, arity, false)
    }

    pub(super) fn then(&self, next: &Formula) -> Result<Formula> {
        let translation = self.outputs.iter().enumerate().all(|(i, output)| {
            matches!(output.terms(), [(x, a)] if *x == Side::Input.var(i) && a.is_one())
        });
        if translation {
            if self.outputs.iter().all(|output| output.intercept().is_zero()) {
                return self.guard.and(next);
            }
            let offset = |x| Side::Input.index(x).map(|i| self.outputs[i].intercept());
            return self.guard.and(&next.translate(offset));
        }
        self.guard.and(&next.replace(|x| substitute(x, Side::Input, &self.outputs)))
    }

    fn restrict<'a>(&self, edge: &'a Formula) -> Result<Cow<'a, Formula>> {
        if edge.implies_guard(&self.guard) {
            return Ok(Cow::Borrowed(edge));
        }
        Ok(Cow::Owned(edge.and(&self.guard)?))
    }
}

// Maps with different output spaces may cover complementary subsets of
// the same input space. Only unresolved outputs need quantification.
struct Images<'a>(BTreeMap<&'a Space, Endpoint>);

impl<'a> Images<'a> {
    fn new(map: &'a Pieces<Pair>, input: &Space) -> Self {
        let pieces = super::outputs_from(map, input);
        Self(pieces.map(|(b, f)| (b, Endpoint::prepare(f, b.arity()))).collect())
    }

    fn at_target(&self) -> Self {
        Self(self.0.iter().map(|(&b, endpoint)| (b, endpoint.at_target())).collect())
    }

    // One guard can contain the whole edge. Otherwise several cover it jointly.
    fn cover(&self, edge: &Formula) -> Result<bool> {
        let mut domain = Formula::default();
        for endpoint in self.0.values() {
            if edge.implies_guard(&endpoint.guard) {
                return Ok(true);
            }
            domain.append(endpoint.domain()?);
        }
        edge.is_subset(&domain)
    }

    fn intersects(&self, edge: &Formula, right: &Self, test: &Pieces<Pair>) -> Result<bool> {
        for ((u, v), condition) in test {
            let Some(left) = self.0.get(u) else { continue };
            let Some(right) = right.0.get(v) else { continue };
            let filter = condition.replace(|x| match x {
                Var::Input(i) => left.outputs[usize::from(i)].clone(),
                Var::Output(i) => right.outputs[usize::from(i)].clone(),
                _ => Affine::variable(x),
            });
            if filter.clauses().is_empty() {
                continue;
            }
            let domain = left.restrict(edge)?;
            if right.restrict(&domain)?.intersects(&filter)? {
                return Ok(true);
            }
        }
        Ok(false)
    }
}

// Each endpoint names its unresolved outputs apart. Quantify them only
// where present, so a fully resolved formula keeps its clauses.
fn unresolved(f: Formula) -> Result<Formula> {
    if !f.variables().any(is_temporary) {
        return Ok(f);
    }
    let outputs = f.names().into_iter().filter(|&x| is_temporary(x));
    f.project(outputs)
}

impl Relation {
    /// Does some pair in `self` map through `source` and `target` to a pair in `test`?
    ///
    /// Equivalent to testing whether `source.reverse().then(self)?.then(target)?`
    /// intersects `test`. Unmapped endpoints contribute no pairs. For multivalued
    /// maps any matching combination suffices. Parameters are shared by name.
    ///
    /// ```
    /// use icosa::Relation;
    /// let edge: Relation = "{ A[i] -> B[i+1] }".parse()?;
    /// let source = "{ A[i] -> [i,1] }".parse()?;
    /// let target = "{ B[j] -> [j,0] }".parse()?;
    /// let reversed_or_tied = "{ [i,a] -> [j,b] : i>j or (i=j and a>=b) }".parse()?;
    /// let tied_prefix = "{ [i,a] -> [i,b] }".parse()?;
    /// assert!(!edge.image_intersects(&source, &target, &reversed_or_tied)?);
    /// assert!(!edge.image_intersects(&source, &target, &tied_prefix)?);
    /// # Ok::<(), icosa::Error>(())
    /// ```
    pub fn image_intersects(&self, source: &Self, target: &Self, test: &Self) -> Result<bool> {
        for ((a, b), edge) in &self.0 {
            let left = Images::new(&source.0, a);
            let right = Images::new(&target.0, b).at_target();
            if left.intersects(edge, &right, &test.0)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Are both endpoints of every pair in the respective map domains?
    /// Empty edges are covered. Different output spaces may jointly cover an input.
    pub fn endpoints_covered(&self, source: &Self, target: &Self) -> Result<bool> {
        self.covered(source, target, None)
    }

    /// Check endpoint coverage and absence of a mapped pair in `test` together.
    /// Equivalent to `endpoints_covered` and the negation of `image_intersects`.
    pub fn covered_image_disjoint(
        &self,
        source: &Self,
        target: &Self,
        test: &Self,
    ) -> Result<bool> {
        self.covered(source, target, Some(test))
    }

    fn covered(&self, source: &Self, target: &Self, test: Option<&Self>) -> Result<bool> {
        for ((a, b), edge) in &self.0 {
            let left = Images::new(&source.0, a);
            if !left.cover(edge)? {
                return Ok(false);
            }
            let right = Images::new(&target.0, b).at_target();
            if !right.cover(edge)? {
                return Ok(false);
            }
            if let Some(test) = test
                && left.intersects(edge, &right, &test.0)?
            {
                return Ok(false);
            }
        }
        Ok(true)
    }
}
