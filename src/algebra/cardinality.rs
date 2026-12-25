//! Aggregate over coordinates while keeping parameter guards separate.
use super::space::OUTPUT;
use super::{Pieces, Relation, Set, Side, Space, Union, bind, scan};
use crate::name::Var;
use crate::solver::Test;
pub use crate::solver::count::Polynomial;
use crate::{Affine, Error, Int, LimitReason, Name, Result, Values, invalid, solver::Formula};
use num_traits::Signed;
use std::collections::{BTreeMap, BTreeSet};

impl Set {
    /// Count distinct points symbolically. Use [`Self::count`] for a fixed binding.
    pub fn cardinality(&self) -> Result<PiecewisePolynomial> {
        self.moment(&[])
    }

    /// Sum a coordinate product for each parameter binding. Repeating an axis raises its
    /// power: `[0,0,1]` sums i²j over (i,j). The empty product gives
    /// [cardinality](Self::cardinality).
    pub fn moment(&self, axes: &[usize]) -> Result<PiecewisePolynomial> {
        let mut terms = Vec::new();
        for (space, f) in &self.0 {
            let names: Vec<_> = Side::Input.vars(space.arity()).collect();
            let factors = axes
                .iter()
                .map(|&i| names.get(i).copied().ok_or_else(|| invalid("moment axis outside tuple")))
                .collect::<Result<Vec<_>>>()?;
            crate::solver::count::integrate(f, &names, &factors, &mut terms)?;
        }
        PiecewisePolynomial::assemble(terms, &self.1, nesting(self, axes))
    }

    /// Sum one integer weight `X -> [n]` per distinct point. Every point needs exactly one
    /// weight, which may be negative. Weights outside the set are ignored. Empty fibers sum
    /// to zero. Parameters of both inputs stay symbolic.
    ///
    /// ```
    /// let map: icosa::Relation = "{ A[i] -> B[j] : 0 <= j < i }".parse()?;
    /// let weights = "{ B[j] -> [2*j + 1] }".parse()?;
    /// let sums = map.fibers(&["k".into()])?.weighted(&weights)?;
    /// let params = icosa::Values::from([("k".into(), 5.into())]);
    /// assert_eq!(sums.evaluate(&params)?, 25.into());
    /// # Ok::<(), icosa::Error>(())
    /// ```
    pub fn weighted(&self, weights: &Relation) -> Result<PiecewisePolynomial> {
        let output = Space::tuple(Name::ANONYMOUS, 1)?;
        if weights.0.keys().any(|(_, b)| b != &output) {
            return Err(invalid("expected anonymous scalar weights"));
        }
        // Coverage only needs the original weight domain. Restricting
        // first can force a second projection of every input witness.
        if !self.is_subset(&weights.domain()?)? {
            return Err(invalid("weights must cover the domain"));
        }
        // Preserve the domain's lattice coordinates. Canonicalizing a
        // clipped union can turn a simple residue into oblique bounds.
        let graph = weights.transform(&self.1, |(space, _), f| Some(f.and(self.0.get(space)?)))?;
        if !graph.is_single_valued()? {
            return Err(invalid("expected one weight per domain point"));
        }
        let mut terms = Vec::new();
        for ((space, _), f) in &graph.0 {
            let axes: Vec<_> = Side::Input.vars(space.arity()).chain([OUTPUT]).collect();
            crate::solver::count::integrate(f, &axes, &[OUTPUT], &mut terms)?;
        }
        PiecewisePolynomial::assemble(terms, graph.parameters(), None)
    }

    /// Count points grouped by their final `suffix` coordinates. Tuple names
    /// distinguish points, while equal keys across spaces share a bucket.
    /// Return at most `limit` groups.
    pub fn histogram(
        &self,
        suffix: usize,
        params: &Values,
        limit: usize,
    ) -> Result<BTreeMap<Vec<Int>, Int>> {
        let mut groups = BTreeMap::new();
        let mut work = super::scan_allowance(limit);
        for (space, f) in &self.0 {
            let n = space.arity();
            let split = n.checked_sub(suffix).ok_or_else(|| invalid("invalid suffix"))?;
            let prefix: Vec<_> = Side::Input.vars(split).collect();
            let fixed = bind(f, params)?;
            let projected = fixed.clone().into_owned().project(prefix.iter().copied())?;
            let mut keys = BTreeSet::new();
            // Scan each piece separately to skip gaps between distant groups.
            for clause in projected.clauses() {
                let key = Formula::all(clause.clone()).rename(|x| match Side::Input.index(x) {
                    Some(i) if i >= split => Side::Input.var(i - split),
                    _ => x,
                });
                keys.extend(scan(&key, suffix, &mut work, limit)?);
            }
            for key in keys {
                let slice = fixed.replace(|x| match Side::Input.index(x) {
                    Some(i) if i >= split => Affine::constant(key[i - split].clone()),
                    _ => Affine::variable(x),
                });
                let count = crate::solver::count::total(&slice, &prefix, None)?;
                *groups.entry(key).or_default() += count;
                if groups.len() > limit {
                    return Err(Error::Limit(LimitReason::Points));
                }
            }
        }
        Ok(groups)
    }
}

/// A disjoint family of guarded, integer-valued quasi-polynomials.
/// The value is zero outside all of the guards.
#[derive(Clone, Debug)]
pub struct PiecewisePolynomial {
    pub(super) parameters: Vec<Name>,
    pieces: Vec<(Set, Polynomial)>,
    // Keep evidence of uncovered points for maxima of negative moments.
    has_zero_region: bool,
    nested: Option<(Name, bool)>,
}

/// The parameter valuations of `guard`, as a set over the scalar tuple.
fn context(guard: Formula, parameters: &[Name]) -> Set {
    Union(Pieces::from([(Space::SCALAR, guard)]), parameters.to_vec())
}

// The clauses share their pure parameter guard, which then holds throughout every contributing
// region. If every other occurrence relaxes the constraints in the same direction, the fibers
// of all clauses are nested there. Nonnegative factors make the sums nested too.
fn nesting(domain: &Set, axes: &[usize]) -> Option<(Name, bool)> {
    let &[name] = domain.parameters() else { return None };
    let x = Var::Parameter(name);
    let mut common = None;
    let mut up = None;
    for row in domain.0.values().flat_map(Formula::clauses) {
        for &i in axes {
            let slot = Side::Input.var(i);
            if !row.iter().any(|a| {
                a.1 == Test::Nonnegative
                    && a.0.terms().len() == 1
                    && a.0.coefficient(slot).is_some_and(Signed::is_positive)
                    && !a.0.intercept().is_positive()
            }) {
                return None;
            }
        }
        let (guard, coupled): (Vec<_>, Vec<_>) =
            row.iter().filter(|a| a.0.contains(x)).partition(|a| a.0.terms().len() == 1);
        if *common.get_or_insert_with(|| guard.clone()) != guard {
            return None;
        }
        for atom in coupled {
            let relaxes = atom.0.coefficient(x).is_some_and(Signed::is_positive);
            if atom.1 != Test::Nonnegative || up.is_some_and(|v| v != relaxes) {
                return None;
            }
            up = Some(relaxes);
        }
    }
    up.map(|v| (name, v))
}

impl PiecewisePolynomial {
    pub fn pieces(&self) -> impl ExactSizeIterator<Item = (&Set, &Polynomial)> {
        self.pieces.iter().map(|(guard, p)| (guard, p))
    }

    pub fn evaluate(&self, params: &Values) -> Result<Int> {
        for (guard, p) in self.pieces() {
            if bind(&guard.0[&Space::SCALAR], params)?.sample()?.is_some() {
                return crate::solver::count::integer(&p.evaluate(params)?);
            }
        }
        Ok(Int::ZERO)
    }

    fn assemble(
        terms: Vec<(Formula, Polynomial)>,
        parameters: &[Name],
        nested: Option<(Name, bool)>,
    ) -> Result<Self> {
        let (pieces, has_zero_region) = crate::solver::count::partition(terms)?;
        let pieces = pieces.into_iter().map(|(guard, p)| (context(guard, parameters), p)).collect();
        Ok(Self { parameters: parameters.to_vec(), pieces, has_zero_region, nested })
    }

    /// Parameter valuations at which the sum strictly exceeds `limit`.
    /// Guards may contain floors. Products of nonconstant factors return
    /// [`Error::Unsupported`](crate::Error::Unsupported).
    pub fn above(&self, limit: &Int) -> Result<Set> {
        let mut result = Formula::default();
        for (guard, p) in self.pieces() {
            result.append(p.above(&guard.0[&Space::SCALAR], limit)?);
        }
        let positive = context(result, &self.parameters);
        if limit.is_negative() && self.has_zero_region {
            let covered = Set::union_all(self.pieces().map(|(guard, _)| guard));
            let everywhere = context(Formula::all([]), &self.parameters);
            return Ok(positive.union(&everywhere.difference(&covered)?));
        }
        Ok(positive)
    }

    /// Maximize over all parameter values, including the implicit zero
    /// outside the guards. Unsupported growth is an error.
    pub fn maximum(&self) -> Result<Int> {
        let mut best = self.has_zero_region.then_some(Int::ZERO);
        for (guard, p) in self.pieces() {
            let g = &guard.0[&Space::SCALAR];
            let value = if let Some((x, up)) = &self.nested {
                crate::runtime::region()?;
                p.nested_maximum(g, Var::Parameter(*x), *up)?
            } else {
                p.maximum(g)?
            };
            best = best.max(Some(value));
        }
        Ok(best.unwrap_or_default())
    }
}
