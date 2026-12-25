//! Relations between tuple spaces: products, restriction, projection and composition.
use super::view::same_coordinates;
use super::{
    COALESCE_PAIRS, Pair, Pieces, Relation, Set, Side, Union, aligned, append_outputs, lex_less,
    lookup, outputs_from, pivot, rename, swap,
};
use crate::algebra::{Space, image};
use crate::name::Var;
use crate::runtime::Traversal;
use crate::solver::{Atom, Formula};
use crate::{Name, Result, invalid};
use num_traits::{One, Signed};
use std::borrow::Cow;
use std::collections::{BTreeMap, HashMap};

// Append output coordinates after the left tuple, on the side holding the pair.
fn pair_coordinates(
    left: &Space,
    right: &Space,
    f: &Formula,
    side: Side,
) -> Result<(Space, Formula)> {
    let pair = Space::pair(Name::ANONYMOUS, left.clone(), right.clone())?;
    Ok((pair, append_outputs(f, side, left.arity())))
}

pub(in crate::algebra) fn endpoint(pair: &Pair, side: Side) -> &Space {
    match side {
        Side::Input => &pair.0,
        Side::Output => &pair.1,
        Side::Temporary => unreachable!("a temporary is not a relation endpoint"),
    }
}

// A coordinate occurring only in one unit equality can always take its
// prescribed integer value. Drop all such definitions in one pass when
// independent. Repeated coordinates and non-unit pivots need elimination.
fn independent_guard(row: &[Atom], side: Side) -> Option<Formula> {
    let mut seen = 0_u64;
    let mut guard = Vec::new();
    for atom in row {
        if !atom.0.variables().any(|x| side.index(x).is_some()) {
            guard.push(atom.clone());
            continue;
        }
        let (i, x) = pivot(atom, side)?;
        let bit = 1_u64.checked_shl(i.try_into().ok()?)?;
        if seen & bit != 0 || !atom.0.coefficient(x)?.abs().is_one() {
            return None;
        }
        seen |= bit;
    }
    Some(Formula::all(guard))
}

fn project_tuple(
    f: Cow<'_, Formula>,
    side: Side,
    arity: usize,
    visits: &mut Traversal,
) -> Result<Formula> {
    if let [row] = f.clauses() {
        visits.add(row.len().max(1))?;
        if let Some(guard) = independent_guard(row, side) {
            return Ok(guard);
        }
    } else {
        visits.add(f.clauses().len().max(1))?;
    }
    f.into_owned().project(side.vars(arity))
}

impl Set {
    fn guard(&self, space: &Space, side: Side) -> Option<Cow<'_, Formula>> {
        let f = self.0.get(space)?;
        Some(if side == Side::Input {
            Cow::Borrowed(f)
        } else {
            Cow::Owned(rename(f, Side::Input, side))
        })
    }

    fn clip_endpoint(&self, pair: &Pair, side: Side, edge: &Formula) -> Option<Result<Formula>> {
        let guard = self.guard(endpoint(pair, side), side)?;
        let mut comparisons = COALESCE_PAIRS;
        Some(edge.clip(&[&*guard], &mut comparisons))
    }

    // Check each pair against the output guard directly. All accesses to
    // one space share that guard, and no input coordinates are projected.
    pub(crate) fn covers_ranges<'a>(
        &self,
        accesses: impl Iterator<Item = &'a Relation>,
        visits: &mut Traversal,
    ) -> Result<bool> {
        let mut guards = BTreeMap::new();
        for access in accesses {
            visits.step()?;
            for ((_, output), edge) in &access.0 {
                visits.step()?;
                let guard = guards.entry(output).or_insert_with(|| {
                    self.guard(output, Side::Output).map_or_default(Cow::into_owned)
                });
                if !edge.is_subset(guard)? {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }

    pub(in crate::algebra) fn require_tuples(&self) -> Result<()> {
        if self.0.contains_key(&Space::PARAMETERS) {
            return Err(invalid("a parameter context cannot be a relation endpoint"));
        }
        Ok(())
    }

    /// Split each anonymous pair space back into its original endpoints.
    pub fn unwrap(&self) -> Result<Relation> {
        self.unpack(None)
    }

    pub(in crate::algebra) fn unpack(&self, original: Option<&Self>) -> Result<Relation> {
        let mut out = Union(Pieces::new(), self.1.clone());
        let mut visits = Traversal::default();
        for (key, f) in &self.0 {
            visits.step()?;
            if original.is_some_and(|set| !set.0.contains_key(key)) {
                continue;
            }
            let (a, b) = key
                .parts()
                .filter(|_| key.name() == Name::ANONYMOUS)
                .ok_or_else(|| invalid("expected an anonymous pair space"))?;
            let n = a.arity();
            let map = f.rename(|x| match x {
                Var::Input(i) if usize::from(i) >= n => Side::Output.var(usize::from(i) - n),
                _ => x,
            });
            out.0.insert((a.clone(), b.clone()), map);
        }
        Ok(out)
    }

    /// Identity on this set, including its parameter guards.
    /// Use an explicit zero-dimensional tuple `[]` for a scalar endpoint.
    pub fn identity(&self) -> Result<Relation> {
        self.require_tuples()?;
        self.map_pieces(|space, f| {
            let pairs = f.and(&same_coordinates(space.arity()))?;
            Ok(((space.clone(), space.clone()), pairs))
        })
    }

    /// All pairs in the same parameter fiber.
    /// Parameter-only contexts have no endpoint tuple. Use `assuming` for them.
    pub fn product(&self, other: &Self) -> Result<Relation> {
        self.product_with(other, |_, _, left, right| left.and(right))
    }

    fn product_with(
        &self,
        other: &Self,
        mut combine: impl FnMut(&Space, &Space, &Formula, &Formula) -> Result<Formula>,
    ) -> Result<Relation> {
        self.require_tuples()?;
        other.require_tuples()?;
        let mut out = Union(Pieces::new(), aligned(&self.1, &other.1));
        let mut visits = Traversal::default();
        for (a, f) in &self.0 {
            for (b, g) in &other.0 {
                visits.step()?;
                let right = rename(g, Side::Input, Side::Output);
                let pairs = combine(a, b, f, &right)?;
                out.0.insert((a.clone(), b.clone()), pairs);
            }
        }
        Ok(out)
    }

    /// Strict lexicographic order between points of equal dimension.
    pub fn lex_less_than(&self, other: &Self) -> Result<Relation> {
        self.product_with(other, |a, b, left, right| {
            if a.arity() != b.arity() {
                return Err(invalid("unequal tuple dimensions"));
            }
            left.and(right)?.and(&lex_less(Side::Input, Side::Output, a.arity()))
        })
    }
}

impl Relation {
    /// The relation of each pair of spaces, in space order.
    pub fn by_space(&self) -> impl ExactSizeIterator<Item = (&Space, &Space, Self)> {
        self.0.iter().map(|((a, b), f)| {
            let one = self.with_pieces(Pieces::from([((a.clone(), b.clone()), f.clone())]));
            (a, b, one)
        })
    }

    /// Group all endpoint pairs with the same input space, preserving declarations.
    pub fn by_source(&self) -> Result<BTreeMap<Space, Self>> {
        let mut rows = BTreeMap::new();
        let mut visits = Traversal::default();
        for (pair @ (source, _), f) in &self.0 {
            visits.step()?;
            let row = rows.entry(source.clone()).or_insert_with(|| self.with_pieces(Pieces::new()));
            row.0.insert(pair.clone(), f.clone());
        }
        Ok(rows)
    }

    /// Select within existing endpoint pairs. A missing result omits the
    /// space. An empty formula retains its declaration.
    pub(crate) fn select_pairs(
        &self,
        parameters: &[Name],
        mut select: impl FnMut(&Space, &Space, &Formula) -> Result<Option<Formula>>,
    ) -> Result<Self> {
        let mut visits = Traversal::default();
        let mut pieces = Pieces::new();
        for (key @ (a, b), pairs) in &self.0 {
            visits.step()?;
            if let Some(selected) = select(a, b, pairs)? {
                pieces.insert(key.clone(), selected);
            }
        }
        Ok(Self::derived(pieces, &aligned(&self.1, parameters)))
    }

    #[must_use]
    pub fn reverse(&self) -> Self {
        self.with_pieces(
            self.0.iter().map(|((a, b), f)| ((b.clone(), a.clone()), f.rename(swap))).collect(),
        )
    }

    /// Relational composition in traversal order, matching tuple spaces.
    pub fn then(&self, other: &Self) -> Result<Self> {
        let mut out = Self(Pieces::new(), aligned(&self.1, &other.1));
        self.first_composed(other, |a, c, pairs| {
            out.0.entry((a.clone(), c.clone())).or_default().append(pairs);
            Ok(None::<()>)
        })?;
        Ok(out.each(Formula::absorb))
    }

    // A universal predicate over a composition can inspect the contribution
    // of each middle space separately and stop at the first counterexample.
    pub(crate) fn first_composed<T>(
        &self,
        other: &Self,
        mut visit: impl FnMut(&Space, &Space, Formula) -> Result<Option<T>>,
    ) -> Result<Option<T>> {
        if self.0.is_empty() || other.0.is_empty() {
            return Ok(None);
        }
        let mut visits = Traversal::default();
        let mut index = HashMap::<_, Vec<_>>::new();
        for ((mid, c), g) in &other.0 {
            visits.step()?;
            index.entry(mid).or_default().push((c, g));
        }
        for ((a, b), f) in &self.0 {
            visits.step()?;
            let Some(next) = index.get(b) else { continue };
            // Substitute the outputs of a function. Otherwise eliminate the middle tuple.
            let left = image::Endpoint::function(f, b.arity())
                .ok_or_else(|| rename(f, Side::Output, Side::Temporary));
            for &(c, g) in next {
                visits.step()?;
                let pairs = match &left {
                    Ok(function) => function.then(g)?,
                    Err(pairs) => pairs
                        .and(&rename(g, Side::Input, Side::Temporary))?
                        .project(Side::Temporary.vars(b.arity()))?,
                };
                if let Some(found) = visit(a, c, pairs)? {
                    return Ok(Some(found));
                }
            }
        }
        Ok(None)
    }

    /// The pairs `(x, y)` where an output of `x` is lexicographically before an output of `y`
    /// in `other`. All outputs have one dimension.
    pub fn lex_less_than(&self, other: &Self) -> Result<Self> {
        let order = self.range()?.lex_less_than(&other.range()?)?;
        self.then(&order)?.then(&other.reverse())
    }

    /// The pairs of inputs in lexicographic order that share an output, without each pair that
    /// two such steps also connect. For a single-valued map each input leads to the next one with
    /// the same output: the order of the writes of one storage cell. With several outputs per
    /// input, two consecutive writes of a cell are absent if other cells connect them.
    pub fn successors(&self) -> Result<Self> {
        // Validate the full input signature even for disjoint storage.
        Traversal::default().add(self.0.len())?;
        let mut dimensions = self.0.keys().map(|(input, _)| input.arity());
        let Some(width) = dimensions.next() else { return Ok(self.clone()) };
        if dimensions.any(|n| n != width) {
            return Err(invalid("unequal tuple dimensions"));
        }
        let same = self.then(&self.reverse())?;
        let less = lex_less(Side::Input, Side::Output, width);
        let ordered = same.select_pairs(&[], |_, _, pairs| pairs.and(&less).map(Some))?;
        ordered.difference(&ordered.then(&ordered)?)
    }

    /// Whether the outputs of an input change with input coordinate `axis` inside the domain.
    pub fn depends_on(&self, axis: usize) -> Result<bool> {
        let spread = self.refine(|(a, _), f| {
            if axis >= a.arity() {
                return Err(invalid("axis outside tuple"));
            }
            f.clone().project([Side::Input.var(axis)])
        })?;
        Ok(!spread.restrict_domain(&self.domain()?)?.is_subset(self)?)
    }

    /// Inputs with infinitely many distinct outputs at the same parameter
    /// valuation. Unbounded parameters and private witnesses do not count.
    /// For a strict transitive order, `order.reverse().infinite_fibers()?`
    /// gives exactly the events with infinitely many required predecessors.
    pub fn infinite_fibers(&self) -> Result<Set> {
        self.map_pieces(|(input, output), f| {
            let axes: Vec<_> = Side::Output.vars(output.arity()).collect();
            Ok((input.clone(), f.infinite_fibers(&axes)?))
        })
    }

    pub fn domain(&self) -> Result<Set> {
        self.project_endpoint(Side::Output, None, |_| true)
    }

    pub fn range(&self) -> Result<Set> {
        self.project_endpoint(Side::Input, None, |_| true)
    }

    /// All outputs paired with at least one point of `source`.
    pub fn image(&self, source: &Set) -> Result<Set> {
        self.project_endpoint(Side::Input, Some(source), |_| true)
    }

    /// All inputs paired with at least one point of `target`.
    pub fn preimage(&self, target: &Set) -> Result<Set> {
        self.project_endpoint(Side::Output, Some(target), |_| true)
    }

    // Clip and eliminate one endpoint without materializing the restricted relation.
    pub(in crate::algebra) fn project_endpoint(
        &self,
        drop: Side,
        filter: Option<&Set>,
        keep: impl Fn(&Space) -> bool,
    ) -> Result<Set> {
        let parameters = filter.map_or_else(|| self.1.clone(), |set| aligned(&self.1, &set.1));
        let mut out = Union(Pieces::new(), parameters);
        let mut visits = Traversal::default();
        for (pair, edge) in &self.0 {
            let removed = endpoint(pair, drop);
            let retained = endpoint(pair, drop.opposite());
            if !keep(retained) {
                visits.step()?;
                continue;
            }
            let active = if let Some(set) = filter {
                visits.step()?;
                let Some(clipped) = set.clip_endpoint(pair, drop, edge) else { continue };
                Cow::Owned(clipped?)
            } else {
                Cow::Borrowed(edge)
            };
            let mut points = project_tuple(active, drop, removed.arity(), &mut visits)?;
            if drop == Side::Input {
                points = rename(&points, Side::Output, Side::Input);
                if removed.arity() != 0 {
                    points = points.ordered();
                }
            }
            out.0.entry(retained.clone()).or_default().append(points);
        }
        Ok(if filter.is_some() { out.canonical() } else { out })
    }

    pub fn restrict(&self, source: &Set, target: &Set) -> Result<Self> {
        self.restrict_with(source, &target.1, |b| target.guard(b, Side::Output))
    }

    pub(in crate::algebra) fn restrict_with<'a>(
        &self,
        source: &Set,
        parameters: &[Name],
        output: impl Fn(&Space) -> Option<Cow<'a, Formula>> + Sync,
    ) -> Result<Self> {
        let input = lookup(&source.0, self.0.len())?;
        self.transform(&aligned(&source.1, parameters), |(a, b), f| {
            let left = input(a)?;
            let right = output(b)?;
            let mut comparisons = COALESCE_PAIRS;
            Some(f.clip(&[left, &*right], &mut comparisons))
        })
    }

    pub fn restrict_domain(&self, domain: &Set) -> Result<Self> {
        self.transform(&domain.1, |pair, f| domain.clip_endpoint(pair, Side::Input, f))
    }

    pub fn restrict_range(&self, range: &Set) -> Result<Self> {
        self.transform(&range.1, |pair, f| range.clip_endpoint(pair, Side::Output, f))
    }

    /// Represent each distinct pair as one point `[source -> target]`.
    /// Use [`Set::count`] on the result to count pairs.
    pub fn wrap(&self) -> Result<Set> {
        self.map_pieces(|(a, b), f| pair_coordinates(a, b, f, Side::Input))
    }

    /// For A → B and A → C, pair outputs at a common input as A → [B → C].
    pub fn range_product(&self, other: &Self) -> Result<Self> {
        let mut out = Self(Pieces::new(), aligned(&self.1, &other.1));
        let mut visits = Traversal::default();
        for ((a, b), f) in &self.0 {
            visits.step()?;
            for (c, g) in outputs_from(&other.0, a) {
                visits.step()?;
                let (wrapped, shifted) = pair_coordinates(b, c, g, Side::Output)?;
                out.0.insert((a.clone(), wrapped), f.and(&shifted)?);
            }
        }
        Ok(out)
    }

    /// Pair inputs at a common output.
    pub fn domain_product(&self, other: &Self) -> Result<Self> {
        let mut visits = Traversal::default();
        visits.add(self.0.len())?;
        visits.add(other.0.len())?;
        let paired = self.reverse().range_product(&other.reverse())?;
        visits.add(paired.0.len())?;
        Ok(paired.reverse())
    }
}
