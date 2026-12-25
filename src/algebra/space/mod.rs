//! Transform tuple coordinates and combine spaces without flattening their identity.
pub(super) mod view;
use super::{
    COALESCE_PAIRS, Pair, Pieces, Point, Side, Sign, Space, aligned, append_outputs, bind,
    coordinates, lex_less, rename, same_coordinates, where_signs,
};
use crate::name::Var;
use crate::runtime::Traversal;
use crate::solver::{Atom, Formula, definitions, locals, optional_proof};
use crate::{Affine, Int, Name, Result, Values, invalid};
use num_traits::{One, Signed};
use std::borrow::Cow;
use std::cmp::Ordering;

/// Integer tuples in named spaces with a sorted list of declared parameters. The key tells what
/// a member is: a point of a [`Set`] or a pair of points of a [`Relation`]. Code that takes
/// either is generic over its [`Key`]. Equality and hashing compare the stored pieces, not the
/// members.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Union<K>(pub(crate) Pieces<K>, pub(crate) Vec<Name>);

/// A union of integer tuple spaces.
pub type Set = Union<Space>;

/// Integer pairs across tuple spaces. Composition follows traversal order.
pub type Relation = Union<(Space, Space)>;

impl<K> Default for Union<K> {
    fn default() -> Self {
        Self(Pieces::new(), Vec::new())
    }
}

/// `f` with coordinate `i` of `side` as the old coordinate `axes[i]` (see [`Set::select`]).
fn select(f: &Formula, side: Side, arity: usize, axes: &[Option<usize>]) -> Result<Formula> {
    let mut moved = vec![None; arity];
    for (to, from) in axes.iter().enumerate() {
        let Some(from) = *from else { continue };
        let slot = moved.get_mut(from).ok_or_else(|| invalid("axis outside tuple"))?;
        if slot.replace(side.var(to)).is_some() {
            return Err(invalid("an axis is selected twice"));
        }
    }
    let dropped = (0..arity).rev().filter(|&i| moved[i].is_none()).map(|i| side.var(i));
    let kept = f.clone().project(dropped)?;
    Ok(kept.rename(|x| side.index(x).and_then(|i| moved[i]).unwrap_or(x)))
}

/// The space with the label `new` in place of `old`. The parameter space has no label.
fn relabeled(space: &Space, old: Name, new: Name) -> Result<Space> {
    if space.name() == old && space != &Space::PARAMETERS {
        return Ok(space.renamed(new)?);
    }
    Ok(space.clone())
}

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

pub(super) fn endpoint(pair: &Pair, side: Side) -> &Space {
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
        let (i, x) = super::pivot(atom, side)?;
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
        let mut guards = std::collections::BTreeMap::new();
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

    pub(super) fn require_tuples(&self) -> Result<()> {
        if self.0.contains_key(&Space::PARAMETERS) {
            return Err(invalid("a parameter context cannot be a relation endpoint"));
        }
        Ok(())
    }

    /// Split each anonymous pair space back into its original endpoints.
    pub fn unwrap(&self) -> Result<Relation> {
        self.unpack(None)
    }

    pub(super) fn unpack(&self, original: Option<&Self>) -> Result<Relation> {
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

    /// Keep the axis, restricting its coordinate to a constant value.
    pub fn fix(&self, axis: usize, value: impl Into<Int>) -> Result<Self> {
        let value = Affine::constant(value);
        self.map_pieces(|space, f| {
            if axis >= space.arity() {
                return Err(invalid("axis outside tuple"));
            }
            let distance = Affine::variable(Side::Input.var(axis)) - value.clone();
            Ok((space.clone(), where_signs(f, [(distance, Sign::Zero)])?))
        })
    }

    /// Give one tuple a new label. Equal destination spaces merge by union.
    pub fn rename(&self, old: Name, new: Name) -> Result<Self> {
        self.map_pieces(|space, f| Ok((relabeled(space, old, new)?, f.clone())))
    }

    /// Existentially quantify one coordinate in every tuple.
    pub fn project(&self, axis: usize) -> Result<Self> {
        self.map_pieces(|space, f| {
            let n = space.arity();
            if axis >= n {
                return Err(invalid("projection axis outside tuple"));
            }
            let kept: Vec<_> = (0..n).filter(|&i| i != axis).map(Some).collect();
            Ok((space.with_arity(n - 1)?, select(f, Side::Input, n, &kept)?))
        })
    }

    /// Coordinate `i` of the result is the old coordinate `axes[i]`, or any integer for `None`.
    /// An old coordinate occurs at most once; one that does not occur is projected out.
    ///
    /// ```
    /// use icosa::Set;
    /// let points: Set = "{ [i,j,k] : 0 <= i < j < k < 9 }".parse()?;
    /// let expected: Set = "{ [k,x,i] : 0 <= i and i + 2 <= k < 9 }".parse()?;
    /// assert!(points.select(&[Some(2), None, Some(0)])?.is_equal(&expected)?);
    /// # Ok::<(), icosa::Error>(())
    /// ```
    pub fn select(&self, axes: &[Option<usize>]) -> Result<Self> {
        self.require_tuples()?;
        self.map_pieces(|space, f| {
            Ok((space.with_arity(axes.len())?, select(f, Side::Input, space.arity(), axes)?))
        })
    }

    /// Whether the set has at most one point at each parameter valuation.
    pub fn is_singleton(&self) -> Result<bool> {
        let graph = self.map_pieces(|space, f| {
            Ok(((Space::SCALAR, space.clone()), rename(f, Side::Input, Side::Output)))
        })?;
        graph.is_single_valued()
    }

    /// Output coordinate `i` takes the old coordinate `order[i]`.
    pub fn permute(&self, order: &[usize]) -> Result<Self> {
        let mut sorted = order.to_vec();
        sorted.sort_unstable();
        if !sorted.into_iter().eq(0..order.len()) {
            return Err(invalid("expected a permutation"));
        }
        if self.spaces().any(|space| space.arity() != order.len()) {
            return Err(invalid("permutation arity mismatch"));
        }
        self.select(&order.iter().copied().map(Some).collect::<Vec<_>>())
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

    /// Give one tuple a new label on the input side, the output side or both.
    /// Equal destination pairs merge by union.
    pub fn rename(&self, old: Name, new: Name, input: bool, output: bool) -> Result<Self> {
        let label = |space: &Space, apply: bool| {
            if apply { relabeled(space, old, new) } else { Ok(space.clone()) }
        };
        self.map_pieces(|(a, b), f| Ok(((label(a, input)?, label(b, output)?), f.clone())))
    }

    /// Name every input tuple `input` and every output tuple `output`.
    /// Equal destination pairs merge by union.
    pub fn relabel(&self, input: Name, output: Name) -> Result<Self> {
        self.map_pieces(|(a, b), f| Ok(((a.renamed(input)?, b.renamed(output)?), f.clone())))
    }

    /// The pairs on the listed input and output coordinates, in order. The other coordinates
    /// are projected out.
    ///
    /// ```
    /// use icosa::Relation;
    /// let read: Relation = "{ [t,i] -> [s,j] : 0 <= s < t < 9 and j = i }".parse()?;
    /// let expected: Relation = "{ [t] -> [s] : 0 <= s < t < 9 }".parse()?;
    /// assert!(read.keep_axes(&[0], &[0])?.is_equal(&expected)?);
    /// # Ok::<(), icosa::Error>(())
    /// ```
    pub fn keep_axes(&self, inputs: &[usize], outputs: &[usize]) -> Result<Self> {
        let kept = |axes: &[usize]| axes.iter().copied().map(Some).collect::<Vec<_>>();
        let (inputs, outputs) = (kept(inputs), kept(outputs));
        let projected = self.map_pieces(|(a, b), f| {
            let f = select(f, Side::Output, b.arity(), &outputs)?;
            let f = select(&f, Side::Input, a.arity(), &inputs)?;
            Ok(((a.with_arity(inputs.len())?, b.with_arity(outputs.len())?), f))
        })?;
        Ok(projected.each(Formula::absorb))
    }

    /// The pairs where, for each `(i, j, order)`, input coordinate `i` compares as `order` with
    /// output coordinate `j`.
    ///
    /// ```
    /// use icosa::Relation;
    /// use std::cmp::Ordering;
    /// let read: Relation = "{ A[t] -> B[s] : 0 <= s <= t < 9 }".parse()?;
    /// let expected: Relation = "{ A[t] -> B[s] : 0 <= s < t < 9 }".parse()?;
    /// assert!(read.compare(&[(0, 0, Ordering::Greater)])?.is_equal(&expected)?);
    /// # Ok::<(), icosa::Error>(())
    /// ```
    pub fn compare(&self, axes: &[(usize, usize, Ordering)]) -> Result<Self> {
        let compared = self.refine(|(a, b), f| {
            if axes.iter().any(|&(i, j, _)| i >= a.arity() || j >= b.arity()) {
                return Err(invalid("axis outside tuple"));
            }
            let guard = Formula::all(axes.iter().map(|&(i, j, order)| {
                let (x, y) = (Side::Input.var(i), Side::Output.var(j));
                let gap = Affine::variable(y) - Affine::variable(x);
                match order {
                    Ordering::Less => Sign::Positive.test(gap),
                    Ordering::Equal => Sign::Zero.test(-gap),
                    Ordering::Greater => Sign::Negative.test(gap),
                }
            }));
            if f.implies_guard(&guard) {
                Ok(f.clone())
            } else if guard.separated_by_bounds(f)? {
                Ok(Formula::default())
            } else {
                f.and(&guard)
            }
        })?;
        Ok(compared.canonical())
    }

    /// The pairs `(x, y)` where an output of `x` is lexicographically before an output of `y`
    /// in `other`. All outputs have one dimension.
    pub fn lex_less_than(&self, other: &Self) -> Result<Self> {
        let order = self.range()?.lex_less_than(&other.range()?)?;
        self.then(&order)?.then(&other.reverse())
    }

    /// Each input with the lexicographically next input that shares an output with it, where
    /// two inputs share at most one output: the order of the writes of one storage cell.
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

    /// Whether the two points of every pair have the same coordinates, whatever their names.
    pub fn same_coordinates(&self) -> Result<bool> {
        for (a, b, part) in self.by_space() {
            let pairs: Vec<_> = (0..a.arity()).map(|i| (i, i)).collect();
            if a.arity() != b.arity() || part.equal_coordinates(&pairs)?.contains(&false) {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// The output set for each input, with input coordinates named as parameters.
    /// All pieces must have the same input space. Names are in coordinate order
    /// and must be fresh. Distinct output spaces stay distinct.
    ///
    /// ```
    /// let map: icosa::Relation = "{ A[i] -> B[j] : 0 <= j < i }".parse()?;
    /// let sizes = map.fibers(&["k".into()])?.cardinality()?;
    /// let params = icosa::Values::from([("k".into(), 5.into())]);
    /// assert_eq!(sizes.evaluate(&params)?, 5.into());
    /// # Ok::<(), icosa::Error>(())
    /// ```
    pub fn fibers(&self, inputs: &[Name]) -> Result<Set> {
        let mut parameters = self.1.clone();
        super::include_params(&mut parameters, inputs);
        if inputs.contains(&Name::ANONYMOUS) || parameters.len() != self.1.len() + inputs.len() {
            return Err(invalid("expected distinct fresh input names"));
        }
        let mut out = Union(Pieces::new(), parameters);
        let Some((source, _)) = self.0.keys().next() else { return Ok(out) };
        if source.arity() != inputs.len() {
            return Err(invalid("expected one name per input coordinate"));
        }
        let mut visits = Traversal::default();
        for ((a, b), f) in &self.0 {
            visits.add(f.clauses().len().max(1))?;
            if a != source {
                return Err(invalid("expected one input space"));
            }
            let fiber = f.rename(|x| match x {
                Var::Input(i) => Var::Parameter(inputs[usize::from(i)]),
                Var::Output(i) => Var::Input(i),
                _ => x,
            });
            out.0.insert(b.clone(), fiber.ordered());
        }
        Ok(out)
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
    pub(super) fn project_endpoint(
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

    pub(super) fn restrict_with<'a>(
        &self,
        source: &Set,
        parameters: &[Name],
        output: impl Fn(&Space) -> Option<Cow<'a, Formula>> + Sync,
    ) -> Result<Self> {
        let input = super::lookup(&source.0, self.0.len())?;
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
            for (c, g) in super::outputs_from(&other.0, a) {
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

    /// For each zero-based (input, output) pair, test equality on every point
    /// of every piece, for all parameter values. Results follow the request
    /// order, including duplicates. An empty relation satisfies every equality.
    ///
    /// Indices refer to flattened coordinates, independently of tuple names.
    /// Each index must exist in every declared space, including empty ones.
    /// A relation without any declared spaces has no index restrictions.
    ///
    /// ```
    /// use icosa::Relation;
    /// let r: Relation = "{ [i,j,k] -> [u,v] : 0 <= i < 64 and j >= 0
    ///                      and u = j and i <= v <= i+1 }".parse()?;
    /// assert_eq!(r.equal_coordinates(&[(1, 0), (0, 1)])?, [true, false]);
    /// # Ok::<(), icosa::Error>(())
    /// ```
    pub fn equal_coordinates(&self, pairs: &[(usize, usize)]) -> Result<Vec<bool>> {
        let mut visits = Traversal::default();
        visits.add(pairs.len())?;
        if pairs.is_empty() || self.0.is_empty() {
            return Ok(vec![true; pairs.len()]);
        }
        let (input, output) = pairs.iter().fold((0, 0), |(x, y), &(a, b)| (x.max(a), y.max(b)));
        // Validate the whole signature before an early counterexample can end the search.
        for (a, b) in self.0.keys() {
            visits.step()?;
            if input >= a.arity() || output >= b.arity() {
                return Err(invalid("axis outside tuple"));
            }
        }
        let names: Vec<_> =
            pairs.iter().map(|&(i, j)| (Side::Input.var(i), Side::Output.var(j))).collect();
        let mut equal = vec![true; pairs.len()];
        for formula in self.0.values() {
            formula.refine_equalities(&names, &mut equal, &mut visits)?;
            if !equal.contains(&true) {
                break;
            }
        }
        Ok(equal)
    }

    /// All output minus input vectors. The endpoints must share a tuple space.
    pub fn deltas(&self) -> Result<Set> {
        self.map_pieces(|(a, b), f| {
            if a != b {
                return Err(invalid("different endpoint spaces"));
            }
            let translated = f.replace(|x| match x {
                Var::Output(i) => Affine::variable(x) + Affine::variable(Var::Input(i)),
                _ => Affine::variable(x),
            });
            let delta = translated.project(Side::Input.vars(a.arity()))?;
            Ok((a.clone(), rename(&delta, Side::Output, Side::Input)))
        })
    }

    /// Select a partial function. Distinct output spaces must have disjoint inputs.
    /// Returns [`Error::Unbounded`] if a nonempty fiber has no minimum.
    pub fn lex_min(&self) -> Result<Piecewise> {
        self.optimum(true)
    }

    /// Like [`Self::lex_min`], with the reverse order.
    pub fn lex_max(&self) -> Result<Piecewise> {
        self.optimum(false)
    }

    fn optimum(&self, first: bool) -> Result<Piecewise> {
        let graph = self.extreme(first, true)?;
        // Each pair of spaces already has one output per input.
        let unique = graph.disjoint_spaces(Side::Output)?;
        Piecewise::proved(graph, unique)
    }
}

/// A partial piecewise quasi-affine function represented by its exact graph.
/// The graph can contain floors, parameter guards and disjoint residue classes.
#[derive(Clone, Debug)]
pub struct Piecewise(pub(super) Relation);

impl Piecewise {
    pub fn new(graph: Relation) -> Result<Self> {
        let unique = graph.is_single_valued()?;
        Self::proved(graph, unique)
    }

    fn proved(graph: Relation, unique: bool) -> Result<Self> {
        if unique { Ok(Self(graph)) } else { Err(invalid("multi-valued function")) }
    }

    /// Borrow the exact graph, including its parameter and tuple declarations.
    pub fn graph(&self) -> &Relation {
        &self.0
    }

    /// Consume the function and return its graph without cloning the relation.
    pub fn into_graph(self) -> Relation {
        self.0
    }

    pub fn then(&self, next: &Self) -> Result<Self> {
        Ok(Self(self.0.then(&next.0)?))
    }
    pub fn evaluate(&self, input: &Point, params: &Values) -> Result<Option<Point>> {
        if input.coordinates.len() != input.space.arity() {
            return Err(invalid("point arity mismatch"));
        }
        let fixed = Formula::all(coordinates(input, Side::Input));
        for ((a, b), f) in &self.0.0 {
            if a == &input.space
                && let Some(values) = bind(f, params)?.and(&fixed)?.sample()?
            {
                return Ok(Some(Point::from_values(b, Side::Output, &values)));
            }
        }
        Ok(None)
    }
}

fn determined(f: &Formula, side: Side, n: usize) -> bool {
    let Some((row, rest)) = f.clauses().split_first() else { return true };
    // A common defining equality survives arbitrary unions of guards.
    if (0..n).all(|i| {
        row.iter().any(|atom| {
            super::pivot(atom, side).is_some_and(|(j, _)| i == j)
                && rest.iter().all(|r| r.contains(atom))
        })
    }) {
        return true;
    }
    if !rest.is_empty() {
        return false;
    }
    let mut vars = locals(row);
    vars.extend(side.vars(n));
    definitions(row, vars).is_some()
}

fn conflicts(f: &Formula, side: Side, n: usize) -> Result<bool> {
    if let Some(conflict) = f.difference_conflict(|x| side.index(x).is_some(), n)? {
        return Ok(conflict);
    }
    let other = rename(f, side, Side::Temporary);
    f.intersects(&other.and(&lex_less(side, Side::Temporary, n))?)
}

pub(super) fn unique_in_space(f: &Formula, side: Side, n: usize) -> Result<bool> {
    Ok(determined(f, side, n) || !conflicts(f, side, n)?)
}

impl Relation {
    /// Is each input paired with at most one output across all tuple spaces?
    pub fn is_single_valued(&self) -> Result<bool> {
        self.unique(Side::Output)
    }

    /// Is each output paired with at most one input across all tuple spaces?
    pub fn is_injective(&self) -> Result<bool> {
        self.unique(Side::Input)
    }

    // Duplicate only the coordinates being tested. Both witnesses share
    // the other endpoint and parameters, but have independent locals.
    fn unique(&self, side: Side) -> Result<bool> {
        let mut visits = Traversal::default();
        for (pair, f) in &self.0 {
            visits.add(f.clauses().len().max(1))?;
            let n = endpoint(pair, side).arity();
            if !unique_in_space(f, side, n)? {
                return Ok(false);
            }
        }
        self.disjoint_spaces(side)
    }

    // Different tuple spaces are unequal even at identical coordinates.
    // An extremum selected within each space still needs this check.
    fn disjoint_spaces(&self, side: Side) -> Result<bool> {
        if self.0.len() < 2 {
            return Ok(true);
        }
        let mut groups = std::collections::BTreeMap::new();
        let mut visits = Traversal::default();
        for (pair, f) in &self.0 {
            visits.step()?;
            let shared = endpoint(pair, side.opposite());
            let prior = groups.entry(shared).or_insert_with(Vec::<&Formula>::new);
            if !prior.is_empty() {
                let other = rename(f, side, Side::Temporary);
                for g in prior.iter() {
                    visits.step()?;
                    if g.intersects(&other)? {
                        return Ok(false);
                    }
                }
            }
            prior.push(f);
        }
        Ok(true)
    }

    /// Select lexicographic minima independently per source and target space. An input whose
    /// outputs have no minimum is absent.
    pub fn first(&self) -> Result<Self> {
        self.extreme(true, false)
    }

    /// Like [`Self::first`], with the reverse order.
    pub fn last(&self) -> Result<Self> {
        self.extreme(false, false)
    }

    fn extreme(&self, first: bool, require_bound: bool) -> Result<Self> {
        let mut out = self.with_pieces(Pieces::new());
        let mut visits = Traversal::default();
        for (pair @ (_, target), f) in &self.0 {
            visits.add(f.clauses().len().max(1))?;
            let n = target.arity();
            // A clause without a bound matters only where no other clause has a better output.
            // An undecided conflict only costs the search for the optimum.
            let functional = determined(f, Side::Output, n)
                || (f.clauses().len() > 1
                    && optional_proof(conflicts(f, Side::Output, n).map(Some))? == Some(false));
            let selected = if functional {
                f.clone()
            } else {
                let axes: Vec<_> = Side::Output.vars(n).collect();
                f.optimum(&axes, first, require_bound)?
            };
            out.0.insert(pair.clone(), selected);
        }
        Ok(out)
    }
}

/// The least and greatest value of each output axis of a relation, as functions of the input
/// coordinates and the parameters, and whether the box they span is the relation itself.
#[derive(Clone, Debug)]
pub struct Hull {
    lower: Vec<Piecewise>,
    upper: Vec<Piecewise>,
    exact: bool,
}

impl Hull {
    /// The least value of each output axis, a function with one output coordinate.
    pub fn lower(&self) -> &[Piecewise] {
        &self.lower
    }

    /// The greatest value of each output axis.
    pub fn upper(&self) -> &[Piecewise] {
        &self.upper
    }

    /// Whether each pair in the box of the bounds is a pair of the relation.
    pub fn exact(&self) -> bool {
        self.exact
    }
}

impl Relation {
    /// The box hull of each output axis. Every output space has the same arity; distinct output
    /// spaces have disjoint inputs. Returns [`crate::Error::Unbounded`] if an axis has no bound
    /// at some input.
    pub fn hull(&self) -> Result<Hull> {
        let mut arities = self.0.keys().map(|(_, b)| b.arity());
        let n = arities.next().unwrap_or(0);
        if arities.any(|m| m != n) {
            return Err(invalid("hull of output spaces with different arities"));
        }
        let (mut lower, mut upper) = (Vec::with_capacity(n), Vec::with_capacity(n));
        // The box starts as every output at each input of the relation; each axis then
        // narrows it to its bounds. Starting from the relation itself would make it exact.
        let mut hull =
            self.map_pieces(|key, f| Ok((key.clone(), f.clone().project(Side::Output.vars(n))?)))?;
        let (low, high) = (Var::Temporary(0), Var::Temporary(1));
        for j in 0..n {
            let axis = Side::Output.var(j);
            let column = self
                .map_pieces(|key, f| Ok((one_axis(key)?, axis_values(f, Side::Output, n, j)?)))?;
            let (least, greatest) = (column.lex_min()?, column.lex_max()?);
            for (key, f) in &mut hull.0 {
                let narrow = one_axis(key)?;
                let bound = |graph: &Piecewise, x| {
                    let values = graph.graph().0.get(&narrow);
                    values.map_or_else(Formula::default, |f| replaced(f, OUTPUT, x))
                };
                let between = Formula::all([
                    Atom::ge(Affine::variable(axis) - Affine::variable(low)),
                    Atom::ge(Affine::variable(high) - Affine::variable(axis)),
                ]);
                let spanned = bound(&least, low)
                    .and(&bound(&greatest, high))?
                    .and(&between)?
                    .project([low, high])?;
                *f = f.and(&spanned)?;
            }
            lower.push(least);
            upper.push(greatest);
        }
        let exact = hull.is_subset(self)?;
        Ok(Hull { lower, upper, exact })
    }
}

/// The one output coordinate of a scalar function or of the values of an axis.
pub(super) const OUTPUT: Var = Var::Output(0);

/// The values that one of the `arity` coordinates of `side` takes, as [`OUTPUT`].
pub(super) fn axis_values(f: &Formula, side: Side, arity: usize, axis: usize) -> Result<Formula> {
    let x = side.var(axis);
    let values = f.clone().project(side.vars(arity).filter(|&v| v != x))?;
    Ok(replaced(&values, x, OUTPUT))
}

/// The formula with the variable `new` in place of `old`.
pub(super) fn replaced(f: &Formula, old: Var, new: Var) -> Formula {
    f.rename(|x| if x == old { new } else { x })
}

/// The pair of spaces with a one-dimensional output of the same name.
fn one_axis((a, b): &Pair) -> Result<Pair> {
    Ok((a.clone(), b.with_arity(1)?))
}
