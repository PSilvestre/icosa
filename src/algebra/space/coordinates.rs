//! Operations on the coordinates of sets and relations: selection, comparison and differences.
use super::{
    Pieces, Relation, Set, Side, Sign, Union, include_params, parameter, rename, where_signs,
};
use crate::algebra::Space;
use crate::name::Var;
use crate::runtime::Traversal;
use crate::solver::Formula;
use crate::{Affine, Int, Name, Result, invalid};
use std::cmp::Ordering;
use std::collections::BTreeMap;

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

impl Set {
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

    /// Substitute an affine expression of parameters for a parameter, once, in every piece.
    /// Parameters in the replacement remain free.
    pub fn substitute(&self, name: Name, replacement: &Affine) -> Result<Self> {
        if replacement.variables().any(|x| parameter(x).is_none()) {
            return Err(invalid("expected an expression of parameters"));
        }
        let x = Var::Parameter(name);
        let mut out =
            self.map_pieces(|space, f| Ok((space.clone(), f.substitute(x, replacement))))?;
        if out.1.binary_search(&name).is_ok() {
            out.1.retain(|&p| p != name || replacement.contains(x));
            let added: Vec<_> = replacement.parameters().map(|(p, _)| p).collect();
            include_params(&mut out.1, &added);
        }
        Ok(out)
    }

    /// Restrict parameter valuations to the anonymous zero-dimensional set
    /// `context`. Parameters stay symbolic. Use [`Self::bind`] to substitute values.
    pub fn assuming(&self, context: &Self) -> Result<Self> {
        let guard = context.parameter_guard()?;
        self.transform(&context.1, |_, f| Some(f.and(&guard)))
    }

    /// The points for each value of the listed parameters, in order, which become an anonymous
    /// input tuple. The inverse of [`Relation::fibers`]: the domain of the result has the
    /// values with a point, and its range projects these parameters out.
    ///
    /// ```
    /// use icosa::{Relation, Set};
    /// let busy: Set = "[t] -> { A[i] : 0 <= i < t <= 3 }".parse()?;
    /// let by_time = busy.by_parameters(&["t".into()])?;
    /// assert!(by_time.is_equal(&"{ [t] -> A[i] : 0 <= i < t <= 3 }".parse()?)?);
    /// assert!(by_time.domain()?.is_equal(&"{ [t] : 1 <= t <= 3 }".parse()?)?);
    /// assert!(by_time.fibers(&["t".into()])?.is_equal(&busy)?);
    /// # Ok::<(), icosa::Error>(())
    /// ```
    pub fn by_parameters(&self, names: &[Name]) -> Result<Relation> {
        self.require_tuples()?;
        let source = Space::tuple(Name::ANONYMOUS, names.len())?;
        let positions: BTreeMap<_, _> = names.iter().copied().zip(0..).collect();
        if positions.len() != names.len() {
            return Err(invalid("expected distinct parameter names"));
        }
        let mut visits = Traversal::default();
        let mut pieces = Pieces::new();
        for (target, f) in &self.0 {
            visits.add(f.clauses().len().max(1))?;
            let graph = f.rename(|x| match x {
                Var::Input(i) => Var::Output(i),
                Var::Parameter(name) => positions.get(&name).map_or(x, |&i| Side::Input.var(i)),
                _ => x,
            });
            pieces.insert((source.clone(), target.clone()), graph.ordered());
        }
        let parameters = self.1.iter().copied().filter(|name| !positions.contains_key(name));
        Ok(Union(pieces, parameters.collect()))
    }

    fn parameter_guard(&self) -> Result<Formula> {
        if self.0.keys().any(|space| space != &Space::SCALAR && space != &Space::PARAMETERS) {
            return Err(invalid("expected [] as parameter context"));
        }
        let mut guard = Formula::default();
        for f in self.0.values() {
            guard.union(f);
        }
        Ok(guard)
    }
}

impl Relation {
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

    /// Whether the two points of every pair have the same coordinates, whatever their names.
    pub fn same_coordinates(&self) -> Result<bool> {
        for (a, b, part) in self.by_space() {
            if part.is_empty()? {
                continue;
            }
            let pairs: Vec<_> = (0..a.arity()).map(|i| (i, i)).collect();
            if a.arity() != b.arity() || part.equal_coordinates(&pairs)?.contains(&false) {
                return Ok(false);
            }
        }
        Ok(true)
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
        include_params(&mut parameters, inputs);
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
}
