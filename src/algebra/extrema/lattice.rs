//! Sample points outside an affine span or lattice until it encloses the input.
use crate::algebra::{Dim, Key, LinearForm, Pieces, Set, Side, Space, Union};
use crate::name::{Assignment, Var};
use crate::runtime;
use crate::solver::{Atom, Formula, Test};
use crate::{Affine, Int, Matrix, Name, Result, Work, invalid};
use num_integer::Integer;
use num_traits::{One, Zero};
use std::collections::BTreeMap;

/// The smallest arithmetic progression containing the values of a coordinate.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Stride {
    Empty,
    Fixed(Int),
    /// Positive step and least nonnegative offset. The progression may contain holes.
    Periodic {
        step: Int,
        offset: Int,
    },
}

/// Uniform congruence over the parameters and retained coordinates. The numerator
/// uses the parameter order of `support` and input positions in the order retained.
/// Its quotient by the denominator is integral on the support.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FiberStride {
    /// Projection onto the retained axes as a flat tuple, in the caller's order.
    pub support: Set,
    pub numerator: LinearForm,
    pub denominator: Int,
    /// Zero means the quotient is the unique value. Otherwise it is a residue modulo the step.
    pub step: Int,
}

// Seek a counterexample directly in the original formula, including its existential guards.
fn outside(f: &Formula, residual: &Affine, modulus: &Int) -> Result<Option<Assignment>> {
    let test = if modulus.is_zero() {
        Test::Unequal
    } else if modulus.is_one() {
        return Ok(None);
    } else {
        Test::Divisible(modulus.clone(), false)
    };
    f.and(&Formula::all([Atom(residual.clone(), test)]))?.sample()
}

struct Span {
    /// The points of the span. Over the rationals these are equations.
    tests: Vec<Atom>,
    offset: Affine,
    scale: Int,
    step: Int,
}

// The pivot rows of row Hermite form generate exactly the sampled differences.
// Over the rationals only nonpivot columns constrain membership. Over the integers
// each successive pivot must also divide the residual after earlier pivots.
fn span(f: &Formula, vars: &[Var], integral: bool) -> Result<Option<Span>> {
    let Some(origin) = f.sample()? else { return Ok(None) };
    let n = vars.len();
    let anchor: Vec<_> = vars.iter().map(|v| origin.get(v).cloned().unwrap_or_default()).collect();
    let mut basis = Matrix::zeros(0, n);
    'enlarge: loop {
        runtime::charge(Work::Elimination, basis.shape().0.max(1))?;
        let mut rows = basis.rows().peekable();
        let mut residual: Vec<_> = vars
            .iter()
            .zip(&anchor)
            .map(|(&x, a)| Affine::variable(x) - Affine::constant(a.clone()))
            .collect();
        let mut result = Span {
            tests: Vec::new(),
            offset: Affine::default(),
            scale: Int::one(),
            step: Int::ZERO,
        };
        for j in 0..n {
            runtime::check()?;
            let pivot = rows.next_if(|row| !row[j].is_zero());
            let step = pivot.map_or(Int::ZERO, |row| row[j].clone());
            let modulus = &result.scale * &step;
            if integral || pivot.is_none() {
                if let Some(point) = outside(f, &residual[j], &modulus)? {
                    let difference = vars
                        .iter()
                        .zip(&anchor)
                        .map(|(v, a)| point.get(v).cloned().unwrap_or_default() - a);
                    drop(rows);
                    basis.push_row(difference);
                    basis = basis.hermite()?.0;
                    basis.retain_rows(|row| row.iter().any(|x| !x.is_zero()));
                    continue 'enlarge;
                }
            }
            if pivot.is_none() {
                result.tests.push(Atom::eq(residual[j].clone()));
            } else if integral && !modulus.is_one() {
                result.tests.push(Atom(residual[j].clone(), Test::Divisible(modulus, true)));
            }
            if j + 1 == n && integral {
                result.offset =
                    Affine::variable(vars[j]) * result.scale.clone() - residual[j].clone();
                result.step = step;
                break;
            }
            if let Some(row) = pivot {
                // Divide the pivot coordinate by step, then subtract its contribution
                // from each remaining column, keeping one common denominator.
                if row[j + 1..].iter().all(Zero::is_zero) {
                    continue;
                }
                let (head, tail) = residual.split_at_mut(j + 1);
                for (r, c) in tail.iter_mut().zip(&row[j + 1..]) {
                    *r = std::mem::take(r) * step.clone() - head[j].clone() * c.clone();
                }
                result.scale *= step;
            }
        }
        return Ok(Some(result));
    }
}

impl<K: Key> Union<K> {
    /// Integer points of the rational affine hull in each space. Parameters
    /// participate as joint coordinates. Bind them first for a single fiber.
    pub fn affine_hull(&self) -> Result<Self> {
        self.spanned(false)
    }

    /// The smallest affine lattice around the points in each space: equations and strides.
    /// Parameters participate as joint coordinates.
    pub(crate) fn lattice_hull(&self) -> Result<Self> {
        self.spanned(true)
    }

    fn spanned(&self, integral: bool) -> Result<Self> {
        self.refine(|_, f| {
            let vars: Vec<_> = f.names().into_iter().filter(|v| !v.is_local()).collect();
            let span = span(f, &vars, integral)?;
            Ok(span.map_or_else(Formula::default, |span| Formula::all(span.tests)))
        })
    }
}

impl Set {
    fn by_axis<T>(
        &self,
        axis: usize,
        mut query: impl FnMut(&Space, &Formula, Var) -> Result<T>,
    ) -> Result<BTreeMap<Space, T>> {
        self.0
            .iter()
            .map(|(space, f)| {
                runtime::region()?;
                if axis >= space.arity() {
                    return Err(invalid("axis outside tuple"));
                }
                Ok((space.clone(), query(space, f, Side::Input.var(axis))?))
            })
            .collect()
    }

    /// Aggregate over all other coordinates and unbound parameters, independently per space.
    pub fn stride(&self, axis: usize) -> Result<BTreeMap<Space, Stride>> {
        self.by_axis(axis, |_, f, x| {
            let Some(anchor) = f.sample()? else { return Ok(Stride::Empty) };
            let a = anchor.get(&x).cloned().unwrap_or_default();
            let residual = Affine::variable(x) - Affine::constant(a.clone());
            let mut step = Int::ZERO;
            while let Some(point) = outside(f, &residual, &step)? {
                step = step.gcd(&(point.get(&x).cloned().unwrap_or_default() - &a));
            }
            Ok(if step.is_zero() {
                Stride::Fixed(a)
            } else {
                Stride::Periodic { offset: a.mod_floor(&step), step }
            })
        })
    }

    /// Stride of the smallest joint affine lattice on parameters, `keep` and
    /// `axis`. A single fiber can have a larger stride. Empty spaces give `None`.
    pub fn fiber_stride(
        &self,
        axis: usize,
        keep: &[usize],
    ) -> Result<BTreeMap<Space, Option<FiberStride>>> {
        if self.parameters().contains(&Name::ANONYMOUS) {
            return Err(invalid("expected named parameters"));
        }
        let mut positions = BTreeMap::new();
        for (i, &k) in keep.iter().enumerate() {
            if k == axis || positions.insert(k, i).is_some() {
                return Err(invalid("expected distinct axes"));
            }
        }
        self.by_axis(axis, |space, f, x| {
            if positions.last_key_value().is_some_and(|(&k, _)| k >= space.arity()) {
                return Err(invalid("axis outside tuple"));
            }
            let vars: Vec<_> = self
                .parameters()
                .iter()
                .copied()
                .map(Var::Parameter)
                .chain(keep.iter().map(|&k| Side::Input.var(k)))
                .chain([x])
                .collect();
            let Some(s) = span(f, &vars, true)? else { return Ok(None) };
            let flat = Space::tuple(space.name(), space.arity())?;
            let support = self
                .with_pieces(Pieces::from([(flat, f.clone())]))
                .select(&keep.iter().copied().map(Some).collect::<Vec<_>>())?;
            let terms = s
                .offset
                .iter()
                .map(|(v, a)| {
                    let dim = match v {
                        Var::Parameter(p) => {
                            Dim::Param(self.parameters().binary_search(&p).unwrap())
                        }
                        Var::Input(i) => Dim::Input(positions[&usize::from(i)]),
                        _ => {
                            unreachable!("the offset uses only parameters and retained coordinates")
                        }
                    };
                    (dim, a.clone())
                })
                .collect();
            let numerator = LinearForm { constant: s.offset.intercept().clone(), terms };
            Ok(Some(FiberStride { support, numerator, denominator: s.scale, step: s.step }))
        })
    }
}
