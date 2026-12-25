//! Concrete members: samples, counts and bounded enumeration.
use super::{Relation, Set, Side, Union, append_outputs, bind, parameter_values, rename, witness};
use crate::algebra::{Key, Point, Space};
use crate::name::{Assignment, Var};
use crate::runtime;
use crate::solver::Formula;
use crate::{Affine, Error, Int, LimitReason, Name, Result, Values, invalid};
use num_traits::ToPrimitive;
use std::borrow::Cow;

impl<K: Key> Union<K> {
    /// The first key with a member, and the values of that member.
    fn first_member(&self) -> Result<Option<(&K, Assignment)>> {
        for (key, f) in &self.0 {
            if let Some(values) = f.sample()? {
                return Ok(Some((key, values)));
            }
        }
        Ok(None)
    }
}

impl Set {
    pub fn sample(&self) -> Result<Option<(Point, Values)>> {
        Ok(self.first_member()?.map(|(space, values)| {
            (Point::from_values(space, Side::Input, &values), parameter_values(&values))
        }))
    }

    // Enumerate a bounded parameter context with the ordinary integer scan.
    pub(crate) fn bindings(&self, limit: usize) -> Result<Vec<Values>> {
        let flat = self.parameter_guard()?.rename(|x| match x {
            Var::Parameter(name) => self.1.binary_search(&name).map_or(x, |i| Side::Input.var(i)),
            _ => x,
        });
        Space::tuple(Name::ANONYMOUS, self.1.len())?;
        let points = scan(&flat, self.1.len(), &mut scan_allowance(limit), limit)?;
        Ok(points.into_iter().map(|point| self.1.iter().copied().zip(point).collect()).collect())
    }

    /// Count distinct points at one parameter binding. A missing free
    /// parameter returns [`Error::Missing`]. For a symbolic count use [`Self::cardinality`].
    pub fn count(&self, params: &Values) -> Result<Int> {
        self.total(params, None)
    }

    /// Sum a coordinate over a fixed fiber, counting overlapping pieces once.
    /// Use [moment](Self::moment) to leave parameters symbolic.
    pub fn sum(&self, axis: usize, params: &Values) -> Result<Int> {
        self.total(params, Some(axis))
    }

    fn total(&self, params: &Values, axis: Option<usize>) -> Result<Int> {
        let mut result = Int::default();
        for (space, f) in &self.0 {
            let n = space.arity();
            if axis.is_some_and(|i| i >= n) {
                return Err(invalid("sum axis outside tuple"));
            }
            let names: Vec<_> = Side::Input.vars(n).collect();
            let sum = axis.map(|i| names[i]);
            result += crate::solver::count::total(bind(f, params)?.as_ref(), &names, sum)?;
        }
        Ok(result)
    }

    /// Enumerate only after fixing parameters. Limit both output and scanned coordinates.
    pub fn points(&self, params: &Values, limit: usize) -> Result<Vec<Point>> {
        let mut out = Vec::new();
        let mut work = scan_allowance(limit);
        for (space, f) in &self.0 {
            let left = limit - out.len();
            let fixed = bind(f, params)?;
            for coordinates in scan(&fixed, space.arity(), &mut work, left)? {
                out.push(Point { space: space.clone(), coordinates });
            }
        }
        Ok(out)
    }

    /// One lexicographic minimum per nonempty tuple space at fixed parameters.
    pub fn lex_min(&self, params: &Values) -> Result<Vec<Point>> {
        let minima = runtime::map(self.0.iter(), |(space, f)| {
            let axes: Vec<_> = Side::Input.vars(space.arity()).collect();
            let coordinates = bind(f, params)?.lex_min(&axes)?;
            Ok(coordinates.map(|coordinates| Point { space: space.clone(), coordinates }))
        })?;
        Ok(minima.into_iter().flatten().collect())
    }
}

/// The candidate coordinates that a scan for `limit` points inspects at most.
pub(in crate::algebra) fn scan_allowance(limit: usize) -> usize {
    limit.saturating_mul(64).max(1024)
}

/// The points of `f` over the first `arity` inputs, at most `limit` of them.
pub(in crate::algebra) fn scan(
    f: &Formula,
    arity: usize,
    work: &mut usize,
    limit: usize,
) -> Result<Vec<Vec<Int>>> {
    let mut points = Vec::new();
    enumerate(f, arity, &mut Vec::new(), work, &mut points, limit)?;
    Ok(points)
}

/// Append the points of `f` over the first `arity` inputs, at most `limit` of them.
fn enumerate(
    f: &Formula,
    arity: usize,
    prefix: &mut Vec<Int>,
    work: &mut usize,
    out: &mut Vec<Vec<Int>>,
    limit: usize,
) -> Result<()> {
    fn emit(out: &mut Vec<Vec<Int>>, point: &[Int], limit: usize) -> Result<()> {
        if out.len() == limit {
            return Err(Error::Limit(LimitReason::Points));
        }
        out.push(point.to_vec());
        Ok(())
    }

    let i = prefix.len();
    if i == arity {
        if f.sample()?.is_some() {
            emit(out, prefix, limit)?;
        }
        return Ok(());
    }
    let x = Side::Input.var(i);
    let test = if i + 1 == arity { f.univariate_test(x) } else { None };
    let projected = if test.is_some() {
        Cow::Borrowed(f)
    } else {
        Cow::Owned(f.clone().project(Side::Input.vars(arity).skip(i + 1))?)
    };
    let Some(range) = projected.image_bounds(&Affine::variable(x))? else { return Ok(()) };
    let (lo, hi) = range.min.zip(range.max).ok_or(Error::Unbounded)?;
    let step = projected.stride(x);
    let size = ((&hi - &lo) / &step + Int::from(1))
        .to_usize()
        .ok_or(Error::Limit(LimitReason::ScanRange))?;
    *work = work.checked_sub(size).ok_or(Error::Limit(LimitReason::ScanRange))?;
    for delta in 0..size {
        crate::runtime::charge(crate::Work::Scan)?;
        let value = &lo + &step * Int::from(delta);
        if let Some(test) = &test {
            if !test(&value) {
                continue;
            }
            crate::runtime::charge(crate::Work::Sample)?;
            prefix.push(value);
            emit(out, prefix, limit)?;
        } else {
            let fixed = f.substitute(x, &Affine::constant(value.clone()));
            prefix.push(value);
            enumerate(&fixed, arity, prefix, work, out, limit)?;
        }
        prefix.pop();
    }
    Ok(())
}

impl Relation {
    /// Does some parameter valuation admit a pair (x, x)? Both endpoints
    /// must have the same tuple space, including names and wrapping.
    pub fn has_fixed_point(&self) -> Result<bool> {
        for ((source, target), pairs) in &self.0 {
            // Identify the output coordinates with the inputs directly.
            if source == target && rename(pairs, Side::Output, Side::Input).sample()?.is_some() {
                return Ok(true);
            }
        }
        Ok(false)
    }

    pub fn sample(&self) -> Result<Option<(Point, Point, Values)>> {
        Ok(self.first_member()?.map(|((a, b), values)| witness(a, b, &values)))
    }

    /// Enumerate pairs with parameter values fixed, up to a hard output limit.
    /// Every pair of spaces shares the limit on scanned coordinates.
    pub fn pairs(&self, params: &Values, limit: usize) -> Result<Vec<(Point, Point)>> {
        let mut result = Vec::new();
        let mut work = scan_allowance(limit);
        for ((left, right), formula) in &self.0 {
            let (n, m) = (left.arity(), right.arity());
            Space::tuple(Name::ANONYMOUS, n + m)?;
            let flat = append_outputs(&*bind(formula, params)?, Side::Input, n);
            for mut coordinates in scan(&flat, n + m, &mut work, limit - result.len())? {
                let target = coordinates.split_off(n);
                result.push((
                    Point { space: left.clone(), coordinates },
                    Point { space: right.clone(), coordinates: target },
                ));
            }
        }
        Ok(result)
    }
}
