//! Certify optima by ruling out integer improvements at fixed parameters.
//! For constraints A x + b >= 0 let s = A x + b. An improving step d
//! needs A d >= -s. Upper bounds on s therefore give a relaxation of
//! the step problem independent of b, even when b contains parameters.
use super::{Answer, Region, ordered};
use crate::linear::integer::IntegerProgram;
use crate::matrix::{dot, negate, unit};
use crate::{Error, Int, LimitReason, Optimum, Result};
use num_traits::{One, Signed};

type Row = Vec<Int>;
type Caps = Vec<Option<Int>>;

// Try unit steps first. Otherwise require the first changed output to decrease
// by at least one, leaving hidden coordinates unrestricted. A short step blocks
// few points, so take one with the least sum of absolute coordinates.
fn improvement(normals: &[&[Int]], n: usize, outputs: usize, caps: &Caps) -> Result<Option<Row>> {
    let backward = |j: usize| negate(&unit(n, j));
    for j in (0..outputs).rev() {
        if normals.iter().zip(caps).all(|(a, c)| c.as_ref().is_none_or(|v| v >= &a[j])) {
            return Ok(Some(backward(j)));
        }
    }
    // Write the step as the difference of two nonnegative vectors.
    let split = |sign: Int, a: &[Int], constant: Int| -> Row {
        let forward = a.iter().map(|x| x * &sign);
        forward.clone().chain(forward.map(|x| -x)).chain([constant]).collect()
    };
    let capped = normals.iter().zip(caps);
    let capped = capped.filter_map(|(a, cap)| Some(split(Int::one(), a, cap.clone()?)));
    let mut rows: Vec<Row> = (0..2 * n).map(|j| unit(2 * n + 1, j)).chain(capped).collect();
    // Break output ties by minimizing the nonnegative slack vector.
    // Its minimum exists even for unbounded hidden coordinates. Witnesses
    // with identical slacks will always choose the same branch below.
    let hidden =
        normals.iter().filter(|a| a[outputs..].iter().any(|x| *x != Int::ZERO)).map(|a| negate(a));
    let length = vec![Int::one(); 2 * n];
    for c in (0..outputs).map(backward).chain(hidden) {
        let advance = split(Int::one(), &c, -Int::one());
        let test = rows.iter().cloned().chain([advance]).collect();
        if let Optimum::Finite { point, .. } = IntegerProgram::new(2 * n, test)?.minimum(&length)? {
            let (ahead, behind) = point.split_at(n);
            return Ok(Some(ahead.iter().zip(behind).map(|(x, y)| x - y).collect()));
        }
        rows.extend([Int::one(), -Int::one()].map(|sign| split(sign, &c, Int::ZERO)));
    }
    Ok(None)
}

/// The regions of `parametric_minimum`, where each output has a least value. The columns of a
/// guard after the symbols are all decisions, and an output is the value of its own column.
pub(super) fn solve(rows: &[Row], symbols: usize, n: usize, outputs: usize) -> Result<Vec<Region>> {
    let dim = symbols + n;
    let normals: Vec<_> = rows.iter().map(|r| &r[symbols..dim]).collect();
    let mut pending = vec![(rows.to_vec(), vec![None; rows.len()])];
    let mut regions = vec![];
    let mut budget = 4096usize;
    while let Some((mut guard, caps)) = pending.pop() {
        if matches!(ordered(dim, guard.iter().map(Vec::as_slice), &mut 512)?, Answer::Empty) {
            continue;
        }
        let Some(d) = improvement(&normals, n, outputs, &caps)? else {
            let values = (0..outputs).map(|i| unit(dim + 1, symbols + i)).collect();
            regions.push(Region { guard, values });
            continue;
        };
        let mut blocks = vec![];
        for (j, a) in normals.iter().enumerate() {
            let delta = dot(a, &d);
            if delta.is_negative() {
                blocks.push((j, -delta - 1));
            }
        }
        debug_assert!(!blocks.is_empty(), "each output has a least value");
        // Give each point to its first blocking row. Following branches
        // require all earlier rows to permit this move, so even after
        // projecting out the witnesses their input domains are disjoint.
        for (j, v) in blocks.into_iter().rev() {
            crate::runtime::charge(crate::Work::Elimination, 1)?;
            budget = budget.checked_sub(1).ok_or(Error::Limit(LimitReason::IntegerImprovements))?;
            let mut lower = rows[j].clone();
            lower[dim] -= &v;
            let mut next = guard.clone();
            next.push(negate(&lower));
            let mut caps = caps.clone();
            caps[j] = Some(v);
            pending.push((next, caps));
            lower[dim] -= 1;
            guard.push(lower);
        }
    }
    Ok(regions)
}
