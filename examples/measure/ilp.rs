//! Coupled ILPs for comparing one solver call across worker counts.
use icosa::{Int, Result, Simplex};

/// Binary items with three shared capacities.
pub(crate) fn knapsack(n: usize) -> Result<(Simplex, Vec<Int>)> {
    let mut lp = Simplex::new(n);
    for i in 0..n {
        for c in [1, -1] {
            let mut r = vec![Int::from(0); n + 1];
            r[i] = c.into();
            r[n] = Int::from(i32::from(c < 0));
            lp.constrain(&r)?;
        }
    }
    let (rows, obj) = items(n);
    for r in rows {
        lp.constrain(&r)?;
    }
    Ok((lp, obj))
}

fn items(n: usize) -> ([Vec<Int>; 3], Vec<Int>) {
    let mut state = 1_u64;
    let mut coeff = || {
        state = state.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
        1 + i32::try_from((state >> 32) % 31).unwrap()
    };
    let capacities = std::array::from_fn(|_| {
        let mut r: Vec<i32> = (0..n).map(|_| -coeff()).collect();
        r.push(-r.iter().sum::<i32>() / 2);
        r.into_iter().map(Int::from).collect()
    });
    let obj: Vec<_> = (0..n).map(|_| Int::from(coeff())).collect();
    (capacities, obj)
}

pub(crate) fn check_knapsack(point: &[Int], expected: &Int) {
    let (rows, obj) = items(point.len());
    let dot = |row: &[Int]| row.iter().zip(point).map(|(a, b)| a * b).sum::<Int>();
    assert!(point.iter().all(|x| *x == 0.into() || *x == 1.into()));
    assert!(rows.iter().all(|r| dot(r) + &r[point.len()] >= 0.into()));
    assert_eq!(dot(&obj), *expected);
}

/// For each xᵢ ≥ 0, sum(x) + xᵢ ≤ n + 1. Summing proves the all-ones optimum.
pub(crate) fn dense(n: usize) -> Result<(Simplex, Vec<Int>)> {
    let mut lp = Simplex::new(n);
    for i in 0..n {
        let mut v = vec![Int::from(0); n + 1];
        v[i] = 1.into();
        lp.constrain(&v)?;
        v.fill((-1).into());
        v[i] = (-2).into();
        v[n] = (n + 1).into();
        lp.constrain(&v)?;
    }
    Ok((lp, vec![1.into(); n]))
}
