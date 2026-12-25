use super::{
    Error, Int, PiecewisePolynomial, Result, Set, Values, check_moments, parameter, total,
};
use crate::{at, grid, stops};
use icosa::{Request, optimization::Rational};
use num_integer::Integer;

fn check_terms(mixed: &PiecewisePolynomial, p: &Values, sum: &Int) -> Result<()> {
    let mut hits = 0;
    for (guard, value) in mixed.pieces() {
        if guard.count(p)? == Int::from(1) {
            hits += 1;
            let mut expanded = Rational::from_integer(Int::ZERO);
            for (c, factors) in value.terms() {
                let mut term = c.clone();
                for (f, d) in factors {
                    term *= f.evaluate(p)?.div_floor(d);
                }
                expanded += term;
            }
            assert_eq!(expanded, Rational::from_integer(sum.clone()));
        }
    }
    assert!(hits <= 1);
    Ok(())
}

#[test]
fn shared_parameter_products_keep_exact_terms_and_disjoint_guards() -> Result<()> {
    let set: Set = "[N]->{T[x,u,y,v]:0<=x<=y<=N and 0<=u<=v<=N and N<=12}".parse()?;
    let points = |[n]: [i64; 1]| {
        grid([0..=n, 0..=n, 0..=n, 0..=n], |[x, u, y, v]| x <= y && u <= v && n <= 12)
    };
    check_moments(&set, &[&[], &[0, 0, 3]], (-1..=13).map(|n| [("N", n)]), points)?;
    let mixed = set.moment(&[0, 0, 3])?;
    for n in -1..=13 {
        check_terms(&mixed, &parameter(n), &total(&points([n]), &[0, 0, 3]))?;
    }
    assert_eq!(set.cardinality()?.maximum()?, (91 * 91).into());
    Ok(())
}

#[test]
fn independent_blocks_share_limits_and_validate_all_fibers() -> Result<()> {
    let set: Set = "[N]->{T[x,y,u,v]:0<=x<=y<=N and 0<=u<=v<=N}".parse()?;
    let request = Request::default();
    request.run(|| set.cardinality())?;
    stops(request.total() - 1, || set.cardinality());
    let infinite: Set = "{T[x,y]:-1<=x<=1 and y>=0}".parse()?;
    assert!(matches!(infinite.moment(&[0]), Err(Error::Unbounded)));
    let empty: Set = "{T[x,y]: 0<=x<=1 and 2*x=1 and y>=0}".parse()?;
    assert_eq!(empty.count(&Values::new())?, Int::ZERO);
    Ok(())
}

#[test]
fn equality_quotients_keep_divisibility_in_signed_moments() -> Result<()> {
    let section: Set = "[N]->{T[x,y,z]:2*x+3*y=N and 5*z=2*y+1 and -10<=y<=10}".parse()?;
    check_moments(&section, &[&[0, 1, 2]], (-20..=20).map(|n| [("N", n)]), |[n]| {
        grid([-25..=25, -10..=10, -4..=5], |[x, y, z]| 2 * x + 3 * y == n && 5 * z == 2 * y + 1)
    })
}

#[test]
fn overlapping_weights_on_two_parameter_intervals() -> Result<()> {
    let domain: Set = "[N,M]->{T[i,j,k]:exists(x,y:-3<=x<=5 and -5<=y<=2 and 8*x-6*y=i and i<=N)
        and -3<=j<=4 and -2<=k<=5 and j+7*k<=M and (j+k)%4=0}"
        .parse()?;
    let weights = "{T[i,j,k]->[i-2*j+3*k+1]}".parse()?;
    let sum = domain.weighted(&weights)?;
    let visible: std::collections::BTreeSet<_> =
        (-3..=5).flat_map(|x| (-5..=2).map(move |y| 8 * x - 6 * y)).collect();
    for (n, m) in [(-40, 0), (-36, -17), (0, 0), (9, 13), (70, 39)] {
        let points = grid([-36..=n, -3..=4, -2..=5], |[i, j, k]| {
            visible.contains(&i) && j + 7 * k <= m && (j + k) % 4 == 0
        });
        let expected: i64 = points.iter().map(|[i, j, k]| i - 2 * j + 3 * k + 1).sum();
        assert_eq!(sum.evaluate(&at([("N", n), ("M", m)]))?, expected.into());
    }
    Ok(())
}
