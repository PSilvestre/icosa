use super::{equal, grid, inside, poly, same};
use icosa::runtime::with_budget;
use icosa::{
    Error, Int, Name, Result, Set, Values,
    optimization::{Matrix, Polyhedron, Rational, RationalSet},
};

#[test]
fn homogeneous_image_retries_products_and_sums_before_cancellation() -> Result<()> {
    for k in [Int::from(i64::MAX), Int::from(1) << 121usize] {
        let point = Polyhedron::new(
            2,
            vec![
                vec![1.into(), 0.into(), -&k],
                vec![(-1).into(), 0.into(), k.clone()],
                vec![0.into(), 1.into(), -&k],
                vec![0.into(), (-1).into(), k.clone()],
            ],
        )?;
        let mut map = Matrix::zeros(2, 3);
        map[0].clone_from_slice(&[2.into(), (-2).into(), 7.into()]);
        map[1].clone_from_slice(&[1.into(), 1.into(), -&k]);
        let image = point.image(&map)?.generators()?;
        assert_eq!(image.vertices.len(), 1);
        assert_eq!(image.vertices[0], [Int::from(7).into(), k.into()]);
        assert!(image.rays.is_empty() && image.lines.is_empty());
    }
    Ok(())
}

#[test]
fn signed_cones_match_exhaustive_counts_in_three_dimensions() -> Result<()> {
    let mut seed = 1961_u32;
    let mut next = || {
        seed = seed.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
        i64::from((seed >> 16) % 15) - 7
    };
    for case in 0..128 {
        let mut rows = vec![
            [1, 0, 0, 3],
            [-1, 0, 0, 3],
            [0, 1, 0, 3],
            [0, -1, 0, 3],
            [0, 0, 1, 3],
            [0, 0, -1, 3],
        ];
        for _ in 0..3 {
            rows.push([next(), next(), next(), next() + 2]);
        }
        if case % 3 == 0 {
            rows.push(rows[6].map(|x| -x));
        }
        let expected = grid(3, -3, 3).iter().filter(|p| inside(&rows, p)).count();
        assert_eq!(poly(&rows)?.lattice_count()?, expected.into(), "{rows:?}");
    }
    Ok(())
}

#[test]
fn non_simple_and_lower_dimensional_vertices() -> Result<()> {
    let octahedron: Vec<_> = (0..8)
        .map(|i| [1 - 2 * (i & 1), 1 - 2 * ((i >> 1) & 1), 1 - 2 * ((i >> 2) & 1), 3])
        .collect();
    let segment = [[1, 0, 0], [-1, 0, 7], [1, -1, 0], [-1, 1, 0], [1, 0, 0]];
    for (polyhedron, points) in [
        (poly(&octahedron)?, Ok(63)),
        (poly(&segment)?, Ok(8)),
        (poly(&[[2, 0, -1], [-2, 0, 1]])?, Ok(0)),
        (poly(&[[2, 0, -1]])?, Err(Error::Unbounded)),
        (poly(&[[2, -1], [-2, 1]])?, Ok(0)),
        (Polyhedron::new(0, vec![])?, Ok(1)),
        (poly(&[[-1]])?, Ok(0)),
    ] {
        assert_eq!(polyhedron.lattice_count(), points.map(Int::from), "{polyhedron:?}");
    }
    Ok(())
}

#[test]
fn billion_scale_simplex_and_large_determinants() -> Result<()> {
    let n = 1_000_000_000i64;
    let simplex = poly(&[
        [1, 0, 0, 0, 0],
        [0, 1, 0, 0, 0],
        [0, 0, 1, 0, 0],
        [0, 0, 0, 1, 0],
        [-1, -1, -1, -1, n],
    ])?;
    let expected = (1..=4).fold(Int::from(1), |s, i| s * (n + i)) / 24;
    assert!(with_budget(1, || simplex.lattice_count())?.is_none());
    assert_eq!(simplex.lattice_count()?, expected);
    let d = 1_000_003;
    let pyramid = poly(&[[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [-1, -1, -d, 10 * d]])?;
    let expected = (0..=10).map(|i| (d * i + 1) * (d * i + 2) / 2).sum::<i64>();
    assert_eq!(pyramid.lattice_count()?, expected.into());
    Ok(())
}

#[test]
fn a_symbolic_cone_handles_trillion_scale_parameters() -> Result<()> {
    let d = 1_000_003_i64;
    let set: Set = format!("[N]->{{T[i,j,k]: i>=0 and j>=0 and k>=0 and i+j+{d}k<=N}}").parse()?;
    let count = set.cardinality()?;
    for n in [-33, 0, 1, d - 1, d, d + 1, 3 * d + 100, 1_000_000_000_000] {
        let params = Values::from([("N".into(), n.into())]);
        // Sum (n-k*d+1)(n-k*d+2)/2 over all feasible k.
        let k = Int::from(n.div_euclid(d));
        let size = &k + 1;
        let a = Int::from(n + 1);
        let expected = (&size * &a * (&a + 1) - (&a * 2 + 1) * d * &size * &k / 2
            + &k * (&k * 2 + 1) * &size * d * d / 6)
            / 2;
        assert_eq!(count.evaluate(&params)?, expected);
        assert_eq!(set.count(&params)?, expected);
    }
    Ok(())
}

#[test]
fn chamber_boundaries_and_lifted_congruences_count_once() -> Result<()> {
    for guard in ["257i+3j+2k<=N", "(i+j+k-N)%257=0", "257i+j+k=N", "257i+3j-2k!=N"] {
        let set: Set =
            format!("[N,M]->{{[i,j,k] : -1<=i<=1 and M<=j<=2 and 0<=k<=2 and {guard}}}").parse()?;
        let count = set.cardinality()?;
        for n in [-258, -257, -255, -1, 0, 1, 3, 256, 257, 262, 600] {
            for m in [-1, 1, 2, 3] {
                let params = Values::from([("N".into(), n.into()), ("M".into(), m.into())]);
                let expected = Int::from(set.points(&params, 1000)?.len());
                assert_eq!(count.evaluate(&params)?, expected, "{guard} {params:?}");
            }
        }
    }
    Ok(())
}

#[test]
fn counting_overlapping_simplices_assigns_each_point_once() -> Result<()> {
    let pieces = (0..32)
        .map(|j| format!("[N]->{{T[x,y]: x>=0 and y>=0 and x+y<=N+{j}}}").parse::<Set>())
        .collect::<Result<Vec<_>>>()?;
    let set = Set::union_all(&pieces);
    let count = set.cardinality()?;
    for n in [-40, -31, 0, 1_000_000] {
        let size = Int::from((n + 32).max(0));
        let value = &size * (&size + 1) / 2;
        let params = Values::from([("N".into(), n.into())]);
        assert_eq!(count.evaluate(&params)?, value);
        assert_eq!(set.count(&params)?, value);
    }
    Ok(())
}

#[test]
fn rational_tuples_preserve_fractional_facets_until_integer_restriction() -> Result<()> {
    let half: RationalSet = "{ rat: A[i] : 2i=1 }".parse()?;
    let point = half.pieces().next().unwrap().1.generators()?;
    assert_eq!(point.vertices, [vec![Rational::new(1.into(), 2.into())]]);
    assert!(half.integer_points().is_empty()?);
    assert!("{ rat: A[i] : 2i=1 }".parse::<Set>().is_err());
    Ok(())
}

#[test]
fn rational_unions_preserve_wrapped_spaces_and_ordered_parameters() -> Result<()> {
    let range: RationalSet = "[N] -> {rat: A[i] : (1<=2i<=9 or i>=10) and i<=N;
        rat: coefficients[[c, p=0:] -> [a=-p:]] : 3a >= -c}"
        .parse()?;
    assert_eq!(range.parameters(), ["N"].map(Name::from));
    let restored: RationalSet = range.simplify()?.to_string().parse()?;
    assert_eq!(restored.pieces().count(), 3);
    for ((name, a), (other, b)) in range.pieces().zip(restored.pieces()) {
        assert_eq!(name, other);
        equal(a, b)?;
    }
    let intervals: RationalSet = "{rat: [1/2:9/2]; rat: [i]: i>=10}".parse()?;
    same(&intervals.integer_points(), "{ [i]: 1<=i<=4 or i>=10 }")?;
    for bad in ["{rat: [i]: i<1}", "{rat: [i]: i%2=0}", "{rat: [i]; [0]}"] {
        assert!(bad.parse::<RationalSet>().is_err());
    }
    Ok(())
}
