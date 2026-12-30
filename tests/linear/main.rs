mod geometry;
mod integer_hull;
mod integer_search;
#[path = "../support/mod.rs"]
mod support;

use icosa::{
    Error, Int, Point, Request, Result, Set, Values,
    optimization::{Matrix, Optimum, Polyhedron, Rational, Simplex},
    runtime::Context,
};
use support::{same, stops};

fn v(a: &[i64]) -> Vec<Int> {
    a.iter().copied().map(Int::from).collect()
}

fn poly<const N: usize>(rows: &[[i64; N]]) -> Result<Polyhedron> {
    Polyhedron::new(N - 1, rows.iter().map(|row| v(row)).collect())
}

fn optimum<T: From<Int>>(value: i64, point: &[i64]) -> Optimum<T> {
    let point = v(point).into_iter().map(T::from).collect();
    Optimum::Finite { value: Int::from(value).into(), point }
}

/// Check that two polyhedra hold the same rational points.
#[track_caller]
fn equal(left: &Polyhedron, right: &Polyhedron) -> Result<()> {
    assert!(left.is_subset(right)? && right.is_subset(left)?, "{left:?} is not {right:?}");
    Ok(())
}

/// All points with `n` coordinates in `lo..=hi`, in lexicographic order.
fn grid(n: usize, lo: i64, hi: i64) -> Vec<Vec<i64>> {
    (0..n).fold(vec![vec![]], |points, _| {
        let extend = |x: Vec<i64>| (lo..=hi).map(move |v| [x.as_slice(), &[v]].concat());
        points.into_iter().flat_map(extend).collect()
    })
}

/// Whether a·x + b >= 0 for every row (a, b).
fn inside<const N: usize>(rows: &[[i64; N]], point: &[i64]) -> bool {
    let value = |row: &[i64; N]| row.iter().zip(point).map(|(a, x)| a * x).sum::<i64>();
    rows.iter().all(|row| value(row) + row[N - 1] >= 0)
}

#[test]
fn lattice_operations_preserve_the_integer_solution_space() -> Result<()> {
    let a = Matrix::from([[4, 6, 10], [6, 9, 15]]);
    let (h, u) = a.hermite()?;
    assert_eq!(u.multiply(&a)?, h);
    let k = a.kernel()?;
    assert_eq!(k.shape(), (3, 2));
    assert_eq!(a.multiply(&k)?, Matrix::zeros(2, 2));
    assert!(a.solve(&v(&[2, 3]))?.is_some());
    assert!(a.solve(&v(&[2, 4]))?.is_none());
    Ok(())
}

#[test]
fn row_operations_charge_the_size_of_their_values() -> Result<()> {
    let work = |scale: Int| -> Result<usize> {
        let mut m = Matrix::zeros(8, 8);
        for i in 0..8 {
            for (j, x) in m[i].iter_mut().enumerate() {
                *x = &scale * ((i * i * 7 + i * j * 5 + j * 11) % 19);
            }
        }
        let request = Request::default();
        request.run(|| m.hermite())?;
        Ok(request.total())
    };
    // A common factor changes no quotient.
    let (narrow, wide) = (work(1.into())?, work(Int::from(1) << 6400_usize)?);
    assert!(narrow > 0 && wide > 2 * narrow, "{narrow} and {wide}");
    Ok(())
}

#[test]
fn integer_solutions_check_dependent_rows_and_pivot_divisibility() -> Result<()> {
    let a = Matrix::from([[0, 0], [4, 6], [8, 12], [-2, 5], [0, 0]]);
    let big = Int::from(1) << 172usize;
    let rhs = v(&[0, 2, 4, 7, 0]).into_iter().map(|x| x * &big).collect::<Vec<_>>();
    assert_eq!(a.solve(&rhs)?, Some(vec![-&big, big]));
    for bad in [[1, 2, 4, 7, 0], [0, 2, 5, 7, 0], [0, 2, 4, 6, 0], [0, 2, 4, 7, 1]] {
        assert!(a.solve(&v(&bad))?.is_none());
    }
    assert!(matches!(a.solve(&[]), Err(Error::Invalid(_))));
    assert_eq!(Matrix::zeros(0, 2).solve(&[])?, Some(v(&[0, 0])));
    assert_eq!(Matrix::zeros(2, 0).solve(&v(&[0, 0]))?, Some(vec![]));
    assert!(Matrix::zeros(1, 0).solve(&v(&[1]))?.is_none());
    Ok(())
}

#[test]
fn smith_reconstructs_rectangular_matrices() -> Result<()> {
    for x in -5..6 {
        for y in -5..6 {
            let m = Matrix::from([[x, 4, y], [y, x, 6]]);
            let (d, left, right) = m.smith()?;
            assert_eq!(left.multiply(&m)?.multiply(&right)?, d);
            assert_eq!(d[0][1..], v(&[0, 0]));
            assert_eq!(d[1][0], 0.into());
            assert_eq!(d[1][2], 0.into());
            assert_eq!(&d[1][1] % &d[0][0], 0.into());
        }
    }
    Ok(())
}

#[test]
fn rational_and_integer_optima_differ_under_incremental_constraints() -> Result<()> {
    let p = poly(&[[1, 0, 0], [0, 1, 0], [-2, -1, 4], [-1, -2, 4]])?;
    let mut lp = p.simplex();
    let sum = v(&[1, 1]);
    let Optimum::Finite { value, .. } = lp.maximize(&sum)? else { panic!() };
    assert_eq!(value, Rational::new(8.into(), 3.into()));
    let Optimum::Finite { value, .. } = p.minimize_integer(&v(&[-1, -1]))? else { panic!() };
    assert_eq!(value, (-2).into());
    lp.constrain(&v(&[-1, -1, 1]))?;
    let Optimum::Finite { value, .. } = lp.maximize(&sum)? else { panic!() };
    assert_eq!(value, Rational::from_integer(1.into()));
    lp.constrain(&v(&[1, 0, -2]))?;
    assert_eq!(lp.maximize(&sum)?, Optimum::Empty);
    let mut line = Simplex::new(2);
    line.equate(&v(&[2, 0, -1]))?;
    assert_eq!(line.maximize(&sum)?, Optimum::Unbounded);
    let line = poly(&[[2, 0, -1], [-2, 0, 1]])?;
    assert_eq!(line.minimize_integer(&sum)?, Optimum::Empty);
    Ok(())
}

#[test]
fn integer_minima_on_a_line_respect_both_coordinates() -> Result<()> {
    let line = [[2, -1, -1], [-2, 1, 1]];
    let Optimum::Finite { point, .. } = poly(&line)?.minimize_integer(&v(&[0, 0]))? else {
        panic!()
    };
    assert_eq!(&point[0] * 2_i32 - &point[1], 1.into());
    let left = poly(&[line[0], line[1], [-1, 0, 0]])?;
    assert_eq!(left.minimize_integer(&v(&[-1, 0]))?, optimum(0, &[0, -1]));
    let above = poly(&[line[0], line[1], [0, 1, -3]])?;
    assert_eq!(above.minimize_integer(&v(&[1, 0]))?, optimum(2, &[2, 3]));
    assert_eq!(above.minimize_integer(&v(&[-1, 0]))?, Optimum::Unbounded);
    Ok(())
}

#[test]
fn integer_minima_are_decided_on_unbounded_regions() -> Result<()> {
    let p = poly(&[[-4, 4, 2, -3], [-1, 2, 1, -1], [5, -5, 4, 0]])?;
    let Optimum::Finite { value, point } = p.minimize_integer(&v(&[0, 0, 0]))? else { panic!() };
    assert_eq!(value, 0.into());
    for row in p.rows() {
        let slack: Int = row.iter().zip(&point).map(|(a, x)| a * x).sum();
        assert!(slack + &row[3] >= 0.into(), "{point:?}");
    }
    let Optimum::Finite { value, .. } = p.minimize_integer(&v(&[0, 0, 1]))? else { panic!() };
    assert_eq!(value, 2.into());
    assert_eq!(p.minimize_integer(&v(&[1, 0, 0]))?, Optimum::Unbounded);
    assert!(matches!(p.minimize_integer(&v(&[1, 0])), Err(Error::Invalid(_))));
    Ok(())
}

#[test]
fn scalar_pivots_preserve_extreme_products_and_cancellation() -> Result<()> {
    let n = 1_i64 << 62;
    let max = i64::MAX;
    let min = i64::MIN;
    for (rows, objective, point) in [
        // The first pivot cancels two products near 2^124. The second
        // divides by n and produces an objective numerator above i64::MAX.
        ([[-n, 1 - n, max], [1 - n, -n, max]], [1, 1], vec![Rational::from_integer(1.into()); 2]),
        // The updated y coefficient is 2 * MAX * MIN, outside i64.
        (
            [[-max, min, 2], [max, min, 0]],
            [1, 2],
            vec![Rational::new(1.into(), max.into()), Rational::new(1.into(), -Int::from(min))],
        ),
    ] {
        let value = &point[0] * Int::from(objective[0]) + &point[1] * Int::from(objective[1]);
        let expected = Optimum::Finite { value, point };
        // Scaling every row forces arbitrary precision from the first pivot.
        for shift in [0usize, 160] {
            let mut lp = Simplex::new(2);
            for row in [[1, 0, 0], [0, 1, 0]].into_iter().chain(rows) {
                lp.constrain(&row.map(|c| Int::from(c) << shift))?;
            }
            assert_eq!(lp.maximize(&v(&objective))?, expected);
        }
    }
    Ok(())
}

#[test]
fn integer_minima_round_fractional_bounds_up() -> Result<()> {
    let p = poly(&[[1, 0, 0], [0, 1, 0], [2, 2, -7]])?;
    // The relaxation permits x + y = 7/2. The integer minimum is 4.
    for shift in [0usize, 160] {
        for (weights, point) in [([6, 5], [0, 4]), ([5, 6], [4, 0])] {
            let objective: Vec<_> = weights.map(|w| Int::from(w) << shift).to_vec();
            let value = Int::from(20) << shift;
            let expected = Optimum::Finite { value, point: v(&point) };
            assert_eq!(p.minimize_integer(&objective)?, expected);
        }
    }
    Ok(())
}

#[test]
fn a_warm_basis_and_a_fresh_one_agree_after_each_constraint() -> Result<()> {
    for seed in 0..64i64 {
        let mut rows = vec![[1, 0, 0, 9], [-1, 0, 0, 9], [0, 1, 0, 9], [0, -1, 0, 9]];
        rows.extend([[0, 0, 1, 9], [0, 0, -1, 9]]);
        let mut warm = poly(&rows)?.simplex();
        for k in 1..8 {
            let row = [
                (seed * k + 7) % 11 - 5,
                (seed * 3 + k * 7) % 13 - 6,
                (seed * 5 + k * k) % 9 - 4,
                (seed * k * 11) % 23 - 7,
            ];
            rows.push(row);
            warm.constrain(&v(&row))?;
            for objective in [[3, -2, 1], [-1, 4, 5]] {
                let objective = v(&objective);
                let answers =
                    [warm.maximize(&objective)?, poly(&rows)?.simplex().maximize(&objective)?];
                let [warm, fresh] = answers.map(|answer| match answer {
                    Optimum::Finite { value, .. } => Some(value),
                    other => {
                        assert_eq!(other, Optimum::Empty);
                        None
                    }
                });
                assert_eq!(warm, fresh, "{rows:?}");
            }
        }
    }
    Ok(())
}

#[test]
fn invalid_objectives_leave_the_basis_and_allowance_intact() -> Result<()> {
    let mut lp = poly(&[[1, 0], [-1, 10]])?.simplex();
    let upper = lp.maximize(&v(&[1]))?;
    lp.set_budget(1);
    assert!(matches!(lp.maximize(&[]), Err(Error::Invalid(_))));
    assert_eq!(lp.maximize(&v(&[1]))?, upper);
    // The single remaining pivot reaches the opposite endpoint.
    assert_eq!(lp.maximize(&v(&[-1]))?, optimum(0, &[0]));
    assert_eq!(
        lp.maximize(&v(&[1])).unwrap_err().to_string(),
        "work limit reached: simplex pivots"
    );
    Ok(())
}

#[test]
fn an_exhausted_relaxation_resumes_with_a_new_allowance() -> Result<()> {
    let mut lp = poly(&[[1, 0, 0], [0, 1, 0], [-1, 0, 10], [0, -1, 10]])?.simplex();
    let sum = v(&[1, 1]);
    lp.set_budget(1);
    let error = lp.maximize(&sum).unwrap_err();
    assert_eq!(error.to_string(), "work limit reached: simplex pivots");
    assert_eq!(error.name(), "limit");
    assert_eq!(error.to_string(), "work limit reached: simplex pivots");
    assert_eq!(lp.maximize(&sum), Err(error));
    lp.set_budget(10);
    assert_eq!(lp.maximize(&sum)?, optimum(20, &[10, 10]));
    lp.equate(&v(&[1, 0, 0]))?;
    assert_eq!(lp.maximize(&sum)?, optimum(10, &[0, 10]));
    Ok(())
}

#[test]
fn convex_duality_and_lineality() -> Result<()> {
    let p = poly(&[[1, 0, 0], [-2, 0, 1]])?;
    let g = p.generators()?;
    assert_eq!((g.vertices.len(), g.lines.len(), g.rays.len()), (2, 1, 0));
    let mut dual = p.farkas()?.simplex();
    dual.equate(&v(&[1, 0, 0, 2]))?;
    let Optimum::Finite { value, .. } = dual.maximize(&v(&[0, 0, -1]))? else { panic!() };
    assert_eq!(value, Rational::from_integer((-1).into()));
    let empty = poly(&[[0, 0, -1]])?;
    assert_eq!(empty.farkas()?.rows().len(), 0);
    Ok(())
}

#[test]
fn double_description_keeps_every_vertex_past_64_rows() -> Result<()> {
    // Tangents of y = x² at even x meet at the odd x between them.
    let n = 70;
    let rows: Vec<_> = (0..n).map(|k| [-4 * k, 1, 4 * k * k]).collect();
    let mut vertices = poly(&rows)?.generators()?.vertices;
    vertices.sort();
    let meet = |k: i64| [2 * k - 1, 4 * k * (k - 1)].map(|x| Rational::from_integer(x.into()));
    assert_eq!(vertices, (1..n).map(|k| meet(k).to_vec()).collect::<Vec<_>>());
    Ok(())
}

#[test]
fn large_moduli_and_floor_projections_remain_compact() -> Result<()> {
    let p: Set = "{P[i]:0<=i<=1000000 and i%1000003=500000}".parse()?;
    assert_eq!(p.sample()?.unwrap().0, Point::new("P", [500_000]));
    assert_eq!(p.points(&Values::new(), 1)?, [Point::new("P", [500_000])]);
    let q: Set = "{Q[i,j]:i=1000004 and j=floor(i/1000003)}".parse()?;
    assert_eq!(q.points(&Values::new(), 1)?, [Point::new("Q", [1_000_004, 1])]);
    let mut lp = Simplex::new(1);
    lp.set_budget(0);
    lp.constrain(&v(&[1, -1]))?;
    assert!(matches!(lp.maximize(&v(&[0])), Err(Error::Limit(_))));
    Ok(())
}

#[test]
fn integer_optima_match_exhaustive_lattice_search() -> Result<()> {
    for seed in 0..128i64 {
        let mut rows = vec![[1, 0, 4], [0, 1, 4], [-1, 0, 4], [0, -1, 4]];
        for k in 1..5 {
            rows.push([
                (seed * k + 7) % 9 - 4,
                (seed * 3 + k * 7) % 11 - 5,
                (seed * k * 11) % 23 - 9,
            ]);
        }
        let feasible: Vec<_> = grid(2, -4, 4).into_iter().filter(|p| inside(&rows, p)).collect();
        let guard = rows
            .iter()
            .map(|[a, b, c]| format!("{a}*x{b:+}*y{c:+}>=0"))
            .collect::<Vec<_>>()
            .join(" and ");
        let set: Set = format!("{{P[x,y]:{guard}}}").parse()?;
        let minimum = feasible.first().map(|p| Point::new("P", p.iter().copied()));
        assert_eq!(set.lex_min(&Values::new())?, minimum.as_slice(), "seed {seed}");
        let expected = feasible.iter().map(|p| 2 * p[1] - 3 * p[0]).min();
        match (expected, poly(&rows)?.minimize_integer(&v(&[-3, 2]))?) {
            (None, Optimum::Empty) => {}
            (Some(min), Optimum::Finite { value, point }) => {
                assert_eq!(value, min.into(), "seed {seed}");
                assert!(feasible.iter().any(|p| v(p) == point), "seed {seed}");
            }
            result => panic!("seed {seed}, {result:?}"),
        }
    }
    Ok(())
}

#[test]
fn matrix_products_stay_exact_above_i64() -> Result<()> {
    let a = Matrix::from([[i64::MIN, i64::MIN, 1]]);
    let b = Matrix::from([[-1, 2], [1, 2], [3, 0]]);
    let p = a.multiply(&b)?;
    assert_eq!(p[0][0], 3.into());
    assert_eq!(p[0][1], Int::from(i64::MIN) * 4);
    assert_eq!(p.max_bits(), 66);
    Ok(())
}

#[test]
fn sparse_and_dense_products_preserve_wide_cancellation_and_empty_shapes() -> Result<()> {
    let n = i64::MAX;
    let left = Matrix::from([[n, 0, n, 1], [1, 2, 3, 4], [0, 0, 0, 0]]);
    let right = Matrix::from([[n, 1], [0, -1], [-n, 1], [7, 0]]);
    let product = left.multiply(&right)?;
    assert_eq!(product[0], [7.into(), Int::from(n) * 2]);
    assert_eq!(product[1], [Int::from(n) * -2 + 28, 2.into()]);
    assert_eq!(product[2], v(&[0, 0]));
    assert_eq!(Matrix::zeros(3, 0).multiply(&Matrix::zeros(0, 4))?, Matrix::zeros(3, 4));
    let square = Matrix::from([[0, 7, 1], [3, 0, 2], [4, 5, 6]]);
    let (d, l, r) = square.smith()?;
    assert_eq!(l.multiply(&square)?.multiply(&r)?, d);
    Ok(())
}

#[test]
fn affine_images_project_lines_and_preserve_rational_endpoints() -> Result<()> {
    let strip = poly(&[[2, 0, -1], [-1, 0, 2], [-1, 0, 5], [4, 0, -2]])?;
    let minimal = strip.simplify()?;
    assert_eq!(minimal.rows().len(), 2);
    equal(&minimal, &strip)?;
    let first = Matrix::from([[1, 0, 0]]);
    assert_eq!(strip.image(&first)?.generators()?.vertices.len(), 2);
    let map = Matrix::from([[2, 0, 1]]);
    let image = strip.image(&map)?;
    equal(&image, &poly(&[[1, -2], [-1, 5]])?)?;
    equal(&image.preimage(&map)?, &strip)?;
    let empty = Polyhedron::new(2, [strip.rows(), &[v(&[-1, 0, 0])]].concat())?;
    assert_eq!(empty.image(&first)?.generators()?.vertices.len(), 0);
    Ok(())
}

#[test]
fn ordered_pivots_stay_exact_above_i64() -> Result<()> {
    let params = Values::new();
    // Determinant −1 after cancellation of two products above i64::MAX.
    for n in [Int::from(1) << 32usize, Int::from(1) << 160usize] {
        let (a, b) = (&n - 1, &n - 2);
        let set: Set = format!("{{P[x,y]:{n}*x+{a}*y<=1 and {a}*x+{b}*y>=1}}").parse()?;
        assert_eq!(set.lex_min(&params)?, [Point::new("P", [1, -1])]);
    }
    // The formal shift subtracts a coefficient equal to i64::MIN.
    let set: Set = "{P[x,y]: x>=0 and y>=9223372036854775808*x+1}".parse()?;
    assert_eq!(set.lex_min(&params)?, [Point::new("P", [0, 1])]);
    Ok(())
}

#[test]
fn ordered_cuts_distinguish_empty_from_unbounded() -> Result<()> {
    let params = Values::new();
    let odd: Set = "{P[x,y,z]:0<=2*y-z<=0 and 1<=2*x-z<=1}".parse()?;
    assert_eq!(odd.lex_min(&params)?, []);
    let unbounded: Set = "{P[x,y,z]:2*x+y>=-3 and -2<=y<=0}".parse()?;
    assert_eq!(unbounded.lex_min(&params), Err(Error::Unbounded));
    let negative: Set = "{P[x,y]:2*x+y>=-3 and -2<=y<=0}".parse()?;
    assert_eq!(negative.lex_min(&params)?, [Point::new("P", [-1, -1])]);
    Ok(())
}

#[test]
fn coupled_capacities_match_enumeration_for_objectives_above_i64() -> Result<()> {
    let n = 10;
    let weight = |k: i64, i: i64| (7 * k * i + 13 * i * i + 5 * k) % 31 + 1;
    let row = |k: i64| (0..n).map(|i| -weight(k, i)).collect::<Vec<_>>();
    let mut rows: Vec<Vec<Int>> = Vec::new();
    for i in 0..10 {
        for sign in [1, -1] {
            let mut bound = vec![0; 11];
            (bound[i], bound[10]) = (sign, i64::from(sign < 0));
            rows.push(v(&bound));
        }
    }
    let capacities: Vec<_> = (1..4).map(|k| (row(k), -row(k).iter().sum::<i64>() / 2)).collect();
    rows.extend(capacities.iter().map(|(a, b)| v(&[a.as_slice(), &[*b]].concat())));
    let value = |a: &[i64], x: &[i64]| a.iter().zip(x).map(|(a, x)| a * x).sum::<i64>();
    let fits = |x: &Vec<i64>| capacities.iter().all(|(a, b)| value(a, x) + b >= 0);
    let objective = row(4);
    let points: Vec<_> = grid(10, 0, 1).into_iter().filter(fits).collect();
    let least = points.iter().map(|x| value(&objective, x)).min().unwrap();
    let p = Polyhedron::new(10, rows)?;
    for shift in [0usize, 256] {
        let scaled: Vec<_> = objective.iter().map(|&c| Int::from(c) << shift).collect();
        let Optimum::Finite { value: found, point } = p.minimize_integer(&scaled)? else {
            panic!()
        };
        assert_eq!(found, Int::from(least) << shift);
        assert!(points.iter().any(|x| v(x) == point && value(&objective, x) == least));
    }
    Ok(())
}

#[test]
fn contexts_are_scoped_and_reusable() -> Result<()> {
    assert!(matches!(Context::new(0), Err(Error::Invalid(_))));
    let serial = Context::new(1)?;
    assert_eq!(serial.workers(), 1);
    #[cfg(feature = "parallel")]
    {
        let pool = Context::new(3)?;
        for _ in 0..2 {
            pool.run(|| {
                assert_eq!(rayon::current_num_threads(), 3);
                assert_eq!(serial.run(rayon::current_num_threads), 1);
                assert_eq!(rayon::current_num_threads(), 3);
            });
        }
    }
    #[cfg(not(feature = "parallel"))]
    assert!(matches!(Context::new(2), Err(Error::Unsupported(_))));
    Ok(())
}

#[test]
fn implicit_signs_survive_new_objectives_and_constraints() -> Result<()> {
    let mut lp = Simplex::new(4);
    lp.constrain(&v(&[2, 0, 0, 0, 0]))?;
    lp.constrain(&v(&[0, -3, 0, 0, 0]))?;
    lp.equate(&v(&[0, 0, 1, 0, 0]))?;
    lp.equate(&v(&[0, 0, 0, 1, 5]))?;
    let objective = v(&[-1, 1, 7, 1]);
    assert_eq!(lp.maximize(&objective)?, optimum(-5, &[0, 0, 0, -5]));
    assert_eq!(lp.maximize(&v(&[1, 0, 0, 0]))?, Optimum::Unbounded);
    lp.constrain(&v(&[1, 0, 0, 0, -1]))?;
    lp.constrain(&v(&[0, -1, 0, 0, -2]))?;
    assert_eq!(lp.maximize(&objective)?, optimum(-8, &[1, -2, 0, -5]));
    lp.constrain(&v(&[0, 0, 1, 0, -1]))?;
    assert_eq!(lp.maximize(&objective)?, Optimum::Empty);
    Ok(())
}

#[test]
fn dense_pivots_preserve_the_incremental_dictionary() -> Result<()> {
    // For each x_i >= 0, sum(x) + x_i <= n + 1. Their sum proves the all-ones optimum.
    let n = 64;
    let mut lp = Simplex::new(n);
    for i in 0..n {
        let mut row = vec![0; n + 1];
        row[i] = 1;
        lp.constrain(&v(&row))?;
        row.fill(-1);
        (row[i], row[n]) = (-2, 65);
        lp.constrain(&v(&row))?;
    }
    let mut row = vec![1; n];
    assert_eq!(lp.maximize(&v(&row))?, optimum(64, &row));
    row.push(-65);
    lp.constrain(&v(&row))?;
    assert_eq!(lp.maximize(&v(&row[..n]))?, Optimum::Empty);
    Ok(())
}

#[test]
fn integers_parse_digits_and_a_sign_only() {
    let wide = "-123456789012345678901234567890";
    assert_eq!(wide.parse::<Int>().unwrap().to_string(), wide);
    assert_eq!("+7".parse::<Int>().unwrap(), 7.into());
    for bad in ["", "-", "_1", "1_000", "5_", "123456789012345678901234567_890", "1 0"] {
        assert!(bad.parse::<Int>().is_err(), "{bad}");
    }
}

mod requests {
    use super::stops;
    use icosa::{
        Error, Problem, Request, Result, Solver,
        runtime::{Context, Work},
        schedule::{AffineOptions, SharedOptions},
    };
    use std::time::Duration;

    #[test]
    fn parallel_batches_share_one_exact_allowance() -> Result<()> {
        let list = |f: fn(usize) -> String| (0..200).map(f).collect::<Vec<_>>().join(";");
        let problem: Problem = format!(
            "domain={{{}}}\nchain={{{}}}",
            list(|i| format!("A{i}[i]")),
            list(|i| format!("A{i}[i]->A{i}[i+1]"))
        )
        .parse()?;
        let ctx = Context::new(if cfg!(feature = "parallel") { 3 } else { 1 })?;
        let solver = Solver::Shared(SharedOptions::default());
        let solve = || ctx.run(|| problem.solve(&solver));
        let baseline = Request::default();
        let schedule = baseline.run(solve)?;
        assert!(baseline.total() > 1);
        let short = stops(baseline.total() - 1, solve);
        assert_eq!(short.total(), baseline.total() - 1);
        let exact = Request::new(Some(baseline.total()), None);
        assert!(schedule.clock().is_some());
        assert_eq!(schedule.clock(), exact.run(solve)?.clock());
        assert!(matches!(exact.run(solve), Err(Error::Invalid(_))));
        Ok(())
    }

    #[test]
    fn controls_distinguish_deadlines_local_limits_and_cancel() -> Result<()> {
        let problem: Problem =
            "domain={A[i]:0<=i<4;B[0]}\nchain={A[i]->A[i+1]}\nnear={A[0]~B[0];A[3]~B[0]}"
                .parse()?;
        let solver = Solver::default();
        let solve = || problem.solve(&solver);
        let expired = Request::new(None, Some(Duration::ZERO));
        assert_eq!(expired.run(solve).unwrap_err(), Error::Deadline);
        Request::new(None, Some(Duration::MAX)).run(solve)?;
        let stopped = Request::default();
        stopped.cancel();
        assert_eq!(stopped.run(solve).unwrap_err(), Error::Cancelled);
        let full = Request::default();
        full.run(solve)?;
        assert!(full.count(Work::Pivot) > 0 && full.count(Work::AffineNode) > 0);
        stops(full.total(), || {
            solve()?;
            solve()
        });
        let solver = Solver::Pluto(AffineOptions { budget: 0, ..Default::default() });
        let capped = Request::default().run(|| problem.solve(&solver));
        assert_eq!(capped.unwrap_err().to_string(), "work limit reached: affine rows");
        Ok(())
    }

    #[test]
    fn cancellation_is_local_to_running_request() -> Result<()> {
        let ctx = Context::new(if cfg!(feature = "parallel") { 2 } else { 1 })?;
        let problem: Problem = "domain={A[i]}\nchain={A[i]->A[i+1]}".parse()?;
        let solver = Solver::Shared(SharedOptions::default());
        let solve = || problem.solve(&solver);
        let alone = Request::default();
        ctx.run(|| alone.run(solve))?;
        let stop = Request::default();
        let keep = Request::default();
        std::thread::scope(|threads| {
            let job = threads.spawn(|| {
                ctx.run(|| {
                    stop.run(|| {
                        loop {
                            solve()?;
                        }
                    })
                })
            });
            while stop.total() == 0 {
                std::thread::yield_now();
            }
            let result = ctx.run(|| {
                keep.run(|| {
                    let answer = solve();
                    stop.cancel();
                    answer
                })
            });
            assert_eq!(job.join().unwrap(), Err::<(), _>(Error::Cancelled));
            result
        })?;
        assert_eq!(keep.total(), alone.total());
        ctx.run(solve)?;
        Ok(())
    }
}
