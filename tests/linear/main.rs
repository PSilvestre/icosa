mod geometry;
mod integer_hull;
mod integer_search;
#[path = "../support/mod.rs"]
mod support;

use icosa::{
    Context, Error, Int, LimitReason, Matrix, Optimum, Point, Polyhedron, Rational, Result, Set,
    Simplex, Values, Work,
};
use support::{same, stops};

fn v(a: &[i64]) -> Vec<Int> {
    a.iter().copied().map(Int::from).collect()
}

fn poly<const N: usize>(rows: &[[i64; N]]) -> Result<Polyhedron> {
    Polyhedron::new(N - 1, rows.iter().map(|row| v(row)).collect())
}

fn optimum(value: i64, point: &[i64]) -> Optimum<Int> {
    Optimum::Finite { value: value.into(), point: v(point) }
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
fn rational_relaxation_cuts_and_incremental_constraints() -> Result<()> {
    let mut lp = poly(&[[1, 0, 0], [0, 1, 0], [-2, -1, 4], [-1, -2, 4]])?.simplex();
    let sum = v(&[1, 1]);
    let Optimum::Finite { value, .. } = lp.maximize(&sum)? else { panic!() };
    assert_eq!(value, Rational::new(8.into(), 3.into()));
    let Optimum::Finite { value, .. } = lp.maximize_integer(&sum)? else { panic!() };
    assert_eq!(value, 2.into());
    lp.constrain(&v(&[-1, -1, 1]))?;
    assert_eq!(lp.lex_min(&[v(&[-1, -1]), v(&[1, 0])])?, Some(v(&[0, 1])));
    lp.constrain(&v(&[1, 0, -1]))?;
    assert_eq!(lp.maximize(&sum)?, Optimum::Empty);
    let mut line = Simplex::new(2);
    line.equate(&v(&[2, 0, -1]))?;
    assert_eq!(line.maximize(&sum)?, Optimum::Unbounded);
    assert_eq!(line.maximize_integer(&sum)?, Optimum::Empty);
    Ok(())
}

#[test]
fn a_free_column_keeps_its_integer_values_for_later_constraints() -> Result<()> {
    // The rational optimum of a zero objective may leave y at 0, where x is a half.
    let mut line = Simplex::new(2);
    line.equate(&v(&[2, -1, -1]))?;
    let Optimum::Finite { point, .. } = line.maximize_integer(&v(&[0, 0]))? else { panic!() };
    assert_eq!(&point[0] * 2_i32 - &point[1], 1.into());
    let mut above = line.clone();
    line.constrain(&v(&[-1, 0, 0]))?;
    assert_eq!(line.maximize_integer(&v(&[1, 0]))?, optimum(0, &[0, -1]));
    above.constrain(&v(&[0, 1, -3]))?;
    assert_eq!(above.maximize_integer(&v(&[-1, 0]))?, optimum(-2, &[2, 3]));
    assert_eq!(above.maximize_integer(&v(&[1, 0]))?, Optimum::Unbounded);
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
fn scalar_cuts_round_negative_optima_down_and_preserve_ties() -> Result<()> {
    let lp = poly(&[[1, 0, 0], [0, 1, 0], [2, 2, -7]])?.simplex();
    // The relaxation permits -(x + y) = -7/2. The integer maximum is -4.
    for shift in [0usize, 160] {
        let weight = Int::from(1) << shift;
        let sum = vec![weight.clone(), weight];
        assert_eq!(lp.clone().lex_min(&[sum.clone(), v(&[1, 0])])?, Some(v(&[0, 4])));
        assert_eq!(lp.clone().lex_min(&[sum, v(&[0, 1])])?, Some(v(&[4, 0])));
    }
    Ok(())
}

#[test]
fn invalid_lexicographic_objectives_leave_the_basis_and_allowance_intact() -> Result<()> {
    let mut lp = poly(&[[1, 0], [-1, 10]])?.simplex();
    let upper = lp.maximize(&v(&[1]))?;
    lp.set_budget(1);
    assert!(matches!(lp.lex_min(&[v(&[1]), vec![]]), Err(Error::Invalid(_))));
    assert_eq!(lp.maximize(&v(&[1]))?, upper);
    // The single remaining pivot reaches the opposite endpoint. A valid
    // in-place query still restricts future solves to that optimum face.
    assert_eq!(lp.lex_min(&[v(&[1])])?, Some(v(&[0])));
    lp.set_budget(1);
    let zero = Rational::from_integer(0.into());
    assert_eq!(lp.maximize(&v(&[1]))?, Optimum::Finite { value: zero.clone(), point: vec![zero] });
    Ok(())
}

#[test]
fn workspace_keeps_integer_cuts_separate_and_applies_new_constraints_to_both_bases() -> Result<()> {
    let model = poly(&[[1, 0], [-2, 3]])?;
    let mut workspace = model.simplex().into_workspace();
    let x = v(&[1]);
    let integer = optimum(1, &[1]);
    let half = Rational::new(3.into(), 2.into());
    let rational = Optimum::Finite { value: half.clone(), point: vec![half] };
    assert_eq!(workspace.maximize_integer(&x)?, integer);
    assert_eq!(workspace.maximize(&x)?, rational);
    assert_eq!(workspace.lex_min(std::slice::from_ref(&x))?, Some(v(&[0])));
    workspace.set_budget(0);
    assert_eq!(workspace.maximize_integer(&x)?, integer);
    assert_eq!(workspace.maximize(&x)?, rational);

    workspace.set_budget(10);
    workspace.equate(&v(&[2, -3]))?;
    assert_eq!(workspace.maximize_integer(&x)?, Optimum::Empty);
    assert_eq!(workspace.maximize(&x)?, rational);
    workspace.constrain(&v(&[-1, 1]))?;
    assert_eq!(workspace.maximize(&x)?, Optimum::Empty);
    assert_eq!(model.simplex().maximize_integer(&x)?, integer);
    Ok(())
}

#[test]
fn interrupted_integer_repair_can_resume_without_changing_the_relaxation() -> Result<()> {
    let mut workspace = poly(&[[1, 0], [-2, 3]])?.simplex().into_workspace();
    let x = v(&[1]);
    let upper = workspace.maximize(&x)?;
    // The integer basis starts at 3/2. Admit its cut but stop before
    // pivoting to restore feasibility.
    let request = stops(1, || workspace.maximize_integer(&x));
    assert_eq!(request.count(Work::Cut), 1);
    assert_eq!(workspace.maximize(&x)?, upper);
    assert_eq!(workspace.maximize_integer(&x)?, optimum(1, &[1]));
    assert_eq!(workspace.maximize(&x)?, upper);
    Ok(())
}

#[test]
fn temporary_faces_disappear_on_exhaustion_but_pivots_stay_charged() -> Result<()> {
    let mut workspace = Simplex::new(2).into_workspace();
    for row in [[1, 0, 0], [0, 1, 0], [-1, 0, 10], [0, -1, 10]] {
        workspace.constrain(&v(&row))?;
    }
    workspace.set_budget(1);
    // Fix x = 10 before running out of pivots while maximizing y.
    let objectives = [v(&[-1, 0]), v(&[0, -1])];
    let error = workspace.lex_min(&objectives).unwrap_err();
    assert_eq!(error, Error::Limit(LimitReason::SimplexPivots));
    assert_eq!(error.name(), "limit");
    assert_eq!(error.to_string(), "work limit reached: simplex pivots");
    let x = v(&[1, 0]);
    assert_eq!(workspace.maximize(&x), Err(Error::Limit(LimitReason::SimplexPivots)));
    workspace.set_budget(10);
    workspace.equate(&v(&[1, 0, 0]))?;
    assert_eq!(workspace.lex_min(&objectives)?, Some(v(&[0, 10])));
    assert_eq!(workspace.lex_min(&[v(&[0, 1])])?, Some(v(&[0, 0])));
    Ok(())
}

#[test]
fn convex_duality_lineality_and_hull() -> Result<()> {
    let p = poly(&[[1, 0, 0], [-2, 0, 1]])?;
    let g = p.generators()?;
    assert_eq!((g.vertices.len(), g.lines.len(), g.rays.len()), (2, 1, 0));
    let q = Polyhedron::from_generators(2, &g)?;
    let mut dual = q.farkas()?.simplex();
    dual.equate(&v(&[1, 0, 0, 2]))?;
    let Optimum::Finite { value, .. } = dual.maximize(&v(&[0, 0, -1]))? else { panic!() };
    assert_eq!(value, Rational::from_integer((-1).into()));
    let half = poly(&[[1, 0, -2]])?;
    let hull = p.hull(&half)?.generators()?;
    assert_eq!((hull.vertices.len(), hull.rays.len(), hull.lines.len()), (1, 1, 1));
    let empty = poly(&[[0, 0, -1]])?;
    assert_eq!(empty.farkas()?.rows().len(), 0);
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
        let expected = feasible.iter().map(|p| 3 * p[0] - 2 * p[1]).max();
        match (expected, poly(&rows)?.simplex().maximize_integer(&v(&[3, -2]))?) {
            (None, Optimum::Empty) => {}
            (Some(max), Optimum::Finite { value, point }) => {
                assert_eq!(value, max.into(), "seed {seed}");
                assert!(feasible.iter().any(|p| v(p) == point), "seed {seed}");
            }
            result => panic!("seed {seed}, {result:?}"),
        }
    }
    Ok(())
}

#[test]
fn narrow_arithmetic_retries_after_intermediate_overflow() -> Result<()> {
    let a = Matrix::from([[i64::MIN, i64::MIN, 1]]);
    let b = Matrix::from([[-1, 2], [1, 2], [3, 0]]);
    let p = a.multiply(&b)?;
    assert_eq!(p[0][0], 3.into());
    assert_eq!(p[0][1], Int::from(i64::MIN) * 4);
    assert_eq!(p.max_bits(), 66);
    Ok(())
}

#[test]
fn affine_images_project_lines_and_preserve_rational_endpoints() -> Result<()> {
    let strip = poly(&[[2, 0, -1], [-1, 0, 2], [-1, 0, 5], [4, 0, -2]])?;
    let minimal = strip.simplify()?;
    assert_eq!(minimal.rows().len(), 2);
    equal(&minimal, &strip)?;
    let interval = strip.project(1)?;
    assert_eq!(interval.generators()?.vertices.len(), 2);
    let map = Matrix::from([[2, 0, 1]]);
    let image = strip.image(&map)?;
    equal(&image, &poly(&[[1, -2], [-1, 5]])?)?;
    equal(&image.preimage(&map)?, &strip)?;
    let empty = strip.intersection(&poly(&[[-1, 0, 0]])?)?;
    assert_eq!(empty.project(0)?.generators()?.vertices.len(), 0);
    Ok(())
}

#[test]
fn ordered_pivots_retry_overflow_from_unchanged_rows() -> Result<()> {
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

#[path = "../../examples/measure/ilp.rs"]
mod ilp;

#[test]
fn coupled_integer_search_shares_one_pivot_budget() -> Result<()> {
    let (mut lp, objective) = ilp::knapsack(96)?;
    // The final pivot must be necessary regardless of task completion order.
    let workers: &[usize] = if cfg!(feature = "parallel") { &[1, 2, 4] } else { &[1] };
    let mut reference = None;
    for &n in workers {
        let context = Context::new(n)?;
        let mut solve = |budget| {
            lp.set_budget(budget);
            context.run(|| lp.clone().maximize_integer(&objective))
        };
        assert_eq!(solve(2820), Err(Error::Limit(LimitReason::SimplexPivots)));
        let Optimum::Finite { value, point } = solve(2821)? else { panic!() };
        assert_eq!(value, 1216.into());
        assert_eq!(point.len(), 96);
        ilp::check_knapsack(&point, &value);
        assert_eq!(&point, reference.get_or_insert_with(|| point.clone()));
    }
    Ok(())
}

#[test]
fn large_objective_gaps_preserve_the_optimum_and_incremental_constraints() -> Result<()> {
    let (mut lp, objective) = ilp::knapsack(28)?;
    let scaled: Vec<_> = objective.iter().map(|x| x << 256usize).collect();
    let value = Int::from(367) << 256usize;
    let point =
        v(&[1, 1, 0, 0, 0, 1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1]);
    assert_eq!(lp.maximize_integer(&scaled)?, Optimum::Finite { value, point });
    let mut zero = objective.clone();
    zero.push(0.into());
    lp.equate(&zero)?;
    assert_eq!(lp.maximize_integer(&objective)?, optimum(0, &[0; 28]));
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
    assert_eq!(lp.maximize_integer(&objective)?, optimum(-5, &[0, 0, 0, -5]));
    assert_eq!(lp.maximize(&v(&[1, 0, 0, 0]))?, Optimum::Unbounded);
    lp.constrain(&v(&[1, 0, 0, 0, -1]))?;
    lp.constrain(&v(&[0, -1, 0, 0, -2]))?;
    assert_eq!(lp.maximize_integer(&objective)?, optimum(-8, &[1, -2, 0, -5]));
    lp.constrain(&v(&[0, 0, 1, 0, -1]))?;
    assert_eq!(lp.maximize_integer(&objective)?, Optimum::Empty);
    Ok(())
}

#[test]
fn dense_pivots_preserve_the_incremental_dictionary() -> Result<()> {
    let (mut lp, objective) = ilp::dense(192)?;
    assert_eq!(lp.maximize_integer(&objective)?, optimum(192, &[1; 192]));
    let mut tighter = objective.clone();
    tighter.push((-193).into());
    lp.constrain(&tighter)?;
    assert_eq!(lp.maximize_integer(&objective)?, Optimum::Empty);
    Ok(())
}

mod requests {
    use super::stops;
    use icosa::{
        Context, Error, LimitReason, Pluto, Problem, Request, Result, SharedOptions, Solver, Work,
    };
    use std::time::Instant;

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
        assert_eq!(baseline.count(Work::Distance), 200);
        assert_eq!(baseline.count(Work::Feasibility), 1);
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
        let expired = Request::new(None, Some(Instant::now()));
        assert_eq!(expired.run(solve).unwrap_err(), Error::Deadline);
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
        let solver = Solver::Pluto(Pluto { budget: 0, ..Default::default() });
        let capped = Request::default().run(|| problem.solve(&solver));
        assert_eq!(capped.unwrap_err(), Error::Limit(LimitReason::AffineRows));
        Ok(())
    }

    #[test]
    fn cancellation_is_local_to_running_request() -> Result<()> {
        let ctx = Context::new(if cfg!(feature = "parallel") { 2 } else { 1 })?;
        let problem: Problem = "domain={A[i]}\nchain={A[i]->A[i+1]}".parse()?;
        let solver = Solver::Shared(SharedOptions::default());
        let solve = || problem.solve(&solver);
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
        assert_eq!(keep.count(Work::Distance), 1);
        ctx.run(solve)?;
        Ok(())
    }
}
