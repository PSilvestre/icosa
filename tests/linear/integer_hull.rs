use super::{equal, grid, inside, poly, same, stops, v};
use icosa::{
    Int, Name, Problem, Relation, Request, Result, Set, Solver, Values,
    optimization::{Generators, Matrix, Optimum, Polyhedron, Rational},
    schedule::{AffineOptions, Kind},
};

/// Check that `hull` contains `points` and that each of its vertices is one of them.
#[track_caller]
fn spans(hull: &Polyhedron, points: &[Vec<i64>]) -> Result<()> {
    let points: Vec<_> = points.iter().map(|p| v(p)).collect();
    let value = |row: &[Int], p: &[Int]| row.iter().zip(p).map(|(a, x)| a * x).sum::<Int>();
    for (row, p) in hull.rows().iter().flat_map(|row| points.iter().map(move |p| (row, p))) {
        assert!(value(row, p) + &row[p.len()] >= Int::ZERO, "{row:?} excludes {p:?}");
    }
    let g = hull.generators()?;
    assert!(g.rays.is_empty() && g.lines.is_empty());
    assert_eq!(g.vertices.is_empty(), points.is_empty());
    for vertex in &g.vertices {
        let point: Vec<_> = vertex.iter().map(Rational::to_integer).collect();
        assert!(vertex.iter().all(Rational::is_integer) && points.contains(&point), "{point:?}");
    }
    Ok(())
}

#[test]
fn support_of_the_integer_hull_matches_integer_optimization() -> Result<()> {
    for (origin, width, modulus) in [(0, 2, 1), (-6, 3, 2), (2, 1, 1), (2, 1, 3), (4, 6, 5)] {
        let rows = [
            [1, 0, 0, -origin],
            [0, 1, 0, -origin],
            [-2, -1, 0, width + 3 * origin],
            [-1, -2, 0, width + 3 * origin],
            [1, 1, -modulus, 0],
            [-1, -1, modulus, 0],
        ];
        let p = poly(&rows)?;
        // Independent enumeration of the translated triangle and its residue.
        let sides = [[-2, -1, width + 3 * origin], [-1, -2, width + 3 * origin]];
        let points: Vec<_> = grid(2, origin, origin + width)
            .into_iter()
            .filter(|p| inside(&sides, p) && (p[0] + p[1]) % modulus == 0)
            .collect();
        let visible = Matrix::from([[1, 0, 0, 0], [0, 1, 0, 0]]);
        let hull = p.integer_hull()?.image(&visible)?;
        spans(&hull, &points)?;
        for [a, b] in [[1, 1], [-1, 2], [0, -1], [-2, -3]] {
            let expected = points.iter().map(|p| a * p[0] + b * p[1]).min();
            match (p.minimize_integer(&v(&[a, b, 0]))?, expected) {
                (Optimum::Empty, None) => {}
                (Optimum::Finite { value, point }, Some(expected)) => {
                    assert_eq!(value, expected.into());
                    assert!(points.iter().any(|p| v(p) == point[..2]));
                }
                unexpected => panic!("{unexpected:?}"),
            }
        }
        if origin == 0 {
            let cap = poly(&[[-1, -1, 1]])?;
            assert!(hull.is_subset(&cap)?);
            assert!(!p.image(&visible)?.is_subset(&cap)?);
        }
    }
    Ok(())
}

#[test]
fn integer_recession_and_residues_can_reverse_the_only_legal_clock() -> Result<()> {
    // Only v = u - 1 survives. The inconsistent second clause contributes
    // a rational recession direction that would forbid a negative slope.
    let p: Problem = "domain=[N]->{S[i]:0<=i<N}
        edge={S[u]->S[v]:u%4=1 and v%4=0 and u-1<=v<=u+1;\
              S[i]->S[j]:i%2=1 and i%2=0 and j>i}"
        .parse()?;
    let opts = AffineOptions { max_coefficient: Some(1), ..AffineOptions::default() };
    for solver in [Solver::Pluto(opts.clone()), Solver::Feautrier(opts)] {
        let schedule = p.solve(&solver)?;
        let rows = schedule.rows().expect("affine rows");
        assert_eq!(rows[0][&Name::text("S")].coefficients, [-1]);
        assert!(schedule.guarantees(&p.channel(Kind::Before))?);
    }
    Ok(())
}

#[test]
fn residue_holes_do_not_force_a_false_distance_or_drop_alignment() -> Result<()> {
    for rule in ["~!", "~"] {
        let p: Problem = format!(
            "domain=[N]->{{A[i]:0<=i<N;B[i]:0<=i<3*N}}
            order={{A[i]->A[i+1];B[i]->B[i+1]}}
            pair={{A[u]{rule}B[v]:3*u<=v<=3*u+2 and v%3=0}}"
        )
        .parse()?;
        let schedule = p.solve(&Solver::default())?;
        let checked = schedule.instantiate(&Values::from([("N".into(), 5.into())]), 64)?;
        assert_eq!(checked.observations()[&Name::text("pair")].gap, 0);
    }
    Ok(())
}

#[test]
fn a_second_integer_witness_can_require_different_slopes() -> Result<()> {
    // Both rational endpoints (1 and 5) violate the congruence. One integer
    // pair alone permits a shift. Satisfying both needs a different slope.
    let p: Problem = "domain={A[i]:0<=i<=5;B[i]:0<=i<=10}
        order={A[i]->A[i+1]; B[i]->B[i+1]}
        pair={A[u]~!B[2*u]:1<=u<=5 and u%2=0}"
        .parse()?;
    let schedule = p.solve(&Solver::default())?;
    let checked = schedule.instantiate(&Values::new(), 20)?;
    assert_eq!(checked.observations()[&Name::text("pair")].gap, 0);
    let rows = schedule.rows().expect("affine rows");
    assert_eq!(rows[0][&Name::text("A")].coefficients, [2]);
    Ok(())
}

#[test]
fn hull_keeps_only_recession_with_an_integer_base() -> Result<()> {
    let half = [[2, 0, 0, -1], [0, 3, 0, 2]];
    equal(&poly(&half)?.integer_hull()?, &poly(&[[1, 0, 0, -1], [0, 1, 0, 0]])?)?;
    let empty = poly(&[half[0], half[1], [-2, 0, 0, 1]])?;
    assert_eq!(empty.integer_hull()?.generators()?, Generators::default());
    let lattice_line = poly(&[[2, 3, -1], [-2, -3, 1]])?;
    assert!(lattice_line.is_subset(&lattice_line.integer_hull()?)?);
    Ok(())
}

#[test]
fn hull_projects_hidden_lattice_coordinates_last() -> Result<()> {
    let s: Set = "[M,N]->{A[i] : 0<=i<=7 and i%3=1; B[3]; B[5]; C[i] : 1=0}".parse()?;
    let hull = s.integer_hull()?;
    assert_eq!(hull.parameters(), ["M", "N"].map(Name::from));
    same(&hull, "{A[i]:1<=i<=7;B[i]:3<=i<=5}")?;
    assert!(hull.spaces().any(|s| s.name() == Name::from("C")));
    let graph: Relation = "{A[i]->B[i+1] : i>=2 and i%5=0; A[-2]->B[-1]}".parse()?;
    same(&graph.integer_hull()?, "{A[i]->B[i+1] : i>=-2}")?;
    let fiber: Set = "[N]->{ T[0] : N=0; T[4] : N=2 }".parse()?;
    same(&fiber.integer_hull()?, "[N]->{ T[2*N] : 0<=N<=2 }")
}

#[test]
fn only_exclusions_outside_parallel_bounds_can_be_ignored() -> Result<()> {
    let mut guards = vec!["-2<=j<=3 and 0<=i-j<=6 and i-j!=0 and i-j!=6".to_owned()];
    for k in 1..=10 {
        guards.push(format!("i-j!=-{k} and i-j!={}", k + 6));
    }
    let points: Set = format!("{{ A[i,j] : {} }}", guards.join(" and ")).parse()?;
    let hull = Request::new(Some(512), None).run(|| points.integer_hull())?;
    same(&hull, "{ A[i,j] : -2<=j<=3 and 1<=i-j<=5 }")
}

#[test]
fn hull_unites_projected_points_lines_and_rays() -> Result<()> {
    let points: Set = "{
        A[i,j] : j=i and -8<=i<0 and i%3=1;
        A[i,j] : j=i and i>=2 and i%2=0 and i%3=2;
        B[i,j] : j=i and i%2=0;
        B[i,j] : j=i+1 and i%3=0;
        C[-5]; C[i] : i%2=0 and i%2=1;
        D[i] : i%2=0 and i%2=1
    }"
    .parse()?;
    // The impossible residues add neither a point nor a direction.
    same(&points.integer_hull()?, "{ A[i,j] : j=i and i>=-8; B[i,j] : i<=j<=i+1; C[-5] }")
}

#[test]
fn hull_of_many_separated_intervals_keeps_only_the_endpoints() -> Result<()> {
    let intervals = (0..512)
        .map(|i| format!("A[x]: {}<=x<={}", 3 * i, 3 * i + 1))
        .collect::<Vec<_>>()
        .join(";");
    let set: Set = format!("{{ {intervals} }}").parse()?;
    let hull = Request::new(Some(10_000), None).run(|| set.integer_hull())?;
    same(&hull, "{ A[x] : 0<=x<=1534 }")
}

#[test]
fn an_interrupted_hull_returns_no_approximation() -> Result<()> {
    let triangles: Set = "{
        A[i,j] : i>=0 and j>=0 and 2i+j<=1 and i+2j<=1;
        A[i,j] : i<=0 and j<=0 and 2i+j>=-1 and i+2j>=-1
    }"
    .parse()?;
    let request = Request::default();
    same(&request.run(|| triangles.integer_hull())?, "{ A[0,0] }")?;
    stops(request.total() - 1, || triangles.integer_hull());
    Ok(())
}

#[test]
fn reconstructed_facets_match_finite_lattice_hulls() -> Result<()> {
    for seed in 1..=64 {
        let mut bounds = vec![[1, 0, 4], [-1, 0, 4], [0, 1, 4], [0, -1, 4]];
        for k in 1..=4 {
            bounds.push([
                (seed * 13 * k) % 11 - 5,
                (seed * 7 + k * k) % 9 - 4,
                (seed * k * 11) % 17 - 4,
            ]);
        }
        let points: Vec<_> = grid(2, -4, 4).into_iter().filter(|p| inside(&bounds, p)).collect();
        spans(&poly(&bounds)?.integer_hull()?, &points)?;
    }
    Ok(())
}
