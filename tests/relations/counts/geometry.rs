use super::{Error, Int, Result, Set, Values, check_moments, parameter, total};
use crate::{grid, poly, stops};
use icosa::{
    Request,
    runtime::{Limit, Work},
};

fn bounded<T>(op: impl FnOnce() -> Result<T>) -> Result<T> {
    #[cfg(icosa_diagnostics)]
    {
        let (value, stats) = icosa::projection_reference::measure(op)?;
        assert_eq!(stats.bounded, 1);
        Ok(value)
    }
    #[cfg(not(icosa_diagnostics))]
    op()
}

#[test]
fn work_limits_stop_the_reduction_of_a_long_basis() -> Result<()> {
    let (mut a, mut b) = (Int::from(0), Int::from(1));
    for _ in 0..180 {
        let next = a + &b;
        (a, b) = (b, next);
    }
    let set: Set =
        format!("{{ T[x,z] : 0 <= x + z <= 1 and 0 <= {a}*x + {b}*z <= {b} }}").parse()?;
    let request = Request::default();
    request.run(|| set.count(&Values::new()))?;
    for limit in (0..request.total()).step_by(97) {
        let stopped = Request::new(Some(limit), None).run(|| set.count(&Values::new()));
        assert_eq!(stopped, Err(Error::Limit(Limit::Work)), "{limit}");
    }
    Ok(())
}

#[test]
fn a_method_without_workspace_leaves_the_count_to_another_one() -> Result<()> {
    let count = |top: &str| {
        let set: Set = format!("{{T[i,j,k]:0<=i,j,k<={top} and (i+2*j+3*k)%5=0}}").parse().unwrap();
        let request = Request::default().with_workspace_limit(0);
        request.run(|| set.count(&Values::new()))
    };
    assert_eq!(count("9")?, 200.into());
    // The last method would visit too many values.
    let huge = count("1000000000000000000000000000000");
    assert!(matches!(huge, Err(Error::Limit(Limit::Workspace { .. }))), "{huge:?}");
    Ok(())
}

#[test]
fn finite_translated_line_preserves_ambient_moments() -> Result<()> {
    // (x,y,z) = (1,3,5) + t (2,3,5) for t in {0,1}.
    let set: Set = "{T[x,y,z]:1<=x<=3 and 3*x+3=2*y and 5*x+5=2*z}".parse()?;
    let p = Values::new();
    assert_eq!(bounded(|| set.count(&p))?, 2.into());
    assert_eq!(bounded(|| set.sum(0, &p))?, 4.into());
    assert_eq!(bounded(|| set.moment(&[1, 2]))?.evaluate(&p)?, 75.into());
    Ok(())
}

#[test]
fn finite_sections_distinguish_implicit_equalities_and_empty_lattices() -> Result<()> {
    for (text, count) in [
        ("{T[x,y]:x>=0 and y>=0 and x+y<=0}", 1),
        ("{T[x,y]:x>=0 and y>=0 and x+y<=-1}", 0),
        ("{T[x,y]:x+y=1 and x=y}", 0),
    ] {
        let set: Set = text.parse()?;
        assert_eq!(bounded(|| set.count(&Values::new()))?, count.into(), "{text}");
    }
    Ok(())
}

#[test]
fn finite_fractional_vertices_with_redundant_supports() -> Result<()> {
    // The last two supports touch the triangle only at its rational vertices.
    let set: Set =
        "{T[x,y]:x>=0 and y>=0 and 2*x+3*y<=17 and 4*x+3*y<=34 and x+3*y<=17}".parse()?;
    let points = grid([0..=8, 0..=5], |[x, y]| 2 * x + 3 * y <= 17);
    let p = Values::new();
    assert_eq!(bounded(|| set.count(&p))?, points.len().into());
    assert_eq!(bounded(|| set.moment(&[0, 1]))?.evaluate(&p)?, total(&points, &[0, 1]));
    Ok(())
}

#[test]
fn scaled_facets_restrict_the_integer_lattice_before_counting() -> Result<()> {
    // Rounding forces 2x = 3y. Write (x,y) = (3k,2k). Then 5z = 6k + 2
    // forces k = 3 mod 5, and the final coordinate is determined by y.
    let section = poly(&[
        [-4, 6, 0, 0, 1],
        [6, -9, 0, 0, 2],
        [-2, 0, 5, 0, -2],
        [2, 0, -5, 0, 2],
        [0, -7, 0, 1, 0],
        [0, 7, 0, -1, 0],
        [1, 0, 0, 0, 0],
        [-1, 0, 0, 0, 1_500_000_000],
    ])?;
    assert_eq!(section.lattice_count()?, 100_000_000.into());
    Ok(())
}

#[test]
fn unbounded_sections_need_an_integer_base_point() -> Result<()> {
    let line = |b: i64| poly(&[[1, 1, 0, -b], [-1, -1, 0, b], [1, -1, 0, 0], [-1, 1, 0, 0]]);
    assert_eq!(line(1)?.lattice_count()?, 0.into());
    assert_eq!(line(2)?.lattice_count(), Err(Error::Unbounded));
    Ok(())
}

#[test]
fn specialization_respects_the_request_budget() -> Result<()> {
    let triangle = poly(&[[1, 0, 0], [0, 1, 0], [-1, -1, 10]])?;
    let full = Request::default();
    assert_eq!(full.run(|| triangle.lattice_count())?, 66.into());
    assert!(full.count(Work::Direction) > 0);
    stops(full.total() - 1, || triangle.lattice_count());
    Ok(())
}

#[test]
fn symbolic_vertex_guards_include_ties_and_fractional_apices() -> Result<()> {
    let set: Set =
        "[N,M]->{T[x,y,z]:x>=0 and y>=0 and z>=0 and 17*x+y+3*z<=N and 17*x+y+5*z<=M}".parse()?;
    let bindings = [(-1, 3), (0, 0), (17, 18), (34, 34), (35, 38), (31, 29)];
    check_moments(&set, &[&[], &[0, 2]], bindings.map(|(n, m)| [("N", n), ("M", m)]), |[n, m]| {
        grid([0..=2, 0..=38, 0..=12], |[x, y, z]| {
            17 * x + y + 3 * z <= n && 17 * x + y + 5 * z <= m
        })
    })
}

#[test]
fn congruence_cycles_count_partial_periods_with_bounded_work() -> Result<()> {
    for d in [83, 84, 85, 86, 1009, 1_000_002, 1_000_003_i64] {
        let domain: Set = format!(
            "[N]->{{T[i,j,k]:0<=i<N and 0<=j<N and 0<=k<N
            and (i+j)%{d}=0 and (j+k)%{d}=0 and (k+i)%{d}=0}}"
        )
        .parse()?;
        let count = domain.cardinality()?;
        for n in [-1, 0, 1, d / 2, d / 2 + 1, d - 1, d, d + 1, 1_000_000_000_000] {
            // All three indices have the same residue, and twice it is zero.
            let triples = |r| i128::from((n.max(0) + d - 1 - r) / d).pow(3);
            let expected = triples(0) + if d % 2 == 0 { triples(d / 2) } else { 0 };
            assert_eq!(count.evaluate(&parameter(n))?, expected.into(), "{d} {n}");
        }
    }
    Ok(())
}

#[test]
fn adjacent_periods_keep_the_middle_coordinate_shared() -> Result<()> {
    for d in [17, 101, 1009, 1_000_003_i64] {
        let domain: Set = format!(
            "[N]->{{T[i,j,k]:0<=i<N and 0<=j<N and 0<=k<N
            and (i+j)%{d}=0 and (j+k)%{}=0}}",
            d + 2
        )
        .parse()?;
        let count = domain.cardinality()?;
        let n = 100 * d * (d + 2);
        let expected = i128::from(n) * i128::from(n / d) * i128::from(n / (d + 2));
        assert_eq!(count.evaluate(&parameter(n))?, expected.into());
        for n in [0, 1, d - 1, d, d + 1, 2 * d + 7] {
            let expected: i64 = (0..n)
                .map(|j| {
                    let choices = |step: i64| (n + step - 1 - (-j).rem_euclid(step)) / step;
                    choices(d) * choices(d + 2)
                })
                .sum();
            assert_eq!(count.evaluate(&parameter(n))?, expected.into(), "{d} {n}");
        }
    }
    Ok(())
}

#[test]
fn lattice_offsets_preserve_empty_fibers_and_mixed_moments() -> Result<()> {
    let domain: Set = "[P]->{T[i,j,k]:-5<=i<=5 and -4<=j<=6 and -3<=k<=7
        and (i+j)%6=0 and (j+k)%6=0 and (k+i-P)%6=0}"
        .parse()?;
    check_moments(&domain, &[&[], &[0, 1]], (-8..=8).map(|p| [("P", p)]), |[p]| {
        grid([-5..=5, -4..=6, -3..=7], |[i, j, k]| {
            (i + j) % 6 == 0 && (j + k) % 6 == 0 && (k + i - p) % 6 == 0
        })
    })
}

#[test]
fn shuffled_squares_count_only_new_points_with_linear_work() -> Result<()> {
    for k in [64_u32, 128] {
        let clauses = (0..k)
            .map(|j| {
                let i = (j * 37) % k;
                format!("T[x,y]:{i}<=x<N+{i} and {i}<=y<N+{i}")
            })
            .collect::<Vec<_>>()
            .join(";");
        let domain: Set = format!("[N]->{{{clauses}}}").parse()?;
        let linear = |axes: &[usize]| {
            let request = Request::default();
            let sum = request.run(|| domain.moment(axes));
            assert!(request.count(Work::Region) <= 64 * usize::try_from(k).unwrap());
            sum
        };
        let (count, moment) = (linear(&[])?, linear(&[0])?);
        for n in [-1, 0, 1, 2, 7, 128, 1_000_000_000_000_i64] {
            let params = parameter(n);
            let width = i128::from(n.max(0));
            let size = width * width + i128::from(k - 1) * (2 * width - 1).max(0);
            // Reflection about the center of the union pairs the x coordinates.
            let sum = size * i128::from(n + i64::from(k) - 2) / 2;
            assert_eq!(count.evaluate(&params)?, size.into());
            assert_eq!(moment.evaluate(&params)?, sum.into());
            assert_eq!(domain.count(&params)?, size.into());
        }
    }
    Ok(())
}

#[test]
fn irregular_unions_preserve_counts_and_signed_moments() -> Result<()> {
    for shape in [
        "[N]->{T[x,y]:0<=x<N and 0<=y<N; T[x,y]:1<=x<N+1 and 6<=y<N+6;
                T[x,y]:2<=x<N+2 and 6<=y<N+6; T[x,y]:3<=x<N+3 and 0<=y<N}",
        "[N]->{T[x,y]:0<=x+y<N and -2<=y<N; T[x,y]:1<=x+y<N+1 and -3<=y<N-1;
                T[x,y]:3<=x+y<N+3 and -4<=y<N-2}",
        "[N]->{T[x,y]:0<=x<N and 0<=y<N and y%2=0;
                T[x,y]:1<=x<N+1 and 0<=y<N and y%2=1;
                T[x,y]:2<=x<N+2 and 0<=y<N and y%2=0}",
    ] {
        let domain: Set = shape.parse()?;
        let count = domain.cardinality()?;
        let mixed = domain.moment(&[0, 1])?;
        for n in -1..=10 {
            let params = parameter(n);
            let points = domain.points(&params, 512)?;
            let sum: Int = points.iter().map(|p| &p.coordinates[0] * &p.coordinates[1]).sum();
            assert_eq!(count.evaluate(&params)?, points.len().into(), "{shape} {n}");
            assert_eq!(mixed.evaluate(&params)?, sum, "{shape} {n}");
        }
    }
    Ok(())
}
