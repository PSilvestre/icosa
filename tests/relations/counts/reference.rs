//! Fixed probes of the same operations used to project a bounded lift.
use super::{Error, Int, Result, Set, Space, Values};
use crate::{grid, poly};
use icosa::{
    BasicPiece, Dim, LinearForm, Matrix, Request, Test,
    Test::{Equal, Nonnegative, Unequal},
    projection_reference::{Probe, cross_check, measure, replay},
};
use std::collections::BTreeSet;

// Dense rows name the visible axes first, then the witnesses, then the constant.
fn lift<const N: usize, const R: usize>(hidden: usize, rows: [([i64; N], Test); R]) -> Result<Set> {
    let visible = N - hidden - 1;
    let axes = || (0..visible).map(Dim::Input).chain((0..hidden).map(Dim::Local));
    let form = |row: [i64; N]| LinearForm {
        constant: row[N - 1].into(),
        terms: axes().zip(row).filter(|&(_, c)| c != 0).map(|(dim, c)| (dim, c.into())).collect(),
    };
    let constraints = rows.into_iter().map(|(row, test)| (form(row), test)).collect();
    let piece = BasicPiece { locals: vec![None; hidden], constraints };
    Set::from_basic_spaces(&[], [(&Space::tuple("T", visible)?, [piece])])
}

#[test]
fn scaled_square_merges_the_shared_witness() -> Result<()> {
    let graph = lift(
        2,
        [
            ([1, -2, -2, 5], Equal),
            ([0, 1, 0, 0], Nonnegative),
            ([0, -1, 0, 1], Nonnegative),
            ([0, 0, 1, 0], Nonnegative),
            ([0, 0, -1, 1], Nonnegative),
        ],
    )?;
    let p = Values::new();
    let slice = |x: i64| poly(&[[1, 0, -x], [-1, 0, x], [0, 1, 0], [0, -1, 1]]);
    let support = poly(&[[1, -2, 5], [-1, 2, -5], [0, 1, 0], [0, -1, 2]])?;
    let (a, b) = (slice(0)?, slice(1)?);
    let map = Matrix::from([[2, 2, -5]]);
    for (axes, expected) in [(&[][..], 3), (&[0], -9), (&[0, 0], 35)] {
        let probe = Probe::Slices { pieces: [&a, &b], map: &map, support: &support, axes };
        let (answer, stats) = cross_check(|| replay(probe))?;
        assert_eq!(stats.raw_moments, vec![Int::from(4), Int::from(-12)]);
        assert_eq!(answer, expected.into());
        assert_eq!((stats.matches, stats.products), (2, 0));

        let query = || match axes {
            [] => graph.count(&p),
            [i] => graph.sum(*i, &p),
            _ => graph.moment(axes)?.evaluate(&p),
        };
        assert_eq!(query()?, answer);
        let (actual, s) = cross_check(query)?;
        assert_eq!(actual, answer);
        assert_eq!((s.bounded, s.hidden, s.products), (1, 1, 0));
        assert_eq!(s.row_gcd, [Int::from(2)]);
        assert_ne!(&s.offset[0] % 2_i32, Int::ZERO);
    }
    Ok(())
}

#[test]
fn sheared_fiber_retains_one_of_two_adjacent_heights_per_key() -> Result<()> {
    let graph = lift(
        2,
        [
            ([1, 0, 0, 0], Nonnegative),
            ([-1, 0, 0, 2], Nonnegative),
            ([0, 1, -11, 0], Nonnegative),
            ([0, -1, 11, 1], Nonnegative),
            ([0, 0, 1, 0], Nonnegative),
            ([0, 0, -1, 2], Nonnegative),
        ],
    )?;
    let p = Values::new();
    let (count, s) = measure(|| graph.count(&p))?;
    assert_eq!(count, 3.into());
    assert_eq!(s.hidden, 2);
    assert!(s.height_filters > 0 && s.products > 0);
    // With two hidden coordinates each filter applies 2 * 2 shifts.
    assert_eq!(s.shifts, 4 * s.height_filters);
    let (squares, _) = measure(|| graph.moment(&[0, 0]))?;
    assert_eq!(squares.evaluate(&p)?, 5.into());
    assert!(matches!(
        measure(|| Request::new(Some(1), None).run(|| graph.count(&p))),
        Err(Error::Limit(_))
    ));
    Ok(())
}

#[test]
fn three_hidden_coordinates_drop_two_single_height_axes() -> Result<()> {
    // For each visible y, 2x-y and 2u+y belong to {0,1}. Only v can vary.
    let graph = lift(
        3,
        [
            ([1, 0, 0, 0, 2], Nonnegative),
            ([-1, 0, 0, 0, 2], Nonnegative),
            ([-1, 2, 0, 0, 0], Nonnegative),
            ([1, -2, 0, 0, 1], Nonnegative),
            ([1, 0, 2, 0, 0], Nonnegative),
            ([-1, 0, -2, 0, 1], Nonnegative),
            ([0, 0, 0, 1, 0], Nonnegative),
            ([0, 0, 0, -1, 2], Nonnegative),
        ],
    )?;
    let (count, s) = measure(|| graph.count(&Values::new()))?;
    assert_eq!(count, 5.into());
    assert_eq!((s.hidden, s.searches, s.thin), (3, 2, 2));
    assert_eq!(s.products, 0);
    Ok(())
}

#[test]
fn constant_image_counts_once_and_restores_its_offset() -> Result<()> {
    let graph = lift(1, [([1, 0, 7], Equal), ([0, 1, 3], Nonnegative), ([0, -1, 3], Nonnegative)])?;
    let p = Values::new();
    let (count, s) = cross_check(|| graph.count(&p))?;
    assert_eq!(count, 1.into());
    assert_eq!((s.bounded, s.hidden), (1, 1));
    assert_eq!(measure(|| graph.sum(0, &p))?.0, (-7).into());
    Ok(())
}

#[test]
fn singular_affine_graphs_match_distinct_signed_pairs() -> Result<()> {
    let mut seed = 4321_u32;
    let mut draw = || {
        seed = seed.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
        i64::from((seed >> 16) % 7) - 3
    };
    let params = Values::new();
    for _ in 0..16 {
        let [a, b, shift, intercept] = [draw(), draw(), draw(), draw()];
        // The second output is affine in the first, so each output row pair has rank at most one.
        let graph = lift(
            2,
            [
                ([1, 0, -a, -b, -shift], Equal),
                ([2, 1, 0, 0, -intercept], Equal),
                ([0, 0, 1, 0, 1], Nonnegative),
                ([0, 0, -1, 0, 1], Nonnegative),
                ([0, 0, 0, 1, 0], Nonnegative),
                ([0, 0, 0, -1, 2], Nonnegative),
            ],
        )?;
        let values: BTreeSet<_> =
            grid([-1..=1, 0..=2], |_| true).iter().map(|[x, y]| a * x + b * y + shift).collect();
        let mixed: i64 = values.iter().map(|z| z * (intercept - 2 * z)).sum();
        let query = || Ok((graph.count(&params)?, graph.moment(&[0, 1])?.evaluate(&params)?));
        let (actual, s) = measure(query)?;
        assert_eq!(s.bounded, 2);
        assert_eq!(actual, (values.len().into(), mixed.into()), "{a} {b} {shift} {intercept}");
        assert_eq!(query()?, actual);
    }
    Ok(())
}

#[test]
fn exclusions_and_missing_bindings_never_count_independent_witnesses() -> Result<()> {
    let p = Values::new();
    let param: Set = "[N]->{T[i]:0<=i<=N}".parse()?;
    assert_eq!(measure(|| param.count(&p)).unwrap_err(), Error::Missing("N".into()));
    let hole = lift(
        1,
        [
            ([1, 0, -7], Equal),
            ([0, 1, 1], Nonnegative),
            ([0, -1, 1], Nonnegative),
            ([0, 1, 0], Unequal),
        ],
    )?;
    let union: Set = "{T[i]:0<=i<=2; T[i]:2<=i<=4}".parse()?;
    for (set, expected) in [(hole, 1), (union, 5)] {
        let (count, s) = measure(|| set.count(&p))?;
        assert_eq!(count, expected.into());
        assert_eq!((s.excluded, s.bounded), (1, 0));
    }
    Ok(())
}

#[test]
fn a_missing_height_or_deleted_predecessor_cannot_end_filtering() -> Result<()> {
    for (h, d) in [(9, 10), (2, 4)] {
        let p = poly(&[[1, 0, 0], [-1, 0, h], [1, d, -h], [1 - d, -d, (d - 1) * h]])?;
        for (early, expected_shifts) in [(true, 2), (false, 8)] {
            let (answer, s) = cross_check(|| replay(Probe::Heights(&p, early)))?;
            assert_eq!(s.height_sums, vec![Int::ZERO]);
            assert_eq!(answer, Int::from(1));
            assert_eq!(s.shifts, expected_shifts);
            assert_eq!(s.products, s.shifts);
            assert_eq!(s.matches, s.shifts + s.collisions.len());
            if early {
                assert_eq!(s.collisions, vec![Int::from(2), Int::ZERO]);
            }
        }
    }
    Ok(())
}

#[test]
fn flat_fibers_project_and_only_bounded_inputs_are_admitted() -> Result<()> {
    // The hidden fiber at each key is a segment of u = 2*v or a single point.
    for (length, count) in [(3, 4), (0, 4)] {
        let flat = poly(&[
            [1, 0, 0, 0],
            [-1, 0, 0, 3],
            [0, 1, -2, 0],
            [0, -1, 2, 0],
            [0, 0, 1, 0],
            [0, 0, -1, length],
        ])?;
        for early in [false, true] {
            assert_eq!(replay(Probe::Products(&flat, 1, early))?, count.into());
        }
    }
    let line = poly(&[[1, 0, 0], [-1, 0, 2]])?;
    let ray = poly(&[[1, 0, 0], [-1, 0, 2], [0, 1, 0]])?;
    let contradiction = poly(&[[1, 1, -3], [-1, 0, 1], [0, -1, 1]])?;
    for p in [&line, &ray, &contradiction] {
        for probe in [Probe::Geometry(p, 1), Probe::Products(p, 1, false)] {
            assert!(matches!(replay(probe), Err(Error::Invalid(_))));
        }
    }
    // The difference of the witnesses is free, but their sum has no value.
    let empty = lift(
        2,
        [([1, 1, 1, -3], Nonnegative), ([-1, 0, 0, 1], Nonnegative), ([0, -1, -1, 1], Nonnegative)],
    )?;
    let (count, s) = measure(|| empty.count(&Values::new()))?;
    assert_eq!((count, s.bounded, s.unbounded), (Int::ZERO, 1, 0));
    Ok(())
}

#[test]
fn a_long_height_interval_stays_compact() -> Result<()> {
    let p = poly(&[[1, 0, 0], [-1, 0, 1_000_000_000], [0, 1, 0], [0, -1, 0]])?;
    let (keys, s) = measure(|| replay(Probe::Heights(&p, false)))?;
    assert_eq!(keys, Int::ONE);
    assert_eq!(s.scanned_keys, 0);
    assert_eq!(s.shifts, 8);
    Ok(())
}

#[test]
fn prescribed_height_needs_a_valid_gap_bound() -> Result<()> {
    let p = poly(&[[1, -9, 0], [-1, 9, 0], [0, 1, 0], [0, -1, 1]])?;
    for early in [false, true] {
        assert!(matches!(replay(Probe::Heights(&p, early)), Err(Error::Invalid(_))));
    }
    Ok(())
}

#[test]
fn dyadic_cells_keep_one_witness_per_nonempty_bucket() -> Result<()> {
    let mut rays = Matrix::from([[1, 0, 1], [0, 1, 1], [0, 0, 1]]);
    rays[2][2] = Int::from(1) << 40usize;
    let (cells, s) = measure(|| replay(Probe::Cells(&rays)))?;
    assert_eq!(cells, 79.into());
    assert_eq!(s.occupied, 79);
    assert!(s.prefixes < 68_920);
    Ok(())
}

#[test]
fn thin_certificates_short_circuit_before_dual_pairs() -> Result<()> {
    let p = poly(&[
        [1, 0, 0, 0, 0],
        [-1, 0, 0, 0, 2],
        [-1, 2, 0, 0, 0],
        [1, -2, 0, 0, 1],
        [0, 0, 1, 0, 0],
        [0, 0, -1, 0, 2],
        [0, 0, 0, 1, 0],
        [0, 0, 0, -1, 2],
    ])?;
    let (leaves, s) = measure(|| replay(Probe::Geometry(&p, 1)))?;
    assert_eq!(leaves, 1.into());
    assert_eq!(s.thin, 1);
    assert_eq!(s.searches, 2);
    assert!(matches!(
        Request::new(Some(1), None).run(|| replay(Probe::Geometry(&p, 1))),
        Err(Error::Limit(_))
    ));
    Ok(())
}

#[test]
fn chamber_guards_stay_visible_after_exposing_a_height() -> Result<()> {
    let mut rows = vec![
        [1, 0, 0, 0, 0],
        [-1, 0, 0, 0, 4],
        [0, 1, 0, 0, 0],
        [0, 0, 1, 0, 0],
        [0, 0, -1, 0, 37],
        [0, 0, 0, 1, 0],
        [0, 0, 0, -1, 38],
    ];
    for t in 0..3 {
        rows.push([-4 * t, -1, 0, 0, 36 + 4 * t * t]);
    }
    let p = poly(&rows)?;
    let (leaves, s) = measure(|| replay(Probe::Geometry(&p, 1)))?;
    assert_eq!(leaves, 3.into());
    assert_eq!(s.searches, 4);
    assert_eq!(s.hidden_rows, 8 + 3 * 4);
    assert_eq!(s.products, 0);
    Ok(())
}
