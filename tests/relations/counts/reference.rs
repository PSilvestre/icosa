//! Counts and moments that take the bounded projection first.
use super::{Error, Int, Result, Set, Space, Values};
use crate::grid;
use icosa::{
    Request,
    algebra::{
        BasicPiece, Dim, LinearForm, Test,
        Test::{Equal, Nonnegative, Unequal},
    },
    projection_reference::measure,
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
    for (axes, expected) in [(&[][..], 3), (&[0], -9), (&[0, 0], 35)] {
        let query = || match axes {
            [] => graph.count(&p),
            [i] => graph.sum(*i, &p),
            _ => graph.moment(axes)?.evaluate(&p),
        };
        assert_eq!(query()?, expected.into());
        let (actual, s) = measure(query)?;
        assert_eq!((actual, s.bounded), (expected.into(), 1));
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
    assert_eq!((count, s.bounded), (3.into(), 1));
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
    assert_eq!((count, s.bounded), (5.into(), 1));
    Ok(())
}

#[test]
fn constant_image_counts_once_and_restores_its_offset() -> Result<()> {
    let graph = lift(1, [([1, 0, 7], Equal), ([0, 1, 3], Nonnegative), ([0, -1, 3], Nonnegative)])?;
    let p = Values::new();
    let (count, s) = measure(|| graph.count(&p))?;
    assert_eq!((count, s.bounded), (1.into(), 1));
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
fn free_witnesses_without_a_common_value_give_an_empty_image() -> Result<()> {
    // The difference of the witnesses is free, but their sum has no value.
    let empty = lift(
        2,
        [([1, 1, 1, -3], Nonnegative), ([-1, 0, 0, 1], Nonnegative), ([0, -1, -1, 1], Nonnegative)],
    )?;
    let (count, s) = measure(|| empty.count(&Values::new()))?;
    assert_eq!((count, s.bounded, s.unbounded), (Int::ZERO, 1, 0));
    Ok(())
}
