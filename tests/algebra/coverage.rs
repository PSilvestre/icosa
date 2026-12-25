use super::{form, names, plain, points, same, stops};
use icosa::algebra::Dim::{Input, Local};
use icosa::{
    Error, Point, Request, Result, Set, Space, Values,
    algebra::{BasicPiece, Test},
    runtime::Limit,
};

#[test]
fn parallel_bounds_respect_signs_holes_and_large_intercepts() -> Result<()> {
    let offset = "123456789012345678901234567890";
    for (lower, upper, expected) in [
        ("3i+4j >= 7", "3i+4j <= 5", false),
        ("3i+4j >= 7", "3i+4j <= 7", true),
        ("-3i-4j >= -7", "3i+4j = 9", false),
        ("3i+4j >= 8", "3i+4j = 7", false),
        ("3i+4j >= 7", "3i+4j = 7", true),
        ("3i+4j >= 7", "3i-4j <= 5", true),
    ] {
        let set: Set = format!("{{ A[i,j] : {lower} and {upper} and 3i+4j != 12 }}").parse()?;
        assert_eq!(!set.is_empty()?, expected, "{lower} and {upper}");
    }
    let set: Set = format!("{{ A[i,j] : {offset} <= 3i+4j <= {offset} }}").parse()?;
    assert!(!set.is_empty()?);
    let impossible: Set = format!("{{ A[i,j] : {offset}+3 <= 3i+4j <= {offset} }}").parse()?;
    assert!(impossible.is_empty()?);
    Ok(())
}

#[test]
fn repeated_wide_floors_cover_a_partition_within_budget() -> Result<()> {
    let floor = Some((form(1, &[(Input(0), 1)]), 256.into()));
    let pieces = (-6..6).map(|i| BasicPiece {
        locals: vec![floor.clone(), floor.clone()],
        constraints: vec![
            (form(-256 * i, &[(Input(0), 1)]), Test::Nonnegative),
            (form(256 * i + 255, &[(Input(0), -1)]), Test::Nonnegative),
            (form(0, &[(Input(1), 1), (Local(0), -1)]), Test::Nonnegative),
            (form(1, &[(Input(1), -1), (Local(1), 1)]), Test::Nonnegative),
        ],
    });
    let partition = points(2, pieces)?;
    let band: Set =
        "{ A[x,y] : -1536 <= x < 1536 and floor((x+1)/256) <= y <= floor((x+1)/256)+1 }".parse()?;
    let bounded = || Request::new(Some(5_000), None);
    assert!(bounded().run(|| band.is_equal(&partition))?);
    assert!(bounded().run(|| band.difference(&partition))?.is_empty()?);
    let mut known = partition.clone();
    let delta = bounded().run(|| known.try_extend(&band, 4096))?.unwrap();
    assert_eq!(delta.piece_count(), 0);
    assert_eq!(known.to_string(), partition.to_string());
    stops(1, || band.is_subset(&partition));
    Ok(())
}

#[test]
fn adjacent_floor_offsets_leave_one_residue_without_period_expansion() -> Result<()> {
    let mut known: Set = "[N] -> { X[i,j] : 0 <= i < N and
        256*floor(i/256) >= i + 256*j - 1279 and
        256*floor((i+1)/256) <= i - 256*j + 1024 }"
        .parse()?;
    let candidate = "[N] -> { X[i,j] : 0 <= i < N and 0 <= j <= 4 }".parse()?;
    let original = known.to_string();
    assert!(known.try_extend(&candidate, 3)?.is_none());
    assert_eq!(known.to_string(), original);
    stops(1, || known.try_extend(&candidate, 4096));
    assert_eq!(known.to_string(), original);

    let bounded = || Request::new(Some(512), None);
    let delta = bounded().run(|| known.try_extend(&candidate, 4096))?.unwrap();
    let expected = "[N] -> { X[i,4] : 0 <= i < N and i % 256 = 255 }".parse()?;
    assert!(bounded().run(|| delta.is_equal(&expected))?);
    let all = "[N] -> { X[i,j] : 0 <= i < N and j <= 4 }".parse()?;
    assert!(bounded().run(|| known.is_equal(&all))?);
    assert_eq!(bounded().run(|| known.try_extend(&candidate, 4096))?.unwrap().piece_count(), 0);
    Ok(())
}

/// `n` boxes in a row along `i`, all with `j` from `start`.
fn boxes(n: usize, start: usize) -> Result<Set> {
    let one = |k| format!("A[i,j]: {}<=i<={} and {start}<=j<={}", 5 * k, 5 * k + 2, start + 2);
    format!("{{ {} }}", (0..n).map(one).collect::<Vec<_>>().join("; ")).parse()
}

#[test]
fn subtraction_of_many_disjoint_pieces_is_limited_only_by_the_request() -> Result<()> {
    let row = |n: i32, shift: i32| -> Result<Set> {
        let points = (0..n).map(|k| format!("A[{},{shift}]", 3 * k + shift));
        format!("{{ {} }}", points.collect::<Vec<_>>().join("; ")).parse()
    };
    let (points, others) = (row(257, 0)?, row(256, 1)?);
    assert_eq!(points.difference(&others)?, points);
    assert!(!points.is_subset(&others)?);
    assert!(points.is_subset(&others.union(&points))?);
    stops(100, || points.difference(&others));

    let (wide, others) = (boxes(512, 0)?, boxes(256, 9)?);
    assert_eq!(wide.difference(&others)?, wide);
    assert!(!wide.is_subset(&others)?);
    stops(100, || wide.difference(&others));
    Ok(())
}

/// The names of `n` axes, and `lo <= x <= hi` for each of them.
fn ranges(n: usize, lo: i32, hi: i32) -> (String, Vec<String>) {
    let names: Vec<_> = (0..n).map(|i| format!("x{i}")).collect();
    let bounds = names.iter().map(|x| format!("{lo}<={x}<={hi}")).collect();
    (names.join(","), bounds)
}

#[test]
fn a_complement_with_exponentially_many_pieces_ends_at_a_cap() {
    let (axes, strips) = ranges(40, 0, 1);
    let outside = format!("{{ [{axes}] : not ({}) }}", strips.join(" or ")).parse::<Set>();
    assert!(matches!(outside, Err(Error::Limit(Limit::Cap(_)))));
}

#[test]
fn a_subset_test_with_exponentially_many_parts_ends_at_a_cap() -> Result<()> {
    let (axes, sides) = ranges(19, 0, 3);
    let (_, mut guards) = ranges(17, 1, 2);
    // Together these four guards cover everything, but no cheap test sees it.
    for x in ["x17<=1", "x17>=2"] {
        guards.extend(["x18<=1", "x18>=2"].map(|y| format!("({x} and {y})")));
    }
    let cube: Set = format!("{{ [{axes}] : {} }}", sides.join(" and ")).parse()?;
    let cover: Set = format!("{{ [{axes}] : {} }}", guards.join(" or ")).parse()?;
    assert!(matches!(cube.is_subset(&cover), Err(Error::Limit(Limit::Cap(_)))));
    Ok(())
}

#[test]
fn a_union_above_the_cap_on_added_pieces_can_still_be_split() -> Result<()> {
    let n = 65_600;
    let piece = |k: i32| {
        plain(vec![
            (form(-5 * k, &[(Input(0), 1)]), Test::Nonnegative),
            (form(5 * k + 3, &[(Input(0), -1)]), Test::Nonnegative),
        ])
    };
    let intervals = points(1, (0..n).map(piece))?;
    let middle: Set = "{ A[i] : 1<=i<=2 }".parse()?;
    let rest = intervals.difference(&middle)?;
    assert_eq!(rest.piece_count(), usize::try_from(n).unwrap() + 1);
    assert!(rest.is_subset(&"{ A[i] : i<=0 or i>=3 }".parse()?)?);
    Ok(())
}

#[test]
fn separate_pieces_stay_apart_and_neighbours_merge() -> Result<()> {
    let gaps: Set =
        "[N] -> { A[i,j] : 0<=i<=N and 0<=j<=2; A[i,j] : 0<=i<=N and 4<=j<=6 }".parse()?;
    assert_eq!(gaps.simplify()?.piece_count(), 2);
    let filled = gaps.union(&"[N] -> { A[i,3] : 0<=i<=N }".parse()?).simplify()?;
    assert_eq!(filled.piece_count(), 1);
    same(&filled, "[N] -> { A[i,j] : 0<=i<=N and 0<=j<=6 }")?;
    // Two multiples of three leave no integer between the bounds of the coupled form.
    let coupled: Set = "{ A[i,j] : i=3j and 0<=i<=3; A[i,j] : i=3j and 6<=i<=9 }".parse()?;
    assert_eq!(coupled.simplify()?.piece_count(), 1);
    Ok(())
}

#[test]
fn a_request_limits_the_comparisons_of_coalesce() -> Result<()> {
    let wide = boxes(512, 0)?;
    stops(100, || Ok(wide.coalesce()));
    assert_eq!(wide.coalesce().piece_count(), 512);
    Ok(())
}

#[test]
fn nested_floors_have_clause_local_offsets_and_residue_guards() -> Result<()> {
    // A tighter upper bound on the remainder rules out x = 2 mod 3.
    let piece = |shift| BasicPiece {
        locals: vec![
            Some((form(shift, &[(Input(0), 1)]), 3.into())),
            Some((form(0, &[(Local(0), 1)]), 2.into())),
        ],
        constraints: vec![
            (form(1 - shift, &[(Input(0), -1), (Local(0), 3)]), Test::Nonnegative),
            (form(0, &[(Local(1), 1)]), Test::Nonnegative),
        ],
    };
    let guards = points(1, [piece(0), piece(3)])?;
    let domain: Set = "{ A[x] : -8 <= x <= 8 }".parse()?;
    let rest = domain.difference(&guards)?;
    let expected: Vec<_> = (-8i32..=8)
        .filter(|x| *x < -3 || x.rem_euclid(3) == 2)
        .map(|x| Point::new("A", [x]))
        .collect();
    assert_eq!(rest.points(&Values::new(), 17)?, expected);
    assert!(!domain.is_subset(&guards)?);
    let mut known = guards;
    let fresh = known.try_extend(&domain, 128)?.unwrap();
    assert_eq!(fresh.points(&Values::new(), 17)?, expected);
    Ok(())
}

#[test]
fn an_integral_equality_still_requires_divisibility() -> Result<()> {
    let multiples = |d| BasicPiece {
        locals: vec![None],
        constraints: vec![(form(0, &[(Input(0), 1), (Local(0), d)]), Test::Equal)],
    };
    let guards = points(1, [multiples(-2), multiples(-3)])?;
    let domain: Set = "{ A[x] : -6 <= x <= 6 }".parse()?;
    let rest = domain.difference(&guards)?;
    assert_eq!(rest.points(&Values::new(), 13)?, [-5, -1, 1, 5].map(|x| Point::new("A", [x])));
    assert!(!domain.is_subset(&guards)?);
    assert!(domain.is_subset(&guards.union(&rest))?);
    assert!(guards.clone().try_extend(&domain, 128)?.unwrap().is_equal(&rest)?);

    // Three disequalities exceed the optional linear probe's split budget.
    // The exact check still has to distinguish one witness from none.
    let one: Set = "{ A[x] : -6 <= x <= 6 and x != -5 and x != -1 and x != 1 }".parse()?;
    assert!(!one.is_subset(&guards)?);
    let complete = guards.union(&"{ A[5] }".parse()?);
    assert!(one.is_subset(&complete)?);
    assert!(one.difference(&complete)?.is_empty()?);
    Ok(())
}

#[test]
fn shifted_boxes_extend_only_the_uncovered_strip() -> Result<()> {
    let mut known = Set::default();
    for i in 0..32 {
        let strip = |start| format!("[N]->{{ B[x,y]: {start}<=x<{} and 0<=y<N and x+y<N }}", i + 4);
        let window: Set = strip(i).parse()?;
        let delta = known.try_extend(&window, 32)?.unwrap();
        same(&delta, &strip(if i == 0 { 0 } else { i + 3 }))?;
        assert_eq!(known.piece_count(), 1);
        assert_eq!(known.try_extend(&window, 32)?.unwrap().piece_count(), 0);
    }
    Ok(())
}

#[test]
fn sparse_updates_coalesce_only_with_a_proof_for_the_gap() -> Result<()> {
    let mut known: Set = "{ S[i]: 0<=i<=7 and i%7=0 }".parse()?;
    for (incoming, fresh, pieces) in [
        ("{ S[i]: 14<=i<=21 and i%7=0 }", "{ S[14]; S[21] }", 1),
        ("{ S[i]: 35<=i<=42 and i%7=0 }", "{ S[35]; S[42] }", 2),
        ("{ S[i]: 7<=i<=35 and i%7=0 }", "{ S[28] }", 1),
    ] {
        assert!(known.intersection(&"{ S[28] }".parse()?)?.is_empty()?);
        same(&known.try_extend(&incoming.parse()?, 64)?.unwrap(), fresh)?;
        assert_eq!(known.piece_count(), pieces, "{incoming}");
    }
    Ok(())
}

#[test]
fn extension_keeps_overlapping_guards_and_declared_spaces() -> Result<()> {
    let mut known: Set = "[P,N] -> { A[i]: 0<=i<=P; A[i]: N<=i<12 }".parse()?;
    let incoming: Set = "[N,M] -> { A[i]: 0<=i<12; B[M]; C[i]: false }".parse()?;
    let delta = known.try_extend(&incoming, 128)?.unwrap();
    same(&delta, "[P,N,M]->{ A[i]:0<=i<12 and P<i<N; B[M] }")?;
    for grown in [&delta, &known] {
        assert_eq!(grown.parameters(), names(["M", "N", "P"]));
        assert!(grown.spaces().any(|s| s == &Space::tuple("C", 1).unwrap()));
    }
    assert!(known.try_extend(&incoming, 128)?.unwrap().is_empty()?);
    Ok(())
}

#[test]
fn extension_projects_private_witnesses_before_subtraction() -> Result<()> {
    let mut known: Set = "{ A[i]: exists q: 0<=i-5q<=1 and 0<=q<8 }".parse()?;
    let incoming: Set = "{ A[i]: 0<=i<40 }".parse()?;
    same(&known.try_extend(&incoming, 256)?.unwrap(), "{ A[i]: 0<=i<40 and i%5>=2 }")?;
    assert!(known.is_equal(&incoming)?);
    Ok(())
}

#[test]
fn inconclusive_extension_never_commits_a_partial_update() -> Result<()> {
    let initial: Set = "[N]->{ Z[1] }".parse()?;
    let incoming: Set = "[M]->{ A[M]; Z[2] }".parse()?;
    let mut known = initial.clone();
    assert!(known.try_extend(&incoming, 4)?.is_none());
    assert_eq!(known.to_string(), initial.to_string());
    stops(1, || known.try_extend(&incoming, 64));
    assert_eq!(known.to_string(), initial.to_string());
    let fresh = known.try_extend(&incoming, 64)?.unwrap();
    assert!(fresh.is_equal(&incoming)?);
    assert!(known.is_equal(&initial.union(&incoming))?);
    Ok(())
}
