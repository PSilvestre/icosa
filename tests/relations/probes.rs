use icosa::{Point, Request, Result, Set, Values, runtime::Work};

type Member = fn(i64, i64) -> bool;

fn points_where(member: impl Fn(i64, i64) -> bool) -> Vec<Point> {
    let grid = (-2..=9).flat_map(|i| (-2..=9).map(move |j| (i, j)));
    grid.filter(|&(i, j)| member(i, j)).map(|(i, j)| Point::new("P", [i, j])).collect()
}

fn assert_points(set: &Set, expected: &[Point], what: &str) -> Result<()> {
    let points = set.points(&Values::new(), 400)?;
    assert_eq!(points.len(), expected.len(), "{what}: {set}");
    assert!(expected.iter().all(|p| points.contains(p)), "{what}: {set}");
    Ok(())
}

// Each left side lies in the grid. A right side can be unbounded, have holes, or need a
// witness of its own, so subtraction and pruning meet occupied and empty pieces of each kind.
const CASES: [(&str, Member, &str, Member); 7] = [
    (
        "{ P[i,j] : 0<=i<=7 and 0<=j<=7 }",
        |i, j| (0..=7).contains(&i) && (0..=7).contains(&j),
        "{ P[i,j] : 2<=i<=5 and 1<=j<=i }",
        |i, j| (2..=5).contains(&i) && 1 <= j && j <= i,
    ),
    (
        "{ P[i,j] : 0<=i<=7 and i<=j<=7 }",
        |i, j| 0 <= i && i <= j && j <= 7,
        "{ P[i,j] : j=i+1; P[i,j] : i+j=6 }",
        |i, j| j == i + 1 || i + j == 6,
    ),
    (
        "{ P[i,j] : 0<=i<=7 and 0<=j<=7 and (i+j)%3=0 }",
        |i, j| (0..=7).contains(&i) && (0..=7).contains(&j) && (i + j) % 3 == 0,
        "{ P[i,j] : i%2=0 and j>=3 }",
        |i, j| i.rem_euclid(2) == 0 && j >= 3,
    ),
    (
        "{ P[i,j] : 0<=i<=7 and 3*floor(i/3)<=j<=i }",
        |i, j| (0..=7).contains(&i) && 3 * i.div_euclid(3) <= j && j <= i,
        "{ P[i,j] : j!=4 and 2<=i }",
        |i, j| j != 4 && 2 <= i,
    ),
    (
        "{ P[i,j] : 0<=i<=7 and 0<=j<=7 }",
        |i, j| (0..=7).contains(&i) && (0..=7).contains(&j),
        "{ P[i,j] : exists (q: i-1<=3q<=i and j>=q) }",
        |i, j| i.rem_euclid(3) != 2 && j >= i.div_euclid(3),
    ),
    (
        "{ P[i,j] : 0<=i<=7 and 0<=j<=7 and i!=j }",
        |i, j| (0..=7).contains(&i) && (0..=7).contains(&j) && i != j,
        "{ P[i,j] : 2i<=3j+1 and j<=5; P[4,j] }",
        |i, j| (2 * i <= 3 * j + 1 && j <= 5) || i == 4,
    ),
    (
        "{ P[i,j] : 0<=i<=7 and 0<=j<=7 and 2j<=3i }",
        |i, j| (0..=7).contains(&i) && (0..=7).contains(&j) && 2 * j <= 3 * i,
        "{ P[i,j] : i<=9 and -1<=j and i+j>=3 and 5i-3j<=20 }",
        |i, j| i <= 9 && -1 <= j && i + j >= 3 && 5 * i - 3 * j <= 20,
    ),
];

#[test]
fn subtraction_keeps_exactly_the_points_outside_each_guard() -> Result<()> {
    for (a, in_a, b, in_b) in CASES {
        let (left, right): (Set, Set) = (a.parse()?, b.parse()?);
        let what = format!("{a} - {b}");
        let expected = points_where(|i, j| in_a(i, j) && !in_b(i, j));
        let outside = left.difference(&right)?;
        assert_points(&outside, &expected, &what)?;
        assert_points(&outside.simplify()?, &expected, &what)?;
        assert_eq!(left.is_subset(&right)?, expected.is_empty(), "{what}");
        let inside = left.intersection(&right)?;
        assert!(inside.is_subset(&right)? && outside.intersection(&right)?.is_empty()?, "{what}");
    }
    Ok(())
}

#[test]
fn pruning_keeps_every_constraint_that_excludes_a_point() -> Result<()> {
    for (a, in_a, b, in_b) in CASES {
        let (set, context): (Set, Set) = (a.parse()?, b.parse()?);
        assert_points(&set.simplify()?, &points_where(in_a), a)?;
        let gist = set.gist(&context)?;
        let both = points_where(|i, j| in_a(i, j) && in_b(i, j));
        assert_points(&gist.intersection(&context)?, &both, &format!("{a} gist {b}"))?;
        // A constraint that the set repeats is the only kind that may go without a context.
        let repeated = set.intersection(&set.gist(&set)?)?;
        assert_points(&repeated, &points_where(in_a), a)?;
    }
    Ok(())
}

#[test]
fn a_reused_point_never_costs_more_than_one_sample_per_probe() -> Result<()> {
    // Each of the four bounds of the inner box leaves an occupied outside piece. One probe
    // finds a point inside the guard and one probe decides each of the four pieces.
    let outer: Set = "{ P[i,j] : 0<=i<=9 and 0<=j<=9 }".parse()?;
    let inner: Set = "{ P[i,j] : 3<=i<=6 and 3<=j<=6 }".parse()?;
    let request = Request::default();
    let rest = request.run(|| outer.difference(&inner))?;
    assert_eq!(rest.piece_count(), 4);
    assert_eq!(rest.count(&Values::new())?, 84.into());
    assert!(request.count(Work::Sample) <= 5);
    assert_eq!(request.count(Work::Pivot) + request.count(Work::Elimination), 0);
    Ok(())
}

#[test]
fn subtracting_a_run_of_points_is_bounded_in_any_order() -> Result<()> {
    let all: Set = "{ P[i] : -1 <= i <= 512 }".parse()?;
    let ends: Set = "{ P[-1]; P[512] }".parse()?;
    let mut points: Vec<_> = (0..512).collect();
    for order in 0..3 {
        match order {
            0 => points.reverse(),
            1 => points.sort_by_key(ToString::to_string),
            _ => points.sort_by_key(|i| (i % 2 == 0, *i)),
        }
        for encoding in 0..3 {
            let pieces = points
                .iter()
                .map(|i| match encoding {
                    0 => format!("P[{i}]"),
                    1 => format!("P[i]: {i}<=i<={i}"),
                    _ if i % 2 == 0 => format!("P[i]: -i=-{i}"),
                    _ => format!("P[i]: {}<=2*i<={}", 2 * i, 2 * i + 1),
                })
                .collect::<Vec<_>>();
            let excluded = format!("{{ {} }}", pieces.join("; ")).parse()?;
            let request = Request::new(Some(256), None).with_workspace_limit(0);
            assert!(request.run(|| all.difference(&excluded))?.is_equal(&ends)?);
        }
    }
    Ok(())
}

#[test]
fn subtraction_preserves_gaps_and_conditions_on_parallel_equalities() -> Result<()> {
    let region: Set = "[N]->{P[i,j]: -3<=i-j<=3}".parse()?;
    let skip: Set = "[N]->{P[i,j]:2<=i-j<=2 and j>=N; P[i,j]:j-i=1 and j>=N;
        P[i,j]:i-j=1 and j>=N; P[i,j]:i-j=-2 and j>=N}"
        .parse()?;
    let rest: Set = "[N]->{P[i,j]: -3<=i-j<=3 and (j<N or i=j or i-j=3 or i-j=-3)}".parse()?;
    assert!(region.difference(&skip)?.is_equal(&rest)?);
    let mixed: Set = "[N]->{P[i,j]:1<=i-j<=1 and j>=N; P[i,j]:i-j=2 and j<N}".parse()?;
    let kept: Set = "[N]->{P[i,j]:i-j=1 and j<N; P[i,j]:i-j=2 and j>=N}".parse()?;
    let both: Set = "[N]->{P[i,j]:1<=i-j<=2}".parse()?;
    assert!(both.difference(&mixed)?.is_equal(&kept)?);
    Ok(())
}
