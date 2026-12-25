use super::{
    Error, Relation, Result, Set, Space, Values, check_moments, parameter, total, with_budget,
};
use crate::{grid, same, stops};
use std::collections::BTreeSet;

fn check(set: &Set, cases: impl IntoIterator<Item = (i64, i128, i128)>) -> Result<()> {
    let count = set.cardinality()?;
    let moment = set.moment(&[0])?;
    for (n, size, total) in cases {
        let p = parameter(n);
        assert_eq!(count.evaluate(&p)?, size.into(), "count at {n}: {set}");
        assert_eq!(moment.evaluate(&p)?, total.into(), "moment at {n}: {set}");
        assert_eq!(set.count(&p)?, size.into(), "fixed count at {n}: {set}");
        assert_eq!(set.sum(0, &p)?, total.into(), "fixed sum at {n}: {set}");
    }
    Ok(())
}

fn check_prefixes(set: &Set, points: impl Iterator<Item = i64>, bounds: &[i64]) -> Result<()> {
    let distinct: BTreeSet<_> = points.collect();
    check(
        set,
        bounds.iter().map(|&n| {
            let (size, total) =
                distinct.range(..=n).fold((0, 0), |(k, s), &i| (k + 1, s + i128::from(i)));
            (n, size, total)
        }),
    )
}

#[test]
fn clipped_tiles_count_the_input_union_without_scanning_the_grid() -> Result<()> {
    for width in [4, 8, 16, 32, 64] {
        let tiles: Relation = format!(
            "[N] -> {{ Y[i,j] -> Tile[floor(i/{width}),floor(j/{width})] : 0<=i<N and 0<=j<N }}"
        )
        .parse()?;
        let reads: Relation = "[N] -> { Y[i,j] -> X[u,v] :
            0<=u<N and 0<=v<N and i-1<=u<=i+1 and j-1<=v<=j+1 }"
            .parse()?;
        let inputs = tiles.reverse().then(&reads)?.range()?;
        let count = inputs.cardinality()?;
        for n in [-1, 0, 1, width - 1, width, width + 1, 1_000_003_i64] {
            let expected = n.max(0).pow(2).into();
            assert_eq!(inputs.count(&parameter(n))?, expected);
            assert_eq!(count.evaluate(&parameter(n))?, expected);
        }
    }
    Ok(())
}

#[test]
fn a_weaker_endpoint_guard_can_leave_a_hole_after_rounding() -> Result<()> {
    let tiles: Relation = "[N] -> { Tile[g] -> X[x] :
        0<=16*g<N and 16*g-1<=x<=16*g+16 and 0<=x<=N+1 }"
        .parse()?;
    // At N=16 the last tile ends at x=16. A fractional g would also admit x=17.
    let inputs = tiles.range()?;
    for n in 1_i64..=35 {
        let end = (n + 1).min(16 * ((n - 1) / 16 + 1));
        same(&inputs.bind(&parameter(n))?, &format!("{{ X[x] : 0<=x<={end} }}"))?;
    }
    Ok(())
}

#[test]
fn projected_sums_count_each_representable_integer_once() -> Result<()> {
    let set: Set =
        "[N]->{T[i]:0<=i<=N and exists(x,y:1009*x+1013*y=i and x>=0 and y>=0)}".parse()?;
    let bounds = [-1, 0, 1008, 1009, 1013, 2022, 1_020_095, 1_020_096, 1_022_117, 10_i64.pow(12)];
    check(
        &set,
        bounds.map(|n| {
            // The least nonnegative x lies in [0,1013). Its progression is
            // disjoint from every other such progression.
            let mut size = 0;
            let mut total = 0;
            for x in 0..1013 {
                let first = 1009 * x;
                let k = ((i128::from(n) - first).div_euclid(1013) + 1).max(0);
                size += k;
                total += first * k + 1013 * k * (k - 1) / 2;
            }
            (n, size, total)
        }),
    )
}

// A run of reachable values as long as the first generator continues
// forever. Count gaps independently of any representation of a witness.
fn gaps(weights: &[usize]) -> i64 {
    let mut reachable = vec![true];
    let mut run = 1;
    let mut gaps = 0;
    for i in 1..=weights[0] * weights[1] {
        if run == weights[0] {
            return gaps;
        }
        let found = weights.iter().any(|&w| i >= w && reachable[i - w]);
        reachable.push(found);
        if found {
            run += 1;
        } else {
            run = 0;
            gaps += 1;
        }
    }
    panic!("expected coprime first generators")
}

#[test]
fn higher_dimensional_images_count_each_sum_once() -> Result<()> {
    let n = 10_i64.pow(12);
    for (d, k) in [(37, 5), (1009, 3), (1009, 4), (1009, 5)] {
        let weights = [d, d + 4, d + 10, d + 12, d + 15];
        let vars = &["x", "y", "z", "u", "v"][..k];
        let guard = vars.iter().map(|x| format!("{x}>=0")).collect::<Vec<_>>().join(" and ");
        let sum =
            vars.iter().zip(weights).map(|(x, w)| format!("{w}*{x}")).collect::<Vec<_>>().join("+");
        let set: Set =
            format!("[N]->{{T[i]:0<=i<=N and exists({}:{guard} and i={sum})}}", vars.join(","))
                .parse()?;
        let expected = (n + 1 - gaps(&weights[..k])).into();
        assert_eq!(set.cardinality()?.evaluate(&parameter(n))?, expected);
        assert_eq!(set.count(&parameter(n))?, expected);
    }
    Ok(())
}

#[test]
fn consecutive_generators_cover_a_tail_without_residue_expansion() -> Result<()> {
    for d in [100_003_i64, 1_000_003, 1_000_000_007] {
        let set: Set = format!(
            "[N]->{{T[i]:0<=i<=N and exists(x,y,z,u,v:
            x>=0 and y>=0 and z>=0 and u>=0 and v>=0 and
            {d}*x+{}*y+{}*z+{}*u+{}*v=i)}}",
            d + 1,
            d + 2,
            d + 3,
            d + 4
        )
        .parse()?;
        // At fixed coefficient sum k the interval [dk,dk+4k] is full.
        let r = (d - 2) / 4 + 1;
        let size = r + 2 * r * (r - 1) + d * d - d * r + 1;
        let p = parameter(d * d);
        assert_eq!(set.cardinality()?.evaluate(&p)?, size.into());
        assert_eq!(set.count(&p)?, size.into());
    }
    Ok(())
}

#[test]
fn projected_unions_keep_one_signed_weight_per_visible_point() -> Result<()> {
    let set: Set = "[N]->{T[i]:0<=i<=N and exists(x,y,z,w:
        x>=0 and y>=0 and z>=0 and w>=0 and 7*x+9*y+11*z+13*w=i);
        T[i]:0<=i<=N and i%3=0}"
        .parse()?;
    let weights: Relation = "{T[i]->[2*i-13]}".parse()?;
    let expression = set.weighted(&weights)?;
    let mut values = BTreeSet::from([0]);
    for i in 1..=64 {
        if [7, 9, 11, 13].iter().any(|w| values.contains(&(i - w))) {
            values.insert(i);
        }
    }
    values.extend((0..=64).step_by(3));
    let bounds = [-1, 0, 1, 7, 9, 15, 32, 64];
    for n in bounds {
        let total = values.range(..=n).map(|&i| 2 * i - 13).sum::<i64>();
        assert_eq!(expression.evaluate(&parameter(n))?, total.into());
    }
    check_prefixes(&set, values.into_iter(), &bounds)
}

#[test]
fn weighting_an_intersection_preserves_the_lattice_of_each_image() -> Result<()> {
    let set: Set = "[N]->{T[i]:-5<=i<=N and exists(x,y,z:
        x>=0 and y>=0 and z>=0 and 5*x+7*y+6*z=i+6);
        T[i]:-5<=i<=N and exists(x:0<=x<=3 and (i-x)%7=0)}"
        .parse()?;
    let weights: Relation = "{T[i]->[3*i-7]}".parse()?;
    let p = set.weighted(&weights)?;
    let witnesses = grid([0..=8, 0..=6, 0..=6], |_| true);
    let image: BTreeSet<_> = witnesses.iter().map(|[x, y, z]| 5 * x + 7 * y + 6 * z - 6).collect();
    for n in [-6, -5, 0, 1, 7, 28] {
        let expected = (-5..=n)
            .filter(|i| image.contains(i) || i.rem_euclid(7) <= 3)
            .map(|i| 3 * i - 7)
            .sum::<i64>();
        assert_eq!(p.evaluate(&parameter(n))?, expected.into());
    }
    Ok(())
}

#[test]
fn translated_boxes_with_a_shared_floor_count_visible_points_once() -> Result<()> {
    for (axes, y) in [("x,y", 1), ("y,x", 0)] {
        let boxes = (0..12)
            .rev()
            .map(|i| {
                format!("T[{axes}]:{i}<=x<N+{i} and exists(q:0<=x-3*q<=2 and {i}<=y-2*q<N+{i})")
            })
            .collect::<Vec<_>>()
            .join(";");
        let set: Set = format!("[N]->{{{boxes}}}").parse()?;
        let count = with_budget(2048, || set.cardinality())?.expect("shared floor");
        for n in [-1, 0, 1, 7, 1_000_003_i64] {
            let area = if n > 0 { n * n + 11 * (2 * n - 1) } else { 0 };
            assert_eq!(count.evaluate(&parameter(n))?, area.into());
        }
        let diagonal: i64 = (0..12).map(|i| i + 2 * (i / 3)).sum();
        assert_eq!(set.moment(&[y])?.evaluate(&parameter(1))?, diagonal.into());
    }
    Ok(())
}

#[test]
fn shared_floors_keep_branch_specific_residue_guards() -> Result<()> {
    let set: Set = "[N]->{
        T[x,y]:-7<=x<=N and exists(q:0<=x-3*q<=1 and -2<=y-2*q<=0);
        T[x,y]:-7<=x<=N and exists(r:0<=x-3*r<=2 and 0<=y-2*r<=2)}"
        .parse()?;
    check_moments(&set, &[&[], &[1], &[0, 1]], [-8, -2, 8].map(|n| [("N", n)]), |[n]| {
        grid([-7..=n, -8..=6], |[x, y]| {
            let offset = y - 2 * x.div_euclid(3);
            (0..=2).contains(&offset) || (x.rem_euclid(3) < 2 && (-2..=0).contains(&offset))
        })
    })
}

#[test]
fn overlapping_branches_count_a_shared_floor_once() -> Result<()> {
    // Both branches use floor((i + floor(i/3)) / 5) under other names. Only the second reads
    // floor(i/7).
    let set: Set = "[N]->{
        T[i,j]:0<=i<N and exists(a,b:0<=i-3*a<=2 and 0<=i+a-5*b<=4 and 0<=j<=b);
        T[i,j]:4<=i<=N+2 and exists(b,c,a:
            0<=i-3*c<=2 and 0<=i+c-5*a<=4 and 0<=i-7*b<=6 and a-1<=j<=a+b)}"
        .parse()?;
    let axes = [&[][..], &[0], &[1], &[0, 1]];
    let bindings = [-3, 0, 1, 2, 5, 9, 16, 23].map(|n| [("N", n)]);
    check_moments(&set, &axes, bindings, |[n]| {
        grid([0..=n + 2, 0..=12], |[i, j]| {
            let shared = (i + i.div_euclid(3)).div_euclid(5);
            let first = i < n && j <= shared;
            let second = i >= 4 && (shared - 1..=shared + i.div_euclid(7)).contains(&j);
            first || second
        })
    })
}

#[test]
fn a_point_with_several_witnesses_and_guards_counts_once() -> Result<()> {
    let bounds = [-1, 0, 1, 4, 7, 14, 32];
    let windows = "[N]->{T[i]:0<=i<=N and exists(x:0<=i-5*x<=2);
        T[i]:0<=i<=N and exists(x:1<=i-7*x<=4)}"
        .parse()?;
    let member = |i: &i64| i % 5 <= 2 || (1..=4).contains(&(i % 7));
    check_prefixes(&windows, (0..=32).filter(member), &bounds)?;
    // Several steps to an earlier witness have equal length.
    let square = "[N]->{T[i]:i<=N and exists(x,y:0<=x<=3 and 0<=y<=3 and x+y=i)}".parse()?;
    check_prefixes(&square, 0..=6, &bounds)?;
    let sums = "[N]->{T[i]:i<=N and exists(x,y,z:
        x>=0 and y>=0 and z>=0 and 4*x+6*y+10*z=i)}"
        .parse()?;
    check_prefixes(&sums, (0..=32).filter(|&i| i % 2 == 0 && i != 2), &bounds)
}

#[test]
fn free_witnesses_leave_only_their_lattice() -> Result<()> {
    for (witness, step) in [
        ("exists(x,y:6*x+10*y=i)", 2),
        ("exists(x,y,z:6*x+10*y+15*z=i)", 1),
        ("exists(x,y:(i-3*x-6*y)%12=0)", 3),
    ] {
        let set = format!("[N]->{{T[i]:0<=i<=N and {witness}}}").parse()?;
        check_prefixes(&set, (0..=32).step_by(step), &[-1, 0, 1, 2, 9, 32])?;
    }
    Ok(())
}

#[test]
fn cube_with_many_witnesses_counts_distinct_sums() -> Result<()> {
    let set: Set = "{T[y]:exists(v,z:0<=3*v+5*z-y<=4 and 0<=y-2*v-5*z<=4 and 0<=z<=4)}".parse()?;
    let count = || set.count(&Values::new());
    // The image of 2x+3j+5z on [0,4]³ misses only 1 and 39 in [0,40].
    assert_eq!(count()?, 39.into());
    #[cfg(icosa_diagnostics)]
    {
        let (actual, stats) = icosa::projection_reference::measure(count)?;
        assert_eq!(actual, 39.into());
        assert_eq!(stats.bounded, 1);
    }
    Ok(())
}

#[test]
fn finite_reference_falls_back_on_hidden_and_visible_lines() -> Result<()> {
    use icosa::algebra::{
        BasicPiece,
        Dim::{Input, Local},
        LinearForm, Test,
    };

    let key = LinearForm { constant: (-7).into(), terms: vec![(Input(0), 1.into())] };
    let line = LinearForm {
        constant: 0.into(),
        terms: vec![(Local(0), 1.into()), (Local(1), (-1).into())],
    };
    let hidden = BasicPiece {
        locals: vec![None, None],
        constraints: vec![(key.clone(), Test::Equal), (line, Test::Equal)],
    };
    let visible = BasicPiece { locals: vec![], constraints: vec![(key, Test::Equal)] };
    for (arity, piece, expected) in [(1, hidden, Ok(1.into())), (2, visible, Err(Error::Unbounded))]
    {
        let set = Set::from_basic_spaces(&[], [(&Space::tuple("T", arity)?, [piece])])?;
        let count = || set.count(&Values::new());
        assert_eq!(count(), expected);
        #[cfg(icosa_diagnostics)]
        {
            let (result, stats) = icosa::projection_reference::measure(|| Ok(count()))?;
            assert_eq!(result, expected);
            assert_eq!(stats.unbounded, 1);
        }
    }
    Ok(())
}

#[test]
fn infinite_witnesses_are_distinct_from_an_infinite_image() -> Result<()> {
    let condition = "exists(x,y,z: x-y>=0 and z>=0 and 3*x-3*y+5*z<=i and (i-x+y-2*z)%7=0)";
    let set: Set = format!("[N]->{{T[i]:i<=N and {condition}}}").parse()?;
    let values = (0..=32).filter(|&i| {
        (0..=i / 3).any(|x| (0..=i / 5).any(|z| 3 * x + 5 * z <= i && (i - x - 2 * z) % 7 == 0))
    });
    check_prefixes(&set, values, &[-1, 0, 1, 3, 7, 14, 32])?;
    let infinite: Set = format!("{{T[i]:{condition}}}").parse()?;
    assert!(matches!(infinite.count(&Values::new()), Err(Error::Unbounded)));
    Ok(())
}

#[test]
fn translations_can_escape_an_excluded_residue() -> Result<()> {
    use icosa::algebra::{BasicPiece, Dim, LinearForm, Test};
    // Keep x and y as independent locals. At a fixed difference x-y,
    // shifting both by one changes x+y by two, so the forbidden residue
    // never eliminates a visible point.
    let form = |terms: &[(Dim, i64)]| LinearForm {
        constant: 0.into(),
        terms: terms.iter().map(|&(dim, c)| (dim, c.into())).collect(),
    };
    let (x, y, i) = (Dim::Local(0), Dim::Local(1), Dim::Input(0));
    let piece = BasicPiece {
        locals: vec![None, None],
        constraints: vec![
            (form(&[(Dim::Param(0), 1), (i, -1)]), Test::Nonnegative),
            (form(&[(x, 1), (y, -1)]), Test::Nonnegative),
            (form(&[(i, 1), (x, -1), (y, 1)]), Test::Nonnegative),
            (form(&[(i, 1), (x, -2), (y, 2)]), Test::Divisible(5.into(), true)),
            (form(&[(x, 1), (y, 1)]), Test::Divisible(3.into(), false)),
        ],
    };
    let set = Set::from_basic_spaces(&["N".into()], [(&Space::tuple("T", 1)?, [piece])])?;
    let points = (0..=32).filter(|&v| (0..=v).any(|d| (v - 2 * d) % 5 == 0));
    check_prefixes(&set, points, &[-1, 0, 1, 2, 4, 5, 16, 32])
}

#[test]
fn alternative_witness_pairs_count_each_visible_point_once() -> Result<()> {
    type Member = fn([i64; 3]) -> bool;
    let cases: [(&str, Member, &[i64]); 7] = [
        // A shifted pair at equal cost.
        (
            "[N]->{T[i]:0<=i<=N and exists(x,y:
                x>=-1 and y<=2 and 2*x-2*y+6<=i and (i-2*x+8*y-18)%12=0)}",
            |[i, x, y]| x >= 0 && y >= 0 && 2 * x + 2 * y <= i && (i - 2 * x - 8 * y) % 12 == 0,
            &[-1, 0, 1, 6, 8, 12, 23, 48],
        ),
        // Oblique bounds and two residues that share a witness.
        (
            "[N]->{T[i]:0<=i<=N and exists(x,y:
                x+y>=0 and x-y>=0 and 3*x+y<=i and (x-i)%3=0 and (y+i)%2=0)}",
            |[i, x, y]| y.abs() <= x && 3 * x + y <= i && (x - i) % 3 == 0 && (y + i) % 2 == 0,
            &[-1, 0, 1, 6, 8, 12, 23, 48],
        ),
        // The bound on x can require a more expensive pair.
        (
            "[N]->{T[i]:0<=i<=N and exists(x,y:
                0<=x<=1 and y>=0 and x+2*y<=i and (i-x-3*y)%5=0)}",
            |[i, x, y]| (x == 0 || x == 1) && y >= 0 && x + 2 * y <= i && (i - x - 3 * y) % 5 == 0,
            &[0, 2, 3, 7, 20],
        ),
        // Tied bounds with signed values and gaps.
        (
            "[N]->{T[i]:i<=N and exists(x,y:3*x-5*y=i and 0<=x<=10 and 0<=y<=9)}",
            |[i, x, y]| 3 * x - 5 * y == i && (0..=10).contains(&x) && (0..=9).contains(&y),
            &[-46, -45, -1, 0, 15, 30],
        ),
        // An excluded witness leaves the other representations.
        (
            "[N]->{T[i]:0<=i<=N and exists(x,y:3*x+5*y=i and x>=0 and y>=0 and x!=0)}",
            |[i, x, y]| 3 * x + 5 * y == i && x >= 1 && y >= 0,
            &[0, 5, 15, 36],
        ),
        // Two clauses share visible points.
        (
            "[N]->{T[i]:0<=i<=N and exists(x,y:3*x+5*y=i and x>=0 and y>=0);
                   T[i]:0<=i<=N and i%2=0}",
            |[i, x, y]| i >= 0 && (i % 2 == 0 || (3 * x + 5 * y == i && x >= 0 && y >= 0)),
            &[0, 4, 15, 36],
        ),
        // The interval of each witness is independent of the other.
        (
            "[N]->{T[i]:0<=i<=N and exists(x,y:i<=4*x<=2*i and i<=5*y<=2*i)}",
            |[i, x, y]| (i..=2 * i).contains(&(4 * x)) && (i..=2 * i).contains(&(5 * y)),
            &[0, 2, 4, 15, 36],
        ),
    ];
    for (text, member, bounds) in cases {
        let witnesses = grid([-48..=48, -24..=24, -24..=24], member);
        check_prefixes(&text.parse()?, witnesses.iter().map(|p| p[0]), bounds)?;
    }
    Ok(())
}

#[test]
fn independent_offsets_share_a_generator_count() -> Result<()> {
    for d in [101_i64, 1009, 1_000_003] {
        let a = d * d;
        let s: Set = format!(
            "[N]->{{T[i]:0<=i<=N and exists(x,y,z,w:
            0<=x and 0<=y and 0<=z and 0<=w and {a}*x+{}*y+{}*z+{}*w=i)}}",
            a + 1,
            a + d,
            a + d + 1
        )
        .parse()?;
        // At fixed sum k the value is a*k + u + d*v with 0<=u,v<=k.
        // The squares are disjoint until the first full block at k=d-1.
        let start = a * (d - 1);
        let prefix = (d - 1) * d * (2 * d - 1) / 6;
        let p = s.cardinality()?;
        for n in [start - 1, start, start + a] {
            assert_eq!(p.evaluate(&parameter(n))?, (prefix + n - start + 1).into());
        }
    }
    Ok(())
}

#[test]
fn layers_touching_both_ends_of_a_period_count_the_overlap_once() -> Result<()> {
    let image: Set = "[N]->{T[i]:0<=i<=N and exists(x,y:
        0<=x<=4 and 0<=y<=4 and (5*x+7*y-i)%48=0)}"
        .parse()?;
    let residues = (0..=4).flat_map(|x| (0..=4).map(move |y| (5 * x + 7 * y) % 48));
    let points = residues.flat_map(|r| (0..=2).map(move |k| r + 48 * k));
    check_prefixes(&image, points, &[-1, 0, 1, 25, 47, 48, 49, 94, 96, 129])?;
    let image: Set = "[N]->{T[i]:0<=i<=N and exists(x,y:
        0<=x<=13 and 0<=y<=5 and (44*x+33*y-i)%67=0)}"
        .parse()?;
    let residues = (0..=13).flat_map(|x| (0..=5).map(move |y| (44 * x + 33 * y) % 67));
    let points = residues.flat_map(|r| (0..=2).map(move |k| r + 67 * k));
    check_prefixes(&image, points, &[0, 1, 25, 66, 67, 130])
}

#[test]
fn narrow_modular_boxes_preserve_distinct_values_and_signed_moments() -> Result<()> {
    for d in [17_i64, 1009, 1_000_003] {
        let period = 3 * d * d + 1;
        let image: Set = format!(
            "[N]->{{T[i]:0<=i<=N and exists(x,y:
            0<=x<={d} and 0<=y<={d} and ({d}*x+{}*y-i)%{period}=0)}}",
            d + 1
        )
        .parse()?;
        // Before wrapping, equality would require x to change by d+1.
        let count = i128::from(d + 1).pow(2);
        let sum = count * i128::from(d) * i128::from(2 * d + 1) / 2;
        check(
            &image,
            [
                (-1, 0, 0),
                (0, 1, 0),
                (d, 2, d.into()),
                (period - 1, count, sum),
                (2 * period - 1, 2 * count, 2 * sum + count * i128::from(period)),
            ],
        )?;
    }
    Ok(())
}

#[test]
fn recession_can_remove_bounds_without_dropping_the_congruence() -> Result<()> {
    let image: Set = "[N]->{T[i]:0<=i<=N and exists(x,y:
        0<=x and 0<=y and -1009<=x-y<=1009 and (2018*x+2020*y-i)%6108488=0)}"
        .parse()?;
    // For each x-y the diagonal step is 4038. The 2019 differences
    // cover every even residue and no odd one.
    check(
        &image,
        [(-1, 0, 0), (1, 1, 0), (1000, 501, 250_500), (2_000_000, 1_000_001, 1_000_001_000_000)],
    )
}

#[test]
fn projected_period_does_not_need_a_residue_table() -> Result<()> {
    let a = 1_000_000_007_i128;
    let set: Set =
        format!("[N]->{{T[i]:0<=i<=N and exists(x,y:{a}*x+{}*y=i and x>=0 and y>=0)}}", a + 1)
            .parse()?;
    // At x+y=k the values fill [ak,ak+k]. These intervals are disjoint
    // for k<a and cover every integer from a² onward.
    let tail = a * a;
    let n = i64::try_from(2 * tail - 1).unwrap();
    let size = a * (a + 1) / 2 + tail;
    let total = (2 * a + 1) * (a - 1) * a * (a + 1) / 6 + (3 * tail - 1) * tail / 2;
    check(&set, [(n, size, total)])?;

    let set: Set = format!(
        "[N]->{{T[i]:0<=i<=N and exists(x,y,z:
        {a}*x+{}*y+{}*z=i and x>=0 and y>=0 and z>=0)}}",
        a + 1,
        a + 2
    )
    .parse()?;
    // With three generators the intervals [ak,ak+2k] meet from k=r onward.
    let r = (a - 1) / 2;
    let start = a * r;
    let end = i128::from(n);
    let size = r * r + end - start + 1;
    let total = (a + 1) * r * (r - 1) * (4 * r + 1) / 6 + (start + end) * (end - start + 1) / 2;
    check(&set, [(n, size, total)])
}

#[test]
fn five_generators_count_distinct_sums_within_budget() -> Result<()> {
    let n = 1_000_000_000_000_i64;
    // In each residue modulo a, the least attainable sum s leaves floor(s/a) holes.
    for (a, holes, budget) in [(17, 41, 8192), (1009, 35_393, 16_384)] {
        let set: Set = format!(
            "[N]->{{T[i]:0<=i<=N and exists(x,y,z,u,v:x>=0 and y>=0 and z>=0 and u>=0 and v>=0
                and i={a}*x+{}*y+{}*z+{}*u+{}*v)}}",
            a + 4,
            a + 10,
            a + 12,
            a + 15
        )
        .parse()?;
        let count = with_budget(budget, || set.count(&parameter(n)))?;
        assert_eq!(count, Some((n + 1 - holes).into()));
    }
    Ok(())
}

// Two congruences shear the short witness axis.
const SHEARED: &str = "{T[x,y]:exists(h:0<=h<=2 and 0<=x<=999 and 0<=y<=40
    and (-464*x-839*y-345*h)%7790=1 and (-859*x+653*y-808*h)%4=1)}";

#[test]
fn moments_of_a_sheared_witness_match_their_points() -> Result<()> {
    let set: Set = SHEARED.parse()?;
    let points = grid([0..=999, 0..=40], |[x, y]| {
        (0..=2).any(|h| {
            (-464 * x - 839 * y - 345 * h).rem_euclid(7790) == 1
                && (-859 * x + 653 * y - 808 * h).rem_euclid(4) == 1
        })
    });
    let p = Values::new();
    assert_eq!(set.count(&p)?, points.len().into());
    assert_eq!(set.sum(0, &p)?, total(&points, &[0]));
    assert_eq!(set.moment(&[0, 1])?.evaluate(&p)?, total(&points, &[0, 1]));
    Ok(())
}

#[test]
fn bounded_projection_obeys_local_and_request_limits() -> Result<()> {
    let set: Set = SHEARED.parse()?;
    let p = Values::new();
    assert!(with_budget(64, || set.count(&p))?.is_none());
    let request = icosa::Request::default();
    let count = request.run(|| set.count(&p))?;
    assert_eq!(count, 4.into());
    stops(request.total() - 1, || set.count(&p));
    Ok(())
}

// Coupled disequalities on three hidden coordinates split into many witness terms, while the
// visible box is small.
#[test]
fn small_boxes_with_hidden_disequalities_take_bounded_work() -> Result<()> {
    let holes = "S[x,y]:0<=x<=9 and 0<=y<=9 and exists(e,f,g:0<=e<=6 and 0<=f<=6 and 0<=g<=6
        and 2-6*e-7*f!=0 and (-8+3*x-2*y-5*g)%4=0 and (-5-2*x-e-9*g)%8!=0)";
    let inside = |[x, y]: [i64; 2]| {
        x <= 9
            && !grid([0..=6, 0..=6, 0..=6], |[e, f, g]| {
                2 - 6 * e - 7 * f != 0
                    && (-8 + 3 * x - 2 * y - 5 * g).rem_euclid(4) == 0
                    && (-5 - 2 * x - e - 9 * g).rem_euclid(8) != 0
            })
            .is_empty()
    };
    let p = Values::new();
    for (text, extra) in [
        (format!("{{{holes}}}"), false),
        (format!("{{{holes}; S[x,y]:5<=x<=14 and 0<=y<=4}}"), true),
    ] {
        let set: Set = text.parse()?;
        let points = grid([0..=14, 0..=9], |[x, y]| inside([x, y]) || (extra && x >= 5 && y <= 4));
        let budget = 1 << 21;
        assert_eq!(with_budget(budget, || set.count(&p))?, Some(points.len().into()));
        assert_eq!(with_budget(budget, || set.sum(0, &p))?, Some(total(&points, &[0])));
        let mixed = with_budget(budget, || set.moment(&[0, 1, 1])?.evaluate(&p))?;
        assert_eq!(mixed, Some(total(&points, &[0, 1, 1])));
    }
    Ok(())
}
