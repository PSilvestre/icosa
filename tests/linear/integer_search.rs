//! Integer search against enumeration. Thin slabs need a short lattice direction,
//! unbounded sets need their recession cone, and a disequality splits the search
//! only where a point lies on it.
use super::{grid, stops, v};
use icosa::{Error, Int, Request, Result, Set, Values, optimization::Matrix};

/// Large normals that are pairwise coprime.
const NORMAL: [i64; 5] = [1009, -997, 1013, -1019, 1021];

/// Rows (a, b) meaning a·x + b >= 0.
type Rows = Vec<(Vec<i64>, i64)>;

fn affine(a: &[i64], b: i64) -> String {
    let terms = a.iter().enumerate().map(|(i, c)| format!("{c}*x{i} + "));
    terms.chain([b.to_string()]).collect()
}

fn set(n: usize, rows: &Rows, extra: &[String]) -> Result<Set> {
    let axes: Vec<_> = (0..n).map(|i| format!("x{i}")).collect();
    let mut atoms: Vec<_> = rows.iter().map(|(a, b)| format!("{}>=0", affine(a, *b))).collect();
    atoms.extend(extra.iter().cloned());
    format!("{{ [{}] : {} }}", axes.join(", "), atoms.join(" and ")).parse()
}

fn value(a: &[i64], x: &[i64]) -> i64 {
    a.iter().zip(x).map(|(a, x)| a * x).sum()
}

fn holds(rows: &Rows, x: &[i64]) -> bool {
    rows.iter().all(|(a, b)| value(a, x) + b >= 0)
}

/// Emptiness and the witness agree with `occupied` and `inside`.
fn check(set: &Set, occupied: bool, inside: impl Fn(&[i64]) -> bool) -> Result<()> {
    assert_eq!(set.is_empty()?, !occupied, "{set}");
    let point = set.sample()?.map(|(point, _)| point.coordinates);
    assert_eq!(point.is_some(), occupied, "{set}");
    let point: Option<Vec<_>> = point.map(|p| p.iter().map(|x| x.try_into().unwrap()).collect());
    assert!(point.is_none_or(|x| inside(&x)), "{set}");
    Ok(())
}

// lo <= x_i <= hi for each axis.
fn cube(n: usize, lo: i64, hi: i64) -> Rows {
    let unit = |i: usize, s: i64| (0..n).map(|j| if i == j { s } else { 0 }).collect();
    (0..n).flat_map(|i| [(unit(i, 1), -lo), (unit(i, -1), hi)]).collect()
}

struct Random(i64);

impl Random {
    fn below(&mut self, n: i64) -> i64 {
        self.0 = self.0.wrapping_mul(1_664_525).wrapping_add(1_013_904_223) % (1 << 31);
        (self.0 >> 8).rem_euclid(n)
    }
    fn within(&mut self, r: i64) -> i64 {
        self.below(2 * r + 1) - r
    }
}

fn bounds(points: &[Vec<i64>], axis: usize) -> Option<(Option<Int>, Option<Int>)> {
    let values = points.iter().map(|x| x[axis]);
    Some((Some(values.clone().min()?.into()), Some(values.max()?.into())))
}

#[test]
fn random_bounded_conjunctions_match_enumeration() -> Result<()> {
    let mut random = Random(7);
    let mut empty = 0;
    for k in 0..60 {
        let (n, r) = (2 + k % 2, 4);
        let mut rows = cube(n, -r, r);
        for _ in 0..2 + random.below(3) {
            rows.push(((0..n).map(|_| random.within(6)).collect(), random.within(9)));
        }
        let hole: Vec<i64> = (0..n).map(|_| random.within(2)).collect();
        let (modulus, remainder) = (2 + random.below(2), random.below(2));
        let extra = [format!("{}!=0", affine(&hole, -1)), format!("x0%{modulus}={remainder}")];
        let inside = |x: &[i64]| {
            holds(&rows, x) && value(&hole, x) != 1 && x[0].rem_euclid(modulus) == remainder
        };
        let points: Vec<_> = grid(n, -r, r).into_iter().filter(|x| inside(x)).collect();
        let s = set(n, &rows, &extra)?;
        check(&s, !points.is_empty(), inside)?;
        for axis in 0..n {
            assert_eq!(s.axis_range(axis)?, bounds(&points, axis), "{s} on axis {axis}");
        }
        let least = s.lex_min(&Values::new())?.into_iter().next().map(|p| p.coordinates);
        assert_eq!(least, points.first().map(|x| v(x)), "{s}");
        empty += usize::from(points.is_empty());
    }
    assert!((1..60).contains(&empty));
    Ok(())
}

// The points of c <= a·x <= c + w with 0 <= x_i <= side, one for each value of the
// other coordinates. The last coefficient exceeds w, so it leaves at most one choice.
fn slab(a: &[i64], c: i64, w: i64, side: i64) -> Vec<Vec<i64>> {
    let (last, rest) = a.split_last().unwrap();
    let complete = |mut x: Vec<i64>| {
        let sum = value(rest, &x) - c;
        // The least value of sum + last·y that is not negative.
        let y = (sum.rem_euclid(last.abs()) - sum) / last;
        x.push(y);
        (sum + last * y <= w && (0..=side).contains(&y)).then_some(x)
    };
    grid(rest.len(), 0, side).into_iter().filter_map(complete).collect()
}

fn slab_rows(a: &[i64], c: i64, w: i64, side: i64) -> Rows {
    let n = a.len();
    let mut rows = cube(n, 0, side);
    rows.push((a.to_vec(), -c));
    rows.push((a.iter().map(|x| -x).collect(), c + w));
    rows
}

#[test]
fn thin_slabs_with_large_coprime_normals_match_enumeration() -> Result<()> {
    let mut empty = 0;
    for (n, side) in [(2, 3000), (3, 40), (4, 12), (5, 6)] {
        let a = &NORMAL[..n];
        let low: i64 = a.iter().filter(|x| **x < 0).map(|x| x * side).sum();
        let high: i64 = a.iter().filter(|x| **x > 0).map(|x| x * side).sum();
        for k in 1..8 {
            for w in [0, 1] {
                let c = low + (high - low) * k / 8 + k;
                let points = slab(a, c, w, side);
                let rows = slab_rows(a, c, w, side);
                let s = set(n, &rows, &[])?;
                check(&s, !points.is_empty(), |x| holds(&rows, x))?;
                if n <= 3 {
                    assert_eq!(s.axis_range(0)?, bounds(&points, 0), "{s}");
                }
                empty += usize::from(points.is_empty());
            }
        }
    }
    assert!((1..56).contains(&empty));
    Ok(())
}

fn times(row: [i64; 3], m: [[i64; 3]; 3]) -> [i64; 3] {
    std::array::from_fn(|j| (0..3).map(|i| row[i] * m[i][j]).sum())
}

#[test]
fn unbounded_slabs_follow_the_lattice_of_their_normals() -> Result<()> {
    // (1, 2, 3) and (4, 5, 6) map Z³ onto a sublattice of index 3 in Z². A
    // unimodular change of coordinates hides it behind large coefficients.
    let change = [[1, 41, 43], [37, 1518, 1638], [53, 2202, 3643]];
    let (a, b) = (times([1, 2, 3], change), times([4, 5, 6], change));
    let normals = Matrix::from([a, b]);
    let line = [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]];
    let axis = line.iter().position(|x| *x != 0).unwrap();
    let mut empty = 0;
    for (c, w, d, v) in [(1, 1, 9, 0), (1, 1, 5, 1), (0, 0, 1, 0), (2, 0, 8, 0), (10, 3, 41, 2)] {
        let reached = |u: i64, t: i64| normals.solve(&[u.into(), t.into()]).unwrap().is_some();
        let occupied = (c..=c + w).any(|u| (d..=d + v).any(|t| reached(u, t)));
        let neg = |r: [i64; 3]| r.iter().map(|x| -x).collect::<Vec<_>>();
        let rows = vec![(a.to_vec(), -c), (neg(a), c + w), (b.to_vec(), -d), (neg(b), d + v)];
        let s = set(3, &rows, &[])?;
        check(&s, occupied, |x| holds(&rows, x))?;
        let range = s.axis_range(axis)?;
        assert_eq!(range, occupied.then_some((None, None)), "{s}");
        empty += usize::from(!occupied);
    }
    assert_eq!(empty, 2);
    Ok(())
}

#[test]
fn equalities_with_large_coefficients_match_enumeration() -> Result<()> {
    // A sum is a point exactly when the three coins can pay it.
    for total in 1985..=2035 {
        let pays = (0..=total / 997).any(|x| {
            (0..=(total - 997 * x) / 1009).any(|y| (total - 997 * x - 1009 * y) % 1013 == 0)
        });
        let coins = format!("997x + 1009y + 1013z = {total}");
        let s: Set =
            format!("{{ [x, y, z] : x >= 0 and y >= 0 and z >= 0 and {coins} }}").parse()?;
        let exact = |p: &[i64]| value(&[997, 1009, 1013], p) == total;
        check(&s, pays, |p| exact(p) && p.iter().all(|x| *x >= 0))?;
    }
    // An unbounded line meets the lattice only where the content divides the constant.
    for (total, occupied) in [(1, false), (2, true), (7, false), (-12, true)] {
        let s: Set = format!("{{ [x, y, z] : 2018x - 1994y + 4z = {total} }}").parse()?;
        check(&s, occupied, |p| value(&[2018, -1994, 4], p) == total)?;
    }
    Ok(())
}

#[test]
fn many_disequalities_split_only_where_a_point_lies() -> Result<()> {
    // Twenty holes would make 2^20 pieces if every disequality split up front.
    let (c, side) = (1_234_567, 3000);
    for (w, holes) in [(99, 20), (1, 20)] {
        let points = slab(&NORMAL[..2], c, w, side);
        let mut excluded: Vec<i64> = points.iter().map(|x| x[0]).take(holes).collect();
        let odd = (0..).map(|k| 2 * k + 1).filter(|k| !excluded.contains(k));
        let fill: Vec<i64> = odd.take(holes - excluded.len()).collect();
        excluded.extend(fill);
        let extra: Vec<_> = excluded.iter().map(|k| format!("x0!={k}")).collect();
        let rows = slab_rows(&NORMAL[..2], c, w, side);
        let s = set(2, &rows, &extra)?;
        let left: Vec<_> = points.iter().filter(|x| !excluded.contains(&x[0])).cloned().collect();
        check(&s, !left.is_empty(), |x| holds(&rows, x) && !excluded.contains(&x[0]))?;
        assert_eq!(s.axis_range(0)?, bounds(&left, 0), "{s}");
    }
    Ok(())
}

#[test]
fn every_short_request_interrupts_the_search_and_a_rerun_charges_the_same_work() -> Result<()> {
    let side = 6;
    let mut middle = (0..1000).map(|k| 1000 + 37 * k);
    let c = middle.find(|&c| slab(&NORMAL, c, 1, side).is_empty()).unwrap();
    let s = set(5, &slab_rows(&NORMAL, c, 1, side), &[])?;
    let full = Request::default();
    assert!(full.run(|| s.is_empty())?);
    let again = Request::default();
    assert!(again.run(|| s.is_empty())?);
    let total = full.total();
    assert!(total > 1 && again.total() == total);
    for limit in [0, 1, total / 3, total / 2, total - 1] {
        stops(limit, || s.is_empty());
    }
    let stop = Request::default();
    std::thread::scope(|threads| {
        threads.spawn(|| {
            while stop.total() < total {
                std::thread::yield_now();
            }
            stop.cancel();
        });
        let searches = stop.run(|| {
            loop {
                assert!(s.is_empty()?);
            }
        });
        assert_eq!(searches, Err::<(), _>(Error::Cancelled));
    });
    Ok(())
}
