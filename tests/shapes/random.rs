//! Random shapes and random tiles against direct enumeration.
use super::{Result, checked, mapped, params, tile};
use crate::nodes::Machine;
use icosa::schedule::{Form, LoopNode, Loops, Need, Shape};
use icosa::{Edit, Error, Point, Relation, Schedule, Set};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

/// Numbers from zero up to a bound.
struct Dice(u64);

impl Dice {
    fn roll(&mut self, n: usize) -> usize {
        let next = self.0.wrapping_mul(6_364_136_223_846_793_005);
        self.0 = next.wrapping_add(1_442_695_040_888_963_407);
        (self.0 >> 33) as usize % n
    }

    fn pick<T: Clone>(&mut self, from: &[T]) -> T {
        from[self.roll(from.len())].clone()
    }

    fn within<T: TryFrom<i64> + Into<i64>>(&mut self, low: T, high: T) -> T
    where
        T::Error: std::fmt::Debug,
    {
        let (low, high) = (low.into(), high.into());
        let past = self.roll(usize::try_from(high - low + 1).unwrap());
        T::try_from(low + i64::try_from(past).unwrap()).unwrap()
    }
}

fn statement(dice: &mut Dice, name: &str) -> (String, String) {
    let flat = dice.roll(3) == 0;
    let (low, high) = (dice.within(-3, 3), dice.within(-2, 4));
    let mut domain = format!("{low}<=i<N+{high}");
    if dice.roll(3) == 0 {
        let step = dice.within(2, 4);
        write!(domain, " and (i-{})%{step}=0", dice.pick(&["1", "N"])).unwrap();
    }
    if dice.roll(6) == 0 {
        write!(domain, " and i!={}", dice.within(0, 4)).unwrap();
    }
    let shift = dice.within(-2, 3);
    let (point, inner) = if flat {
        ("[i]", dice.pick(&["0".to_owned(), shift.to_string(), "-i".into()]))
    } else {
        domain += dice.pick(&[" and 0<=j<5", " and 0<=j<=i", " and -1<=j<N-i", " and i<=j<i+3"]);
        ("[i,j]", dice.pick(&["j".to_owned(), "i+j".into(), "j-i".into(), "-j".into()]))
    };
    let outer = match dice.roll(5) {
        0 => format!("2i+{shift}"),
        1 => format!("floor(i/2)+{shift}"),
        _ => format!("i+{shift}"),
    };
    let last = dice.pick(&["i", "i%3", "0"]);
    let position = dice.roll(3);
    let map = format!("{name}{point}->[{outer},{inner},{last},{position}]");
    let map = if dice.roll(4) == 0 {
        // Another order for the first instances, which can have a quotient that `outer` lacks.
        let cut = dice.within(0, 3);
        let first = dice.pick(&["floor(i/3)+floor(i/2)", "floor((i+1)/2)", "i"]);
        let tail = format!("[{first},{inner},{last},{position}]");
        format!("{map}:i<{cut};{name}{point}->{tail}:i>={cut}")
    } else {
        map
    };
    (format!("{name}{point}:{domain}"), map)
}

fn schedule(dice: &mut Dice) -> icosa::Result<Schedule> {
    let names = &["A", "B", "C"][..=dice.roll(3)];
    let (domains, maps): (Vec<_>, Vec<_>) = names.iter().map(|name| statement(dice, name)).unzip();
    let plain = mapped(
        &format!("domain=[N]->{{{}}}", domains.join(";")),
        &format!("[N]->{{{}}}", maps.join(";")),
    )?;
    let mut edits = Vec::new();
    if dice.roll(4) == 0 {
        let level = [None, Some(0), Some(1), Some(2)][dice.roll(4)];
        edits.push(Edit::Mark { path: vec![], level, name: "mark".into() });
    }
    match dice.roll(3) {
        0 => edits.push(tile(&[dice.within(2, 4), dice.within(2, 4)])),
        1 => edits.push(tile(&[dice.within(2, 5)])),
        _ => {}
    }
    plain.edit(&edits)
}

fn region(dice: &mut Dice, schedule: &Schedule) -> icosa::Result<Set> {
    let (low, high) = (dice.within(-3, 3), dice.within(0, 6));
    let set = match dice.roll(8) {
        0 | 1 => return schedule.whole(1),
        2 => return schedule.whole(2),
        3 => format!("[N]->{{[a]:{low}<=a<={high}}}"),
        4 => format!("[N]->{{[a]:{low}<=a<=N-{high};[a]:a={}}}", high + 3),
        5 => format!("[N]->{{[a,b]:{low}<=b<=a+{high}}}"),
        6 => format!("[N]->{{[a,b]:a>={low} and 2b<=N+a}}"),
        _ => format!("[N]->{{[a,b]:a%2=0 and b>={low}}}"),
    };
    set.parse()
}

fn form(dice: &mut Dice) -> Form {
    match dice.roll(7) {
        0 => Form::Whole,
        1 | 2 => Form::Separate,
        3 => Form::Flat,
        4 => Form::Mark("mark".into()),
        k => Form::Unroll { by: dice.within(2, 4), aligned: k == 5 },
    }
}

type Ask = Box<dyn Fn(Shape) -> Shape>;

/// Two values of each call, as a relation and as the text of a call.
const SLOT: &str =
    "[N]->{A[i,j,k]->[i%3,floor((j+N)/2)];A[i]->[i%3,N];A[i,j]->[i%3,floor((j+N)/2)];B[i]->[i%3,N];
    B[i,j]->[i%3,floor((j+N)/2)];C[i]->[i%3,N];C[i,j]->[i%3,floor((j+N)/2)]}";

fn slot(point: &Point, n: i64) -> String {
    let x: Vec<i64> = point.coordinates.iter().map(|x| x.try_into().unwrap()).collect();
    let second = x.get(1).map_or(n, |j| (j + n).div_euclid(2));
    format!("{point} {},{second}", x[0].rem_euclid(3))
}

/// Random requests, each with a text.
fn requests(dice: &mut Dice, schedule: &Schedule) -> icosa::Result<Vec<(String, Ask)>> {
    let mut asks: Vec<(String, Ask)> = Vec::new();
    let mut regions = Vec::new();
    for _ in 0..dice.roll(3) {
        let region = region(dice, schedule)?;
        regions.push(region.clone());
        asks.push((format!("cut {region}"), Box::new(move |shape| shape.cut(region.clone()))));
    }
    for _ in 0..dice.roll(4) {
        let level = dice.roll(4);
        let mut loops = if dice.roll(8) == 0 { Loops::all() } else { Loops::at(level) };
        if !regions.is_empty() && dice.roll(2) == 0 {
            loops = loops.within(dice.pick(&regions));
        }
        asks.push(if dice.roll(6) == 0 {
            let need = dice.pick(&[Need::Fixed, Need::Plain]);
            (format!("{need:?} {loops}"), Box::new(move |shape| shape.need(loops.clone(), need)))
        } else {
            let form = form(dice);
            (format!("{form:?} {loops}"), Box::new(move |shape| shape.form(loops.clone(), form)))
        });
    }
    Ok(asks)
}

/// Facts about N, and its values between -2 and 8.
type Facts = (&'static str, &'static [i64]);

const FACTS: [Facts; 4] = [
    ("{:}", &[-2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8]),
    ("[N]->{:N>=2}", &[2, 3, 4, 5, 6, 7, 8]),
    ("[N]->{:N=5 or N=8}", &[5, 8]),
    ("[N]->{:N<=1 or 6<=N}", &[-2, -1, 0, 1, 6, 7, 8]),
];

/// Whether `asks` keep the calls and their order. `None` if the shape is refused.
fn keeps(schedule: &Schedule, facts: Facts, asks: &[(String, Ask)]) -> Option<Result<()>> {
    let names = schedule.problem().domain();
    let slots = SLOT.parse::<Relation>().and_then(|slots| slots.restrict_domain(names)).unwrap();
    let shape = Shape::default().index("slot", slots);
    let shape = asks.iter().fold(shape, |shape, (_, ask)| ask(shape));
    let context = facts.0.parse().unwrap();
    match checked(schedule, &context, &shape, facts.1.iter().copied(), slot) {
        Ok(_) => Some(Ok(())),
        Err(error) => match error.downcast_ref::<Error>() {
            Some(Error::Invalid(_) | Error::Limit(_)) => None,
            _ => Some(Err(error)),
        },
    }
}

/// The whole tiles for N = `n` must be the tiles with every point that `lattice` allows.
#[test]
fn whole_tiles_lose_no_point() -> Result<()> {
    let mut dice = Dice(5);
    for _ in 0..60 {
        let sizes: [u32; 2] = [dice.within(2, 4), dice.within(2, 4)];
        let [a, b] = sizes.map(i64::from);
        let (skew, step) = (dice.within(-1, 2), dice.within(1, 2));
        // No equality holds in these domains, so only the step limits the points of a tile.
        let (low, slope) = (dice.within(-3, 0), dice.within(-1, 1));
        let high = dice.within(4, 8);
        let inside = |n: i64, i: i64, j: i64| {
            low <= i && i < n && 0 <= j && j <= slope * i + high && (i + j) % step == 0
        };
        let domain = format!("{low}<=i<N and 0<=j<={slope}i+{high} and (i+j)%{step}=0");
        let schedule = mapped(
            &format!("domain=[N]->{{S[i,j]:{domain}}}"),
            &format!("{{S[i,j]->[i,{skew}i+j]}}"),
        )?;
        let schedule = schedule.edit(&[tile(&sizes)])?;
        let whole = schedule.whole(2)?;
        for n in 0..12 {
            let whole: Vec<_> = whole.points(&params(n), 1 << 10)?;
            let whole: BTreeSet<_> = whole.into_iter().map(|p| p.coordinates).collect();
            for (u, v) in (-3..6).flat_map(|u| (-8..14).map(move |v| (u, v))) {
                let rows = u * a..(u + 1) * a;
                let points =
                    rows.flat_map(|i| (v * b..(v + 1) * b).map(move |x| (i, x - skew * i)));
                let mut lattice = points.filter(|(i, j)| (i + j) % step == 0);
                let expected = lattice.all(|(i, j)| inside(n, i, j));
                let found = whole.contains(&vec![u.into(), v.into()]);
                assert_eq!(found, expected, "[{u},{v}] of {a}x{b}, skew {skew}, N={n}, {domain}");
            }
        }
    }
    Ok(())
}

/// Tiles whose indices are sums or remainders of floors, and strides that no clause states alone.
#[test]
fn whole_tiles_have_every_point_of_any_map() -> Result<()> {
    type Tile = fn(i64, i64) -> (i64, i64);
    type Lattice = (&'static [&'static str], fn(i64, i64) -> bool);
    let maps: [(&str, Tile); 7] = [
        ("[floor(i/2)+floor((i+j)/3),floor(i/2),i,j]", |i, j| {
            (i.div_euclid(2) + (i + j).div_euclid(3), i.div_euclid(2))
        }),
        ("[floor(i/4),floor(j/4),i,j]", |i, j| (i.div_euclid(4), j.div_euclid(4))),
        ("[floor(i/4)+floor(j/4),floor(i/4),i,j]", |i, j| {
            (i.div_euclid(4) + j.div_euclid(4), i.div_euclid(4))
        }),
        ("[floor(i/4)+floor((i+j)/4),floor(i/4),i,j]", |i, j| {
            (i.div_euclid(4) + (i + j).div_euclid(4), i.div_euclid(4))
        }),
        ("[floor(i/4),floor(j/8),i%4,j]", |i, j| (i.div_euclid(4), j.div_euclid(8))),
        ("[floor(i/8),floor(i/2)%4,i,j]", |i, _| (i.div_euclid(8), i.div_euclid(2) % 4)),
        ("[floor(i/4),0,i%4,j]", |i, _| (i.div_euclid(4), 0)),
    ];
    let strides: [Lattice; 4] = [
        (&["i=i"], |_, _| true),
        (&["(i+j)%2=0"], |i, j| (i + j) % 2 == 0),
        (&["i%2=0 and j%2=0", "i%2=1 and j%2=1"], |i, j| (i + j) % 2 == 0),
        (&["i%4=0", "i%4=2"], |i, _| i % 2 == 0),
    ];
    for (map, tile) in maps {
        for (clauses, lattice) in strides {
            let pieces: Vec<_> =
                clauses.iter().map(|c| format!("S[i,j]:0<=i<N and 0<=j<11 and {c}")).collect();
            let domain = format!("domain=[N]->{{{}}}", pieces.join(";"));
            let whole = mapped(&domain, &format!("{{S[i,j]->{map}}}"))?.whole(2)?;
            // Without a bound on j, a tile of the last two maps has every j of the domain.
            let rows = if map.contains("floor(j") || map.contains("+j") { -24..36 } else { 0..11 };
            for n in [0, 3, 8, 13, 24] {
                let mut expected = BTreeMap::new();
                for (i, j) in (-32..64).flat_map(|i| rows.clone().map(move |j| (i, j))) {
                    if lattice(i, j) {
                        let inside = (0..n).contains(&i) && (0..11).contains(&j);
                        *expected.entry(tile(i, j)).or_insert(true) &= inside;
                    }
                }
                let expected: BTreeSet<_> = expected
                    .into_iter()
                    .filter(|&(_, whole)| whole)
                    .map(|(tile, _)| tile)
                    .collect();
                let found: BTreeSet<(i64, i64)> = whole
                    .points(&params(n), 1 << 10)?
                    .iter()
                    .map(|p| {
                        let x = |k: usize| (&p.coordinates[k]).try_into().unwrap();
                        (x(0), x(1))
                    })
                    .collect();
                assert_eq!(found, expected, "{map} of {domain}, N={n}: {whole}");
            }
        }
    }
    Ok(())
}

#[test]
fn random_shapes_keep_the_calls_and_their_order() -> Result<()> {
    let mut dice = Dice(11);
    let (mut passed, mut refused) = (0, 0);
    for _ in 0..50 {
        let Ok(schedule) = schedule(&mut dice) else { continue };
        let mut asks = match requests(&mut dice, &schedule) {
            Err(Error::Limit(_)) => continue,
            asks => asks?,
        };
        let facts = dice.pick(&FACTS);
        let Some(result) = keeps(&schedule, facts, &asks) else {
            refused += 1;
            continue;
        };
        let Err(mut error) = result else {
            passed += 1;
            continue;
        };
        // Leave out each request that the failure does not need.
        for k in (0..asks.len()).rev() {
            let ask = asks.remove(k);
            match keeps(&schedule, facts, &asks) {
                Some(Err(smaller)) => error = smaller,
                _ => asks.insert(k, ask),
            }
        }
        let asks: Vec<_> = asks.iter().map(|(text, _)| text.as_str()).collect();
        panic!("{}\n{}\n{error}", facts.0, asks.join("\n"));
    }
    assert!(passed > refused, "{passed} passed, {refused} refused");
    Ok(())
}

/// Whether each loop at `level` has the count that it states, or no test fails inside it.
fn holds(nodes: &[LoopNode], level: usize, need: Need) -> bool {
    let stated = |node: &LoopNode| !matches!(node, LoopNode::Scan { level: at, count: None, .. } if *at == level);
    let kept = (-2..9).all(|n| {
        let params = params(n);
        let mut machine = Machine::new(&params, &[]);
        machine.plain = (need == Need::Plain).then_some(level);
        machine.run(nodes);
        machine.broken.is_none()
    });
    kept && (need == Need::Plain || LoopNode::walk(nodes).all(stated))
}

#[test]
fn accepted_needs_hold() -> Result<()> {
    let mut dice = Dice(23);
    let mut accepted = 0;
    for _ in 0..120 {
        let (domain, map) = statement(&mut dice, "A");
        let schedule = mapped(&format!("domain=[N]->{{{domain}}}"), &format!("[N]->{{{map}}}"));
        let Ok(schedule) = schedule else { continue };
        let schedule = if dice.roll(2) == 0 { schedule.edit(&[tile(&[3])])? } else { schedule };
        let level = dice.roll(4);
        let need = dice.pick(&[Need::Fixed, Need::Plain]);
        let shape = Shape::default().form(Loops::all(), Form::Whole);
        let shape = shape.need(Loops::at(level), need);
        let Ok(nodes) = schedule.lower(&Set::universe(), &shape) else { continue };
        accepted += 1;
        let text = super::text(&nodes);
        assert!(holds(&nodes, level, need), "{need:?} at {level}\n{map}\n{text}");
    }
    assert!(accepted > 20, "{accepted}");
    Ok(())
}
