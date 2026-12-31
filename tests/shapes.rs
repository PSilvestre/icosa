//! Loops in the form that a shape requests.
#[path = "support/nodes.rs"]
mod nodes;
use icosa::schedule::{Form, Loops, Need, Shape, Step};
use icosa::{Edit, Error, Problem, Relation, Schedule, Set, Values};
use nodes::Machine;
use std::collections::BTreeSet;

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

fn mapped(problem: &str, map: &str) -> icosa::Result<Schedule> {
    let problem: Problem = problem.parse()?;
    let times = map.parse::<Relation>()?.restrict_domain(problem.domain())?;
    Schedule::from_map(problem, &times)
}

fn tile(sizes: &[u32]) -> Edit {
    Edit::Tile { path: vec![], sizes: sizes.to_vec() }
}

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

    fn within(&mut self, low: i64, high: i64) -> i64 {
        low + self.roll((high - low + 1) as usize) as i64
    }
}

/// Check that the loops run the instances of the schedule in order, and return them as text.
fn check(schedule: &Schedule, shape: &Shape, inputs: impl Iterator<Item = i64>) -> Result<String> {
    let nodes = schedule.lower(&Set::universe(), shape)?;
    let text: String = nodes.iter().map(|node| format!("{node}\n")).collect();
    for n in inputs {
        let params = Values::from([("N".into(), n.into())]);
        let plan = schedule.instantiate(&params, 1 << 14)?;
        let points = plan.plan().0.iter().flat_map(Step::points);
        let expected: Vec<_> = points.map(ToString::to_string).collect();
        let mut machine = Machine::new(&params);
        machine.run(&nodes);
        if machine.calls != expected || machine.broken.is_some() {
            let (map, broken) = (schedule.map()?, machine.broken.unwrap_or_default());
            let found = machine.calls;
            return Err(format!("N = {n}\n{map}\n{text}{broken}\n{found:?}\n{expected:?}").into());
        }
    }
    Ok(text)
}

#[test]
fn whole_tiles_of_a_skewed_cube_have_constant_bounds() -> Result<()> {
    let map = "{S[i,j,k]->[i,i+j,i+k]}";
    let small = mapped("domain=[N]->{S[i,j,k]:0<=i,j,k<N}", map)?.edit(&[tile(&[3, 2, 2])])?;
    let large = mapped("domain=[N]->{S[i,j,k]:0<=i,j,k<N}", map)?.edit(&[tile(&[32, 32, 32])])?;
    let shape = Shape::default().cut(small.whole(3)?);
    check(&small, &shape, -1..10)?;
    let full = large.whole(3)?;
    let mut shape = Shape::default().cut(full.clone());
    for level in 3..6 {
        let inner = Loops::at(level).within(full.clone());
        shape = shape.need(inner.clone(), Need::Fixed).need(inner, Need::Plain);
    }
    large.lower(&Set::universe(), &shape)?;
    Ok(())
}

fn statement(dice: &mut Dice, name: &str) -> (String, String) {
    let flat = dice.roll(3) == 0;
    let (low, high) = (dice.within(-3, 3), dice.within(-2, 4));
    let mut domain = format!("{low}<=i<N+{high}");
    if dice.roll(3) == 0 {
        let step = dice.within(2, 4);
        domain += &format!(" and (i-{})%{step}=0", dice.pick(&["1".to_owned(), "N".to_owned()]));
    }
    if dice.roll(6) == 0 {
        domain += &format!(" and i!={}", dice.within(0, 4));
    }
    let shift = dice.within(-2, 3);
    let (point, inner) = if flat {
        ("[i]", dice.pick(&["0".to_owned(), shift.to_string(), "-i".into()]))
    } else {
        domain += &dice.pick(&[" and 0<=j<5", " and 0<=j<=i", " and -1<=j<N-i", " and i<=j<i+3"]);
        ("[i,j]", dice.pick(&["j".to_owned(), "i+j".into(), "j-i".into(), "-j".into()]))
    };
    let outer = match dice.roll(5) {
        0 => format!("2i+{shift}"),
        1 => format!("floor(i/2)+{shift}"),
        _ => format!("i+{shift}"),
    };
    let last = dice.pick(&["i", "i%3", "0"]);
    let position = dice.roll(3);
    (
        format!("{name}{point}:{domain}"),
        format!("{name}{point}->[{outer},{inner},{last},{position}]"),
    )
}

fn schedule(dice: &mut Dice) -> icosa::Result<Schedule> {
    let names = &["A", "B", "C"][..1 + dice.roll(3)];
    let (domains, maps): (Vec<_>, Vec<_>) = names.iter().map(|name| statement(dice, name)).unzip();
    let plain = mapped(
        &format!("domain=[N]->{{{}}}", domains.join(";")),
        &format!("[N]->{{{}}}", maps.join(";")),
    )?;
    match dice.roll(3) {
        0 => plain.edit(&[tile(&[2 + dice.roll(3) as u32, 2 + dice.roll(3) as u32])]),
        1 => plain.edit(&[tile(&[2 + dice.roll(4) as u32])]),
        _ => Ok(plain),
    }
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
        k => Form::Unroll { by: 2 + dice.roll(3) as u32, aligned: k == 5 },
    }
}

type Ask = Box<dyn Fn(Shape) -> Shape>;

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

/// Whether `asks` keep the calls and their order. `None` if the shape is refused.
fn keeps(schedule: &Schedule, asks: &[(String, Ask)]) -> Option<Result<()>> {
    let shape = asks.iter().fold(Shape::default(), |shape, (_, ask)| ask(shape));
    match check(schedule, &shape, -2..9) {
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
        let (a, b) = (dice.within(2, 4), dice.within(2, 4));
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
        let schedule = schedule.edit(&[tile(&[a as u32, b as u32])])?;
        let whole = schedule.whole(2)?;
        for n in 0..12 {
            let params = Values::from([("N".into(), n.into())]);
            let whole: Vec<_> = whole.points(&params, 1 << 10)?;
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

#[test]
fn random_shapes_keep_the_calls_and_their_order() -> Result<()> {
    let mut dice = Dice(11);
    let (mut passed, mut refused) = (0, 0);
    for _ in 0..80 {
        let Ok(schedule) = schedule(&mut dice) else { continue };
        let mut asks = requests(&mut dice, &schedule)?;
        let Some(result) = keeps(&schedule, &asks) else {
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
            match keeps(&schedule, &asks) {
                Some(Err(smaller)) => error = smaller,
                _ => asks.insert(k, ask),
            }
        }
        let asks: Vec<_> = asks.iter().map(|(text, _)| text.as_str()).collect();
        panic!("{}\n{error}", asks.join("\n"));
    }
    assert!(passed > refused, "{passed} passed, {refused} refused");
    Ok(())
}
