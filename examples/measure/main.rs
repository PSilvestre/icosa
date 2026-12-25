//! Time one operation. Check its result after the timed samples.
mod allocations;
mod ilp;
mod relations;
use icosa::{Int, Pluto, Polyhedron, Problem, Set, SharedOptions, Solver, Split, Values};
use std::collections::BTreeSet;
use std::hint::black_box;
use std::io::{self, Read};
use std::time::Instant;

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

fn measure<T>(timing: (usize, usize), op: impl Fn() -> icosa::Result<T>) -> Result<T> {
    let (runs, batch) = timing;
    let result = allocations::record(&op)?;
    for _ in 0..runs {
        let start = Instant::now();
        for _ in 0..batch {
            black_box(op()?);
        }
        let ns = start.elapsed().as_nanos();
        println!("{ns}");
    }
    allocations::peak();
    Ok(result)
}

fn main() -> Result<()> {
    let mut args = std::env::args().skip(1);
    let op = args.next().ok_or("operation")?;
    let timing = (args.next().ok_or("repetitions")?.parse()?, args.next().ok_or("batch")?.parse()?);
    let mut input = String::new();
    io::stdin().read_to_string(&mut input)?;
    let mut lines = input.lines();
    let mut line = || lines.next().ok_or("missing input");
    match op.as_str() {
        "relations" => relations::run(&input, timing),
        "execute" => execute(input.trim().parse()?, timing),
        "prepare" => prepare(input.trim().parse()?, timing),
        "affine" | "row" => affine(input.trim().parse()?, timing, op == "row"),
        "knapsack" | "dense" | "farkas" => optimize(&op, line()?.parse()?, line().ok(), timing),
        "schedule" | "pluto" | "feautrier" | "construct" | "verify" | "lower" => {
            scheduling(&op, [line()?, line()?, line()?], timing)
        }
        _ => sets(&op, [line()?, line()?, line()?], timing),
    }
}

fn sets(op: &str, [a, b, expected]: [&str; 3], timing: (usize, usize)) -> Result<()> {
    let a: Set = a.parse()?;
    let b: Set = b.parse()?;
    let answer = match op {
        "lexmin" if expected == "empty" => {
            measure(timing, || a.lex_min(&Values::new()))?.is_empty()
        }
        "lexmin" => {
            let expected = expected
                .split_whitespace()
                .map(str::parse::<icosa::Int>)
                .collect::<std::result::Result<Vec<_>, _>>()?;
            let points = measure(timing, || a.lex_min(&Values::new()))?;
            points.len() == 1 && points[0].coordinates == expected
        }
        "empty" | "infeasible" => measure(timing, || a.is_empty())? == expected.parse::<bool>()?,
        "equal" => measure(timing, || a.is_equal(&b))? == expected.parse::<bool>()?,
        "sample" | "offsets" => {
            measure(timing, || a.sample())?.is_some() == expected.parse::<bool>()?
        }
        _ => {
            let set = measure(timing, || match op {
                "intersection" => a.intersection(&b),
                "union" => Ok(a.union(&b)),
                "difference" => a.difference(&b),
                "project" => a.project(0),
                _ => panic!("unknown operation"),
            })?;
            set.is_equal(&expected.parse()?)?
        }
    };
    if !answer {
        return Err("incorrect benchmark result".into());
    }
    Ok(())
}

fn scheduling(op: &str, input: [&str; 3], timing: (usize, usize)) -> Result<()> {
    let construct = || {
        Problem::new(
            input[0].parse()?,
            [
                icosa::Rule::before("chain", input[1].parse()?),
                icosa::Rule::near("locality", input[2].parse()?),
            ],
        )
    };
    if op == "construct" {
        let problem = measure(timing, construct)?;
        assert_eq!(problem.rules().len(), 2);
        return Ok(());
    }
    let problem = construct()?;
    let required = problem.channel(icosa::Kind::Before);
    let solver = match op {
        "pluto" => Solver::default(),
        "feautrier" => Solver::Feautrier(Pluto::default()),
        _ => Solver::Shared(SharedOptions::default()),
    };
    let solve = || problem.solve(&solver);
    let schedule = match op {
        "lower" => {
            let schedule = solve()?;
            let nodes = measure(timing, || schedule.lower(&Values::new(), Split::Ordered))?;
            assert_ne!(nodes, []);
            return Ok(());
        }
        "verify" => {
            let clock = solve()?.clock().ok_or("expected a shared clock")?;
            measure(timing, || problem.check_clock(clock.clone()))?
        }
        _ => measure(timing, solve)?,
    };
    assert!(schedule.guarantees(&required)?);
    Ok(())
}

fn execute(n: usize, timing: (usize, usize)) -> Result<()> {
    use icosa::schedule::objectives::{Layout, Machine, Objectives};
    let p: Problem = "domain=[N]->{Send[0]; Token[0,i]:0<=i<N; Wait[1]}
        chain={Token[0,i]->Token[0,i+1]}
        start={Send[0]->Token[0,0]}
        order={Send[0]->Wait[1]}
        near={Send[0]~Wait[1]}"
        .parse()?;
    let context = format!("[N]->{{[]:N={n}}}").parse()?;
    let strategy =
        SharedOptions { coefficients: vec![vec![1, 0]], max_offset: 0, ..Default::default() };
    let model = Objectives {
        machine: Machine::Serial,
        layout: Layout::None,
        context,
        limit: n + 2,
        costs: [("Token".into(), 3)].into(),
        tiers: vec![],
    };
    let result = measure(timing, || model.best(&p, &strategy, None))?;
    assert_eq!(result.summary.gaps[&icosa::Name::from("near")].cost, 3 * n as u128);
    Ok(())
}

fn prepare(n: usize, timing: (usize, usize)) -> Result<()> {
    use icosa::{Fork, Name, OrderFailure, Relation, Times};
    let names: Vec<_> = (0..n).map(|i| Name::text(&format!("S{i}"))).collect();
    let entries: Vec<_> =
        names.iter().enumerate().map(|(i, s)| format!("{s}[t]->[t,{i}]")).collect();
    let clock: Relation = format!("{{ {} }}", entries.join("; ")).parse()?;
    let (first, second) = names.split_at(n / 2);
    let fork = Fork { depth: 1, unordered: true, children: vec![first.to_vec(), second.to_vec()] };
    let forks = std::slice::from_ref(&fork);
    let times = measure(timing, || Times::from_maps([&clock])?.forked(forks))?;
    let cross = format!("{{ S0[t]->S{}[t] }}", n - 1).parse()?;
    assert_eq!(times.counterexample(&cross)?.unwrap().reason, OrderFailure::Unordered);
    Ok(())
}

fn affine(width: usize, timing: (usize, usize), construct: bool) -> Result<()> {
    use icosa::{Affine, Name};
    let width32 = u32::try_from(width).map_err(|_| "row too wide")?;
    let build = || {
        Ok((0..width32).fold(Affine::default(), |sum, i| sum + Affine::parameter(Name::number(i))))
    };
    if construct {
        let row = measure(timing, build)?;
        assert_eq!(row.parameters().count(), width);
        return Ok(());
    }
    let row = build()?;
    let first = Affine::parameter(Name::number(0));
    let result = measure(timing, || Ok(row.clone() + first.clone()))?;
    assert_eq!(result.parameters().count(), width);
    assert_eq!(result.parameters().next(), Some((Name::number(0), &Int::from(2))));
    Ok(())
}

fn farkas(n: usize, k: &Int, timing: (usize, usize)) -> Result<()> {
    // Translate an ordered simplex by [0, k, 2k, ...]. Every vertex
    // has a single split between a prefix at zero and a suffix at 8k.
    let mut rows = Vec::new();
    let mut expected = BTreeSet::new();
    for split in 0..=n {
        let mut row = vec![Int::default(); n + 1];
        if split < n {
            row[split] = 1.into();
        } else {
            row[n] = k * (n + 8);
        }
        if split > 0 {
            row[split - 1] = (-1).into();
            row[n] -= k;
        }
        rows.push(row);
        let mut vertex: Vec<_> = (0..n).map(|i| k * (i + 8 * usize::from(i >= split))).collect();
        vertex.extend([Int::from(1), Int::from(0)]);
        expected.insert(vertex);
    }
    let poly = Polyhedron::new(n, rows)?;
    let cone = measure(timing, || poly.farkas())?;
    assert_eq!(cone.rows().iter().cloned().collect::<BTreeSet<_>>(), expected);
    Ok(())
}

fn optimize(op: &str, n: usize, input: Option<&str>, timing: (usize, usize)) -> Result<()> {
    let value = || -> Result<Int> { Ok(input.ok_or("missing coefficient or optimum")?.parse()?) };
    let ((lp, objective), expected) = match op {
        "knapsack" => (ilp::knapsack(n)?, value()?),
        "dense" => (ilp::dense(n)?, Int::from(n)),
        _ => return farkas(n, &value()?, timing),
    };
    let result = measure(timing, || lp.clone().maximize_integer(&objective))?;
    let icosa::Optimum::Finite { value, point } = result else {
        return Err("expected a finite optimum".into());
    };
    assert_eq!(value, expected);
    assert_eq!(point.len(), n);
    if op == "knapsack" {
        ilp::check_knapsack(&point, &expected);
    } else {
        assert_eq!(point, objective);
    }
    Ok(())
}
