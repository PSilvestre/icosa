//! Counterpart of tools/compare.py. Import the full problem before restricting
//! both endpoints to the small spaces selected by the reference implementation.
#[path = "measure/allocations.rs"]
mod allocations;
use icosa::{Goals, Kind, Pluto, Problem, Request, Rule, Set, SharedOptions, Solver, Work};
use std::io::{self, Read};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut input = String::new();
    io::stdin().read_to_string(&mut input)?;
    let mut lines = input.lines();
    let mut next = || lines.next().ok_or("missing ISL input");
    let context: Set = next()?.parse()?;
    let domain: Set = next()?.parse()?;
    let rules = [
        Rule::before("validity", next()?.parse()?),
        Rule::near("proximity", next()?.parse()?),
        Rule::align("coincidence", next()?.parse()?),
    ];
    let problem = Problem::new(domain.assuming(&context)?, rules)?;
    if let Some(engine) = std::env::args().nth(1) {
        let mut options = Pluto::default();
        if engine.starts_with("weighted-") {
            options.goals = Goals::new().tier([("coincidence", 1)]).tier([("proximity", 1)]);
        }
        let solver = match engine.trim_start_matches("weighted-") {
            "graph" => Solver::Shared(SharedOptions { max_offset: 4096, ..Default::default() }),
            "pluto" => Solver::Pluto(options),
            "feautrier" => Solver::Feautrier(options),
            _ => return Err("unknown engine".into()),
        };
        let solve = || problem.solve(&solver);
        let schedule = if std::env::var_os("POLY_CHECK_ONLY").is_some() {
            let request = Request::default();
            let schedule = allocations::record(|| request.run(solve))?;
            println!(
                r#"{{"work":{},"directions":{},"feasibility":{},"distances":{},"pivots":{}}}"#,
                request.total(),
                request.count(Work::Direction),
                request.count(Work::Feasibility),
                request.count(Work::Distance),
                request.count(Work::Pivot)
            );
            schedule
        } else {
            let start = std::time::Instant::now();
            let schedule = solve()?;
            println!("{}", start.elapsed().as_nanos());
            schedule
        };
        println!("{}", schedule.map()?);
        allocations::peak();
        return Ok(());
    }
    let small = next()?.parse()?;
    let (_, params) = context.sample()?.ok_or("empty parameter context")?;
    for (name, kind) in
        [("validity", Kind::Before), ("proximity", Kind::Near), ("coincidence", Kind::Align)]
    {
        let pairs = problem.channel(kind).restrict(&small, &small)?;
        for (a, b) in pairs.pairs(&params, 500_000)? {
            println!("{name} {a} {b}");
        }
    }
    Ok(())
}
