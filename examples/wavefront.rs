//! Count intervals, solve for a wavefront and project the checked map onto time.
use icosa::{Problem, Result, Solver, Values};
use std::collections::BTreeMap;

const INPUT: &str = include_str!("wavefront.poly");
fn show(problem: &Problem, n: u64) -> Result<()> {
    let params = Values::from([("N".into(), n.into())]);
    let schedule = problem.solve(&Solver::default())?;
    let times = schedule.map()?;
    let points = times.domain()?.cardinality()?;
    let mut waves = times.range()?;
    while waves.spaces().any(|s| s.arity() > 1) {
        waves = waves.project(1)?;
    }
    let count = points.evaluate(&params)?;
    let rounds = waves.count(&params)?;
    println!("N = {n}    {count} intervals    {rounds} waves");
    println!("Parallel within each wave: {}", schedule.is_parallel(1)?);
    if n <= 16 {
        let mut rows = BTreeMap::<_, Vec<_>>::new();
        for (instance, stamp) in times.pairs(&params, 136)? {
            rows.entry(stamp.coordinates[0].clone()).or_default().push(instance.to_string());
        }
        for (tick, row) in rows {
            println!("{tick:>2}   {}", row.join(" "));
        }
    }
    Ok(())
}

fn main() -> Result<()> {
    let problem: Problem = INPUT.parse()?;
    let arg = std::env::args().nth(1).unwrap_or_else(|| "8".into());
    if arg == "--rust" {
        print!("{}", problem.solve(&Solver::default())?.rust()?);
        return Ok(());
    }
    let n = arg
        .parse()
        .map_err(|_| icosa::Error::Invalid("expected a nonnegative size or --rust".into()))?;
    show(&problem, n)
}

#[test]
fn interval_wavefront() -> Result<()> {
    let problem: Problem = INPUT.parse()?;
    let schedule = problem.solve(&Solver::default())?;
    assert!(schedule.is_parallel(1)?);
    let params = Values::from([("N".into(), 8.into())]);
    let times = schedule.map()?;
    let pairs = times.pairs(&params, 36)?;
    assert_eq!(pairs.len(), 36);
    for (p, t) in pairs {
        assert_eq!(t.coordinates[0], &p.coordinates[1] - &p.coordinates[0]);
    }
    Ok(())
}
