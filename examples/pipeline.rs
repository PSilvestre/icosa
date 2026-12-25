use icosa::{Problem, SharedOptions, Solver, Values};
use std::env;

fn main() -> icosa::Result<()> {
    let problem: Problem = include_str!("pipeline.poly").parse()?;
    let schedule = problem.solve(&Solver::Shared(SharedOptions::default()))?;
    let checked = schedule.instantiate(&Values::new(), 100)?;
    if env::args().nth(1).as_deref() == Some("--rust") {
        print!("{}", checked.rust());
    } else {
        for (i, step) in checked.plan().0.iter().enumerate() {
            let events: Vec<_> = step.points().iter().map(ToString::to_string).collect();
            println!("{i}  {}", events.join(" "));
        }
        for (name, observation) in checked.observations() {
            let (a, b) = &observation.pair;
            println!("{name}  gap {} between {a} and {b}", observation.gap);
        }
    }
    Ok(())
}
