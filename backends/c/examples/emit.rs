use icosa::{
    Problem, Solver, Values,
    schedule::{SharedOptions, Split},
};
use icosa_c::Options;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let problem: Problem = "domain=[N]->{S[i]:-5<=i<N and i%3=1}".parse()?;
    let schedule = problem.solve(&Solver::Shared(SharedOptions::default()))?;
    let nodes = schedule.lower(&Values::new(), Split::Ordered)?;
    print!("{}", icosa_c::emit(&nodes, &Options::default())?);
    Ok(())
}
