mod execution;
mod lifetimes;
mod memory;
mod replay;

use icosa::{
    Error, LimitReason, Name, Problem, Relation, Request, Result, Schedule, SharedOptions, Solver,
};

fn nm(name: &str) -> Name {
    Name::from(name)
}

fn shared(problem: &Problem, options: &SharedOptions) -> Result<Schedule> {
    problem.solve(&Solver::Shared(options.clone()))
}

/// Parse a relation. A dash is the empty relation.
fn rel(text: &str) -> Result<Relation> {
    if text == "-" { Ok(Relation::default()) } else { text.parse() }
}

/// Return the answer and the request that produced it. Every smaller work limit
/// and a cancelled request must fail.
fn controlled<T: std::fmt::Debug>(operation: impl Fn() -> Result<T>) -> Result<(T, Request)> {
    let full = Request::default();
    let answer = full.run(&operation)?;
    for limit in (0..full.total()).rev().step_by(full.total().div_ceil(8).max(1)) {
        let short = Request::new(Some(limit), None).run(&operation);
        assert!(matches!(short, Err(Error::Limit(LimitReason::RequestWork))), "{limit} {short:?}");
    }
    let stopped = Request::default();
    stopped.cancel();
    assert!(matches!(stopped.run(&operation), Err(Error::Cancelled)));
    Ok((answer, full))
}
