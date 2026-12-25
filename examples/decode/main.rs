//! Each independent lane stops on its own first end token.
mod lane;
use icosa::{Problem, Result, Solver, Values, schedule::SharedOptions};

fn main() -> Result<()> {
    let problem: Problem = "
        domain = [T,b] -> { Decode[t,b] : 0<=t<T; Release[T,b] : T>=1 }
        state = [b] -> { Decode[t,b] -> Decode[t+1,b] }
        lifetime = [T,b] -> { Decode[T-1,b] -> Release[T,b] }
    "
    .parse()?;
    let schedule = problem.solve(&Solver::Shared(SharedOptions::default()))?;
    for (lane, tokens) in ["hi!", "longer!"].iter().enumerate() {
        let mut stream = lane::Lane::new(&schedule, Values::from([("b".into(), lane.into())]), 1)?;
        for token in tokens.chars() {
            for event in stream.advance()? {
                println!("{event} {token}");
            }
            if token == '!' {
                let (length, tail) = stream.finish()?;
                for step in tail.0 {
                    for point in step.points() {
                        println!("{point} after {length} tokens");
                    }
                }
                break;
            }
        }
    }
    Ok(())
}
