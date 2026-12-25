#[path = "../../../examples/decode/lane.rs"]
mod lane;
use crate::shared;
use icosa::schedule::{Plan, Step};
use icosa::{Point, Problem, Result, Values, schedule::SharedOptions};

const DECODE: &str = "
domain = [T,b] -> { Token[t,b] : 0<=t<T; Done[T,b] : T>=1 }
next = [b] -> { Token[t,b] -> Token[t+1,b] }
finalize = [T,b] -> { Token[T-1,b] -> Done[T,b] }
";

#[test]
fn lanes_stop_independently_and_keep_the_stopping_token() -> Result<()> {
    let problem: Problem = DECODE.parse()?;
    let schedule = shared(&problem, &SharedOptions::default())?;
    for (lane, stop) in [1, 2, 5, 16, 128].into_iter().enumerate() {
        let mut params = Values::from([("b".into(), lane.into())]);
        let mut stream = lane::Lane::new(&schedule, params.clone(), 1)?;
        let mut steps = Vec::new();
        for tick in 0..stop {
            let events = stream.advance()?;
            assert_eq!(events, [Point::new("Token", [tick, lane])]);
            steps.push(Step::Sequence(events));
        }
        let (length, tail) = stream.finish()?;
        assert_eq!(length, stop.into());
        assert_eq!(tail.0, [Step::Sequence(vec![Point::new("Done", [stop, lane])])]);
        steps.extend(tail.0);
        params.insert("T".into(), length);
        assert_eq!(schedule.instantiate(&params, 1024)?.plan(), &Plan(steps));
    }
    Ok(())
}

#[test]
fn reject_lookahead_or_retroactive_changes() -> Result<()> {
    for guard in ["t<T-1", "t=T-1", "t<0 and t>=-T"] {
        let problem: Problem = format!("domain=[T] -> {{ X[t] : {guard} }}").parse()?;
        let schedule = shared(&problem, &SharedOptions::default())?;
        assert!(lane::Lane::new(&schedule, Values::new(), 32).is_err());
    }
    Ok(())
}
