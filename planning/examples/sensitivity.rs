//! Run with `cargo run --locked -p icosa-planning --example sensitivity`.
//! Each edit starts from Base.
use icosa::schedule::{CheckedPlan, Clock, Observation, SharedCache, Step};
use icosa::{
    Error, Goals, Name, Problem, Request, Result, Solver, Values, runtime::Work,
    schedule::SharedOptions,
};
use icosa_planning::memory::{self, Memory, MemoryPlan};

const BASE: &str = "domain={P[i]:0<=i<5; R[i]:0<=i<5}
read={P[i]->R[i]}
place={P[1]->R[0]}
early={P[2]~R[0]}
late={P[4]~R[0]}";
const LIMIT: usize = 32;

#[derive(Clone, Copy, Debug)]
enum Edit {
    Base,
    Mirror,
    Reorder,
    Weight,
    Align,
    Place,
    Tie,
    Bound,
}

impl Edit {
    fn problem(self) -> Result<Problem> {
        match self {
            Self::Mirror => BASE.replace("P[2]~R[0]", "P[2]~R[0];R[0]~P[2]"),
            Self::Reorder => BASE.replace(
                "early={P[2]~R[0]}\nlate={P[4]~R[0]}",
                "late={P[4]~R[0]}\nearly={P[2]~R[0]}",
            ),
            Self::Align => format!("{BASE}\nalign={{P[4]~!R[0]}}"),
            Self::Place => BASE.replace("P[1]", "P[3]"),
            Self::Bound => BASE.replace("i<5", "i<4"),
            Self::Base | Self::Weight | Self::Tie => BASE.to_owned(),
        }
        .parse()
    }

    fn weights(self) -> [u32; 2] {
        [2, if matches!(self, Self::Weight) { 3 } else { 1 }]
    }

    fn strategy(self) -> SharedOptions {
        let [early, late] = self.weights();
        let first = if matches!(self, Self::Tie) { "R" } else { "P" };
        let goals = Goals::new().tie_break([first]);
        let weights = vec![("early".into(), 1, early), ("late".into(), 1, late)];
        SharedOptions { goals, weights, ..SharedOptions::default() }
    }

    // Unit slope, at least four consecutive instances per statement and offsets
    // in 0..=4 leave no empty ticks. Occupied-step gaps are exact tick gaps here.
    fn score(self, plan: &CheckedPlan) -> [u32; 2] {
        let obs = plan.observations();
        let gap =
            |name: &str| obs.get(&Name::text(name)).map_or(0, |o| u32::try_from(o.gap).unwrap());
        let [early, late] = self.weights();
        [u32::from(gap("align") != 0), early * gap("early") + late * gap("late")]
    }
}

struct Report {
    cold: [usize; 2],
    warm: [usize; 2],
    previous: Option<[u32; 2]>,
    score: [u32; 2],
    clock: Clock,
    memory: MemoryPlan,
}

fn compare(edit: Edit) -> std::result::Result<Report, memory::Error> {
    let mut cache = SharedCache::default();
    let base = Edit::Base.problem()?;
    let original = base.shared_clock_cached(&Edit::Base.strategy(), &mut cache)?;
    let original = original.clock().expect("a shared clock");
    let problem = edit.problem()?;
    let strategy = edit.strategy();
    let solver = Solver::Shared(strategy.clone());
    let cold = Request::default();
    let warm = Request::default();
    let fresh = cold.run(|| problem.solve(&solver))?;
    let reused = warm.run(|| problem.shared_clock_cached(&strategy, &mut cache))?;
    let clock = reused.clock().expect("a shared clock");
    assert_eq!(fresh.clock().as_ref(), Some(&clock), "{edit:?}");

    let params = Values::new();
    let previous = match problem.check_clock(original) {
        Ok(schedule) => Some(edit.score(&schedule.instantiate(&params, LIMIT)?)),
        Err(Error::Violation(_)) => None,
        Err(error) => return Err(error.into()),
    };
    let plan = reused.instantiate(&params, LIMIT)?;
    let memory = Memory::new().buffer("P", 64, ["read"]);
    let counts = |r: &Request| [r.count(Work::Distance), r.count(Work::Feasibility)];
    Ok(Report {
        cold: counts(&cold),
        warm: counts(&warm),
        previous,
        score: edit.score(&plan),
        clock,
        memory: memory.measure(&plan)?,
    })
}

// Each preference has one unordered pair. Every intervening event costs one.
fn intervening(plan: &CheckedPlan, observation: &Observation) -> usize {
    let events = || plan.plan().0.iter().flat_map(Step::points);
    let position = |point| events().position(|p| p == point).unwrap();
    let (a, b) = &observation.pair;
    position(a).abs_diff(position(b)) - 1
}

fn main() -> std::result::Result<(), memory::Error> {
    use Edit::{Align, Base, Bound, Mirror, Place, Reorder, Tie, Weight};
    println!("edit cold/warm [distance, feasibility] old->new [miss, weighted ticks] peak clock");
    println!("Witnesses show occupied steps / intervening events.");
    for edit in [Base, Mirror, Reorder, Weight, Align, Place, Tie, Bound] {
        let report = compare(edit)?;
        let old = report.previous.map_or_else(|| "illegal".into(), |s| format!("{s:?}"));
        print!(
            "{edit:?} {:?}/{:?} {old}->{:?} {}B {:?}",
            report.cold,
            report.warm,
            report.score,
            report.memory.peak_bytes(),
            report.clock.order
        );
        let plan = report.memory.checked();
        for (name, observation) in plan.observations() {
            let (a, b) = &observation.pair;
            let work = intervening(plan, observation);
            print!(" {name}({a},{b})={}/{work}", observation.gap);
        }
        println!();
    }
    Ok(())
}

#[cfg(test)]
#[path = "../tests/planning/sensitivity.rs"]
mod tests;
