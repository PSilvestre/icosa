//! Diagnose a cycle and compare two checked schedules under a buffer limit.
use icosa::schedule::{CheckedPlan, ConflictKind, SharedCache, Step};
use icosa::{Goals, Name, Problem, Schedule, Values, schedule::SharedOptions};
use icosa_planning::memory::{Error, Memory};
use icosa_planning::objectives::{Candidate, Cost, Machine, Metric, Objectives, Source, Tier};

const MIB: u64 = 1 << 20;
const PIPELINE: &str = "
    domain  = { P[i] : 0 <= i < 4; R[i] : 0 <= i < 4 }
    produce = { P[i] -> P[i+1] : 0 <= i < 3 }
    consume = { R[i] -> R[i+1] : 0 <= i < 3 }
    read    = { P[i] -> R[i] }
    early   = { P[0] ~ R[0] }
    late    = { P[3] ~ R[0] }";

fn strategy(early: u32, late: u32) -> SharedOptions {
    SharedOptions {
        goals: Goals::new().tier([("early", early), ("late", late)]).tie_break(["P"]),
        max_offset: 3,
        ..SharedOptions::default()
    }
}

fn report(label: &str, plan: &CheckedPlan, model: &Memory, expected: u128) -> Result<(), Error> {
    let usage = model.measure(plan)?;
    let peak = usage.peak_bytes() / u128::from(MIB);
    assert_eq!(usage.peak_bytes(), expected * u128::from(MIB));
    assert_eq!(usage.reserved_bytes(), usage.peak_bytes());
    print!("{label} {peak} MiB");
    for point in plan.plan().0.iter().flat_map(Step::points) {
        print!(" {}{}", point.space.name(), point.coordinates[0]);
    }
    println!();
    Ok(())
}

fn main() -> Result<(), Error> {
    let values = Values::new();
    let cyclic: Problem = format!("{PIPELINE}\nwrap = {{ P[3] -> P[0] }}").parse()?;
    let conflict = cyclic.diagnose_cycle(&values, 16)?.expect("cycle through all producers");
    assert_eq!(conflict.kind(), ConflictKind::Cycle);
    assert_eq!(conflict.rules(), ["produce", "wrap"].map(Name::text));
    for edge in conflict.witnesses() {
        println!("{} {} {}", edge.rule, edge.before, edge.after);
    }

    let problem: Problem = PIPELINE.parse()?;
    let memory = Memory::new().buffer("P", 128 * MIB, ["read"]);
    let mut cache = SharedCache::default();
    let early = problem.shared_clock_cached(&strategy(2, 1), &mut cache)?;
    let late = strategy(1, 2);
    let changed = problem.shared_clock_cached(&late, &mut cache)?;
    for (label, schedule, peak) in [("early", early, 128), ("late", changed, 512)] {
        let plan = schedule.instantiate(&values, 16)?;
        report(label, &plan, &memory, peak)?;
    }

    // Rank the same family by live and reserved bytes before the preference tiers.
    let slots = memory.clone().with_budget(u128::from(128 * MIB));
    let bytes = [Metric::SlotPeak, Metric::SlotReserved];
    let mut tiers: Vec<_> = bytes.map(|metric| Tier::Worst(Cost::Metric(metric))).into();
    tiers.extend(Tier::goals(&problem, &late, Metric::Work)?);
    let bounded = Objectives {
        context: "{[]}".parse()?,
        machine: Machine::Serial { limit: 16, costs: [].into(), slots: Some(slots) },
        storage: None,
        tiers,
    };
    let family = Candidate { name: "late".into(), source: Source::Family(late) };
    let ranking = bounded.rank(&problem, &[family])?;
    let best = ranking.best().filter(|best| best.violations.is_empty()).expect("128 MiB suffice");
    let plan = Schedule::from_map(problem, &best.schedule_map)?.instantiate(&values, 16)?;
    report("bounded", &plan, &memory, 128)
}

#[test]
fn reproduce_buffer_costs() -> Result<(), Error> {
    main()
}
