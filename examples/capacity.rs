//! Symbolic windows, parameter regions and peak minimization using one validated layout.
use icosa::schedule::objectives::{Layout as Placement, Machine, Objectives};
use icosa::schedule::retention::{Pool, PreparedStorage, Storage};
use icosa::{Int, Name, Problem, Request, Result, Set, SharedOptions, Work};

const MIB: u128 = 1 << 20;

fn layout() -> Result<PreparedStorage> {
    let buffers = "[N]->{B[i]:0<=i<N}".parse()?;
    let pool = Pool { name: "ram".into(), allocations: buffers, capacity: Some(4096 * MIB) };
    Storage {
        values: "[N]->{V[i]:0<=i<N}".parse()?,
        acquires: "[N]->{P[i]->V[i]:0<=i<N}".parse()?,
        holds: "[N]->{R[i]->V[i]:0<=i<N}".parse()?,
        backing: "[N]->{V[i]->B[i]:0<=i<N}".parse()?,
        bytes: "{V[i]->[8388608]; B[i]->[8388608]}".parse()?,
        pools: vec![pool],
    }
    .prepare()
}

fn main() -> Result<()> {
    let layout = layout()?;
    let trace = layout.at(&"{P[i]->[i]; R[i]->[i+1023]}".parse()?)?;
    let problem: Problem = "domain=[N]->{P[i]:0<=i<N; R[i]:0<=i<N}\nread={P[i]->R[i]}".parse()?;
    let strategy = SharedOptions { max_offset: 1, ..SharedOptions::default() };
    println!("max_N\tpeak_MiB\tcold_work\trepriced_work\tsearch_work\tbest_MiB");
    for n in [1024, 65536, 1_000_000] {
        let context: Set = format!("[N]->{{[]:1<=N<={n}}}").parse()?;
        let cold = Request::default();
        let (mut profile, fits) = cold.run(|| {
            let model = trace.profile(&context, 1)?;
            let fits = model.fitting()?;
            Ok((model, fits))
        })?;
        assert!(fits.is_equal(&"[N]->{[]:1<=N<=512}".parse()?)?);
        let peak = profile.peak("ram")?.unwrap();
        assert_eq!(peak.bytes, Int::from(8192 * MIB));
        let warm = Request::default();
        let more = warm.run(|| {
            profile.set_capacity("ram", Some(6144 * MIB))?;
            profile.fitting()
        })?;
        assert!(more.is_equal(&"[N]->{[]:1<=N<=768}".parse()?)?);
        let search = Request::new(Some(250_000), None);
        let choices = search.run(|| {
            Objectives {
                machine: Machine::Symbolic,
                layout: Placement::Pools(layout.clone()),
                context: context.clone(),
                limit: 0,
                costs: [].into(),
                tiers: vec![],
            }
            .frontier(&problem, &strategy)
        })?;
        let (best, excess) = choices.best(&[])?;
        assert_eq!(excess, Int::ZERO);
        assert_eq!(best.peaks[&Name::text("ram")], Int::from(8 * MIB));
        for request in [&cold, &warm, &search] {
            assert_eq!(request.count(Work::MemoryEvent), 0);
        }
        println!(
            "{n}\t{}\t{}\t{}\t{}\t{}",
            peak.bytes / MIB,
            cold.total(),
            warm.total(),
            search.total(),
            &best.peaks[&Name::text("ram")] / MIB
        );
    }
    Ok(())
}
