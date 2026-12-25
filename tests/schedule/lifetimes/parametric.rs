//! Compare symbolic answers with independent small executions and direct counts.
use crate::lifetimes::layout::Layout;
use crate::nm;

use icosa::schedule::objectives::{Layout as Placement, Machine, Objectives};
use icosa::schedule::retention::{Pool, PreparedStorage, RetentionCheck, SymbolicPeak};
use icosa::{
    Error, Goals, Int, Name, Problem, Relation, Request, Result, SharedOptions, Values, Work,
};

fn stream() -> Result<PreparedStorage> {
    Layout {
        values: "[N]->{V[i]:0<=i<N}".parse()?,
        acquires: "[N]->{P[i]->V[i]:0<=i<N}".parse()?,
        holds: "[N]->{R[i]->V[i]:0<=i<N}".parse()?,
        backing: "[N]->{V[i]->B[i]:0<=i<N}".parse()?,
        bytes: "{V[i]->[8];B[i]->[8]}".parse()?,
        pools: vec![(nm("device"), "[N]->{B[i]:0<=i<N}".parse()?, Some(24))],
    }
    .prepare()
}

fn clock() -> Result<Relation> {
    "{P[i]->[i];R[i]->[i+3]}".parse()
}

#[test]
fn certify_capacity_regions_and_recover_a_peak_without_replay() -> Result<()> {
    let trace = stream()?.at(&clock()?)?;
    let context: icosa::Set = "[k,N]->{[]:0<=N<=1000000 and k=2N}".parse()?;
    let cold = Request::new(Some(50_000), None);
    let mut profile = cold.run(|| trace.profile(&context, 1))?;
    assert!(profile.fitting()?.is_equal(&"[N,k]->{[]:0<=N<=3 and k=2N}".parse()?)?);
    let warm = Request::default();
    let all: icosa::Set = warm.run(|| {
        profile.set_capacity("device", Some(32))?;
        profile.fitting()
    })?;
    assert!(all.is_equal(&context)?);
    assert!(warm.total() < cold.total());
    assert!(profile.set_capacity("missing", None).is_err());
    let request = Request::new(Some(50_000), None);
    let peak = request.run(|| profile.peak("device"))?.unwrap();
    assert_eq!(request.count(Work::MemoryEvent), 0);
    check_peak(&peak)
}

fn check_peak(peak: &SymbolicPeak) -> Result<()> {
    assert_eq!(peak.bytes, Int::from(32));
    assert_eq!(peak.parameters[&nm("k")], &peak.parameters[&nm("N")] * 2);
    assert!(peak.cut[0] >= Int::from(3) && peak.cut[0] < peak.parameters[&nm("N")]);
    let end = &peak.cut[0];
    let expected = format!("{{B[i]:{}<=i<={end}}}", end - 3).parse()?;
    assert!(peak.allocations.is_equal(&expected)?);
    assert!(peak.holds.range()?.is_equal(&expected)?);
    assert_eq!(peak.allocations.parameters(), &[] as &[Name]);
    assert_eq!(peak.holds.parameters(), &[] as &[Name]);
    Ok(())
}

#[test]
fn symbolic_capacity_matches_every_small_replay() -> Result<()> {
    let trace = stream()?.at(&clock()?)?;
    let context: icosa::Set = "[N]->{[]:-2<=N<=9}".parse()?;
    let mut profile = trace.profile(&context, 1)?;
    for limit in [0, 7, 8, 16, 24, 31, 32, 48] {
        profile.set_capacity("device", Some(limit))?;
        let fits = profile.fitting()?;
        for n in -2..=9 {
            let v = Values::from([("N".into(), Int::from(n))]);
            let peak = match trace.check(&v, 1, 100)? {
                RetentionCheck::Fits(p) => p[0].physical,
                RetentionCheck::Exceeds(w) => w.peak.physical,
                RetentionCheck::MissingClock(_) => unreachable!(),
            };
            assert_eq!(fits.count(&v)?, Int::from(u8::from(peak <= limit)));
        }
    }
    Ok(())
}

#[test]
fn zero_usage_and_absent_context_are_different() -> Result<()> {
    let trace = stream()?.at(&clock()?)?;
    let zero = trace.profile(&"[N]->{[]:N=-7}".parse()?, 1)?;
    let peak = zero.peak("device")?.unwrap();
    assert_eq!(peak.parameters[&nm("N")], Int::from(-7));
    assert_eq!(peak.bytes, Int::ZERO);
    assert!(peak.allocations.is_empty()? && peak.holds.is_empty()?);
    let empty = trace.profile(&"[N]->{[]:N<N}".parse()?, 1)?;
    assert!(empty.peak("device")?.is_none());
    assert!(empty.fitting()?.is_empty()?);
    assert!(trace.profile(&"[cut0]->{[]}".parse()?, 1).is_err());
    let missing = stream()?.at(&"{P[i]->[i]}".parse()?)?;
    assert!(matches!(missing.profile(&"{[]}".parse()?, 1), Err(Error::Invalid(_))));
    let cancelled = Request::default();
    cancelled.cancel();
    assert_eq!(cancelled.run(|| zero.fitting().map(|_| ())), Err(Error::Cancelled));
    Ok(())
}

#[test]
fn overlapping_slices_release_independent_units() -> Result<()> {
    let pool =
        Pool { name: "ram".into(), allocations: "{U[i]:0<=i<6}".parse()?, capacity: Some(40) };
    let layout = PreparedStorage::regions(
        &"{A[]->Left[]; B[]->Right[]}".parse()?,
        &"{X[]->Left[]; Y[]->Right[]}".parse()?,
        &"{Left[]->U[i]:0<=i<4; Right[]->U[i]:2<=i<6}".parse()?,
        &"{U[i]->[10]}".parse()?,
        vec![pool],
    )?;
    for (start, peak) in [(1, 60), (3, 40)] {
        let clock = format!("{{A[]->[0];X[]->[1];B[]->[{start}];Y[]->[4]}}").parse()?;
        let trace = layout.at(&clock)?;
        let usage = trace.usage("ram", 1)?;
        let model = trace.profile(&"{[]}".parse()?, 1)?;
        assert_eq!(model.peak("ram")?.unwrap().bytes, Int::from(peak));
        assert_eq!(model.fitting()?.is_empty()?, peak > 40);
        let at = |cut| Values::from([("cut0".into(), Int::from(cut))]);
        if start == 1 {
            assert_eq!(usage.logical.evaluate(&at(1))?, 80.into());
            assert_eq!(usage.physical.evaluate(&at(1))?, 60.into());
        } else {
            assert_eq!(usage.logical.evaluate(&at(2))?, 0.into());
            assert_eq!(usage.physical.evaluate(&at(2))?, 20.into());
        }
    }
    Ok(())
}

#[test]
fn reprice_incomparable_clocks_without_solving_again() -> Result<()> {
    let p: Problem = "domain={A[];B[];C[]}\nread={A[]->C[];B[]->C[]}".parse()?;
    let layout = Layout {
        values: "{X[0];X[1];Y[0];Y[1]}".parse()?,
        acquires: "{A[]->X[0];B[]->X[1];B[]->Y[0];A[]->Y[1]}".parse()?,
        holds: "{C[]->X[0];C[]->Y[0]}".parse()?,
        backing: "{X[i]->X[i]:0<=i<=1;Y[i]->Y[i]:0<=i<=1}".parse()?,
        bytes: "{X[i]->[1];Y[i]->[1]}".parse()?,
        pools: vec![
            (nm("x"), "{X[0];X[1]}".parse()?, Some(1)),
            (nm("y"), "{Y[0];Y[1]}".parse()?, Some(1)),
        ],
    }
    .prepare()?;
    let strategy =
        SharedOptions { coefficients: vec![vec![]], max_offset: 0, ..Default::default() };
    let ctx: icosa::Set = "{[]}".parse()?;
    let mut frontier = Objectives {
        machine: Machine::Symbolic,
        layout: Placement::Pools(layout.clone()),
        context: ctx.clone(),
        limit: 0,
        costs: [].into(),
        tiers: vec![],
    }
    .frontier(&p, &strategy)?;
    assert_eq!(frontier.choices().len(), 2);
    let warm = Request::default();
    warm.run(|| {
        for (pool, other) in [("x", "y"), ("y", "x")] {
            let (choice, excess) = frontier.best(&[(nm(pool), 4)])?;
            assert_eq!(excess, 1.into());
            assert_eq!(choice.peaks[&nm(pool)], 1.into());
            assert_eq!(choice.peaks[&nm(other)], 2.into());
        }
        frontier.set_capacity("x", Some(2))?;
        let (choice, excess) = frontier.best(&[(nm("x"), 5)])?;
        assert_eq!(excess, 0.into());
        assert_eq!(choice.peaks[&nm("x")], 2.into());
        Ok(())
    })?;
    assert_eq!(warm.count(Work::Pivot) + warm.count(Work::IntegerNode), 0);
    for c in frontier.choices() {
        c.schedule.instantiate(&Values::new(), 4)?;
    }
    let short = SharedOptions { budget: 1, ..strategy };
    assert!(matches!(
        Objectives {
            machine: Machine::Symbolic,
            layout: Placement::Pools(layout.clone()),
            context: ctx.clone(),
            limit: 0,
            costs: [].into(),
            tiers: vec![]
        }
        .frontier(&p, &short),
        Err(Error::Limit(_))
    ));
    Ok(())
}

#[test]
fn pricing_a_required_read_keeps_it_mandatory() -> Result<()> {
    let p: Problem = "domain=[N]->{P[i]:0<=i<N;R[i]:0<=i<N}\nread={P[i]->R[i]}".parse()?;
    let ctx: icosa::Set = "[N]->{[]:N=2}".parse()?;
    let strategy = SharedOptions {
        goals: Goals::new().lifetime([("read", 1)]).tie_break(["R", "P"]),
        max_offset: 0,
        budget: 2,
        ..Default::default()
    };
    let measured = Objectives {
        machine: Machine::Serial,
        layout: Placement::None,
        context: ctx.clone(),
        limit: 4,
        costs: [].into(),
        tiers: vec![],
    }
    .best(&p, &strategy, None)?;
    assert_eq!(measured.schedule.clock().unwrap().order, [(nm("P"), 0), (nm("R"), 0)]);
    assert_eq!(measured.summary.gaps[&nm("read")].cost, 0);

    let layout = stream()?;
    let result = Objectives {
        machine: Machine::Symbolic,
        layout: Placement::Pools(layout.clone()),
        context: ctx.clone(),
        limit: 0,
        costs: [].into(),
        tiers: vec![],
    }
    .frontier(&p, &strategy)?;
    let (choice, _) = result.best(&[])?;
    assert_eq!(choice.schedule.clock(), measured.schedule.clock());
    assert_eq!(choice.penalties[&nm("read")], Int::ZERO);
    Ok(())
}

#[test]
fn symbolic_schedule_search_never_materializes_the_stream() -> Result<()> {
    let p: Problem = "domain=[N]->{P[i]:0<=i<N;R[i]:0<=i<N}\nread={P[i]->R[i]}".parse()?;
    let ctx: icosa::Set = "[N]->{[]:1<=N<=1000000}".parse()?;
    let strategy = SharedOptions { max_offset: 1, ..Default::default() };
    let req = Request::new(Some(250_000), None);
    let layout = stream()?;
    let front = req.run(|| {
        Objectives {
            machine: Machine::Symbolic,
            layout: Placement::Pools(layout.clone()),
            context: ctx.clone(),
            limit: 0,
            costs: [].into(),
            tiers: vec![],
        }
        .frontier(&p, &strategy)
    })?;
    let (choice, excess) = front.best(&[])?;
    assert_eq!(choice.peaks[&nm("device")], 8.into());
    assert_eq!(excess, Int::ZERO);
    assert_eq!(req.count(Work::MemoryEvent), 0);
    Ok(())
}
