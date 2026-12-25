use crate::lifetimes::layout::Layout;
use crate::nm;
use icosa::schedule::objectives::{Layout as Placement, Machine, Objectives};
use icosa::schedule::retention::PreparedStorage;
use icosa::{Error, Goals, Int, Problem, Request, Result, Set, SharedOptions, Work};

fn storage() -> Result<PreparedStorage> {
    let units: Set = "{X[0];X[1]}".parse()?;
    Layout {
        values: units.clone(),
        acquires: "{A[0]->X[0];A[1]->X[1]}".parse()?,
        holds: "{B[0]->X[0]}".parse()?,
        backing: units.identity()?,
        bytes: "{X[i]->[8]}".parse()?,
        pools: vec![(nm("ram"), units, Some(16))],
    }
    .prepare()
}

#[test]
fn retaining_individual_penalties_allows_repricing_after_search() -> Result<()> {
    let p: Problem = "domain={A[i]:0<=i<=2;B[0]}
        read={A[0]->B[0]}
        early={A[0]~!B[0]}
        late={A[2]~B[0]}"
        .parse()?;
    let strategy = SharedOptions {
        goals: Goals::new().tier([("late", 4), ("early", 1)]),
        max_offset: 2,
        ..Default::default()
    };
    let mut front = Objectives {
        machine: Machine::Symbolic,
        layout: Placement::Pools(storage()?),
        context: "{[]}".parse()?,
        limit: 0,
        costs: [].into(),
        tiers: vec![],
    }
    .frontier(&p, &strategy)?;
    let warm = Request::default();
    warm.run(|| {
        let (late, excess) = front.best(&[])?;
        assert_eq!(excess, Int::ZERO);
        assert_eq!(late.peaks[&nm("ram")], 16.into());
        assert_eq!(late.penalties[&nm("late")], Int::ZERO);
        assert_eq!(late.penalties[&nm("early")], 1.into());

        front.set_capacity("ram", Some(8))?;
        let (fits, excess) = front.best(&[])?;
        assert_eq!(excess, Int::ZERO);
        assert_eq!(fits.peaks[&nm("ram")], 8.into());
        assert_eq!(fits.penalties[&nm("late")], 1.into());

        Ok(())
    })?;
    assert_eq!(warm.count(Work::Pivot) + warm.count(Work::IntegerNode), 0);
    let warm = Request::default();
    warm.run(|| {
        front.set_capacity("ram", None)?;
        front.set_preference("early", 0, 0)?;
        assert_eq!(front.best(&[])?.0.penalties[&nm("late")], Int::ZERO);
        front.set_preference("early", 0, 1)?;
        front.set_preference("late", 1, 100)?;
        let (early, _) = front.best(&[])?;
        assert_eq!(early.penalties[&nm("late")], 2.into());
        assert_eq!(early.penalties[&nm("early")], Int::ZERO);
        assert!(front.set_preference("read", 0, 1).is_err());
        Ok(())
    })?;
    assert_eq!(warm.count(Work::Pivot) + warm.count(Work::IntegerNode), 0);
    Ok(())
}

#[test]
fn context_scopes_distances_and_alignment_without_materializing_events() -> Result<()> {
    let p: Problem = "domain=[N]->{A[i]:0<=i<=1 or 2<=i<=N;B[0]}
        read={A[0]->B[0]}
        reverse=[N]->{A[N]~A[0]}
        aligned=[N]->{A[0]~!A[N]}"
        .parse()?;
    let storage = storage()?;
    let strategy = SharedOptions { max_offset: 0, ..Default::default() };
    for (context, distance, miss) in [
        ("[N]->{[]:N<0}", 0, 0),
        ("[N]->{[]:N=0}", 0, 0),
        ("[N]->{[]:0<=N<=1000000}", 1_000_000, 1),
    ] {
        let request = Request::default();
        let ctx: icosa::Set = context.parse()?;
        let front = request.run(|| {
            Objectives {
                machine: Machine::Symbolic,
                layout: Placement::Pools(storage.clone()),
                context: ctx.clone(),
                limit: 0,
                costs: [].into(),
                tiers: vec![],
            }
            .frontier(&p, &strategy)
        })?;
        let (choice, _) = front.best(&[])?;
        assert_eq!(choice.penalties[&nm("reverse")], distance.into());
        assert_eq!(choice.penalties[&nm("aligned")], miss.into());
        assert_eq!(request.count(Work::MemoryEvent), 0);
    }
    let all: icosa::Set = "[N]->{[]}".parse()?;
    assert!(matches!(
        Objectives {
            machine: Machine::Symbolic,
            layout: Placement::Pools(storage.clone()),
            context: all.clone(),
            limit: 0,
            costs: [].into(),
            tiers: vec![]
        }
        .frontier(&p, &strategy),
        Err(Error::Unbounded)
    ));
    let align = SharedOptions { goals: Goals::new().tier([("aligned", 1)]), ..strategy };
    let front = Objectives {
        machine: Machine::Symbolic,
        layout: Placement::Pools(storage.clone()),
        context: all.clone(),
        limit: 0,
        costs: [].into(),
        tiers: vec![],
    }
    .frontier(&p, &align)?;
    assert_eq!(front.best(&[])?.0.penalties[&nm("aligned")], 1.into());
    Ok(())
}
