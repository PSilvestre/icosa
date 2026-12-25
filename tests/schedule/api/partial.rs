use crate::pluto;
use icosa::schedule::Clock;
use icosa::{
    Edit, Error, Name, Problem, Relation, Result, Schedule, Solver, algebra::Flow,
    schedule::AffineOptions,
};

fn clock(names: &[&str]) -> Clock {
    Clock { coefficients: vec![1], order: names.iter().map(|&s| (s.into(), 0)).collect() }
}

/// Leave the children unordered below equal prefixes.
fn unordered(schedule: &Schedule, depth: usize, children: &[&[Name]]) -> Result<Schedule> {
    schedule.edit(&[schedule.split(depth, children, true)?])
}

/// Finish each child before the next one below equal prefixes.
fn sequence(schedule: &Schedule, depth: usize, children: &[&[Name]]) -> Result<Schedule> {
    schedule.edit(&[schedule.split(depth, children, false)?])
}

fn interchange(schedule: &Schedule, statement: &str) -> Result<Schedule> {
    schedule.edit(&[Edit::Interchange { path: schedule.path(statement.into())?, a: 0, b: 1 }])
}

#[test]
fn unordered_children_erase_only_equal_prefix_ties() -> Result<()> {
    let p: Problem = "domain=[N,U]->{A[i]:0<=i<N;B[i]:0<=i<N;C[i]:0<=i<N}
        chain={A[i]->A[i+1]}"
        .parse()?;
    let schedule = p.check_clock(clock(&["A", "B", "C"]))?;
    assert!(schedule.serial().order(Some(0))?.is_empty()?);
    let prefix = schedule.serial().order(Some(1))?;
    assert_eq!(prefix.parameters(), ["N", "U"].map(Name::from));
    let left = unordered(&schedule, 1, &[&["A".into(), "B".into()], &["C".into()]])?;
    let right = unordered(&schedule, 1, &[&["C".into()], &["B".into(), "A".into()]])?;
    assert!(left.order(None)?.is_equal(&right.order(None)?)?);
    let ties: Relation = "[N]->{A[i]->C[i]:0<=i<N}".parse()?;
    assert!(!left.guarantees(&ties)?);
    assert!(!left.guarantees(&ties.reverse())?);
    assert!(left.guarantees(&"[N]->{A[i]->B[i]:0<=i<N}".parse()?)?);
    assert!(left.guarantees(&"[N]->{C[i]->A[i+1]:0<=i<N-1}".parse()?)?);
    assert!(left.guarantees(&"{A[-1]->B[0]}".parse()?).is_err());
    let each = unordered(&left, 1, &[&["A".into()], &["B".into()]])?;
    assert!(each.order(None)?.is_equal(&prefix)?);
    Ok(())
}

#[test]
fn changed_levels_agree_on_their_kind_where_statements_tie() -> Result<()> {
    let p: Problem = "domain={ A[i]:0<=i<4; B[i]:0<=i<4 }\nr={ B[i]->B[i+1] }".parse()?;
    let schedule = p.solve(&Solver::default())?;
    let mixed = schedule.relevel(|space, levels| {
        levels[0].unordered = space.name() == Name::from("A");
    });
    let Err(Error::Invalid(message)) = mixed else { panic!("A and B tie before level 0") };
    assert!(message.contains("kind differs"), "{message}");
    let same = schedule.relevel(|_, _| ())?;
    let read = Schedule::from_json(&same.to_json()?)?;
    assert!(read.order(None)?.is_equal(&same.order(None)?)?);
    Ok(())
}

#[test]
fn children_partition_a_whole_parent_at_a_valid_depth() -> Result<()> {
    let p: Problem = "domain={A[]; B[]; C[]}".parse()?;
    let schedule = p.check_clock(clock(&["A", "B", "C"]))?;
    assert!(unordered(&schedule, 2, &[&["A".into(), "B".into()], &["C".into()]]).is_err());
    let right = unordered(&schedule, 1, &[&["C".into()], &["B".into(), "A".into()]])?;
    assert!(right.path("missing".into()).is_err());
    assert!(interchange(&right, "C").is_err());
    assert!(unordered(&right, 0, &[&["A".into()], &["B".into()]]).is_err());
    assert!(unordered(&schedule, 1, &[&["A".into()], &["A".into(), "C".into()]]).is_err());
    Ok(())
}

#[test]
fn discarding_a_required_tie_is_an_unordered_violation() -> Result<()> {
    let p: Problem = "domain={A[];B[]}\ndata={A[]->B[]}".parse()?;
    let schedule = p.check_clock(clock(&["A", "B"]))?;
    assert!(matches!(
        unordered(&schedule, 0, &[&["A".into()], &["B".into()]]),
        Err(Error::Violation(w)) if w.reason == icosa::schedule::OrderFailure::Unordered
    ));
    Ok(())
}

#[test]
fn partial_flow_respects_kills_and_read_before_write() -> Result<()> {
    let reads: Relation = "{R[]->M[i]:0<=i<=2}".parse()?;
    let writes = "{W[]->M[i]:0<=i<=2;R[]->M[1]}".parse()?;
    let kills = "{K[]->M[0];U[]->M[2]}".parse()?;
    let order = "{W[]->R[];W[]->K[];K[]->R[]}".parse()?;
    let flow = Flow::partial(&reads, &writes, &Relation::default(), &kills, &order)?;
    let (must, may) = flow.projected()?;
    assert!(must.is_equal(&"{W[]->R[]}".parse()?)?);
    assert!(may.is_equal(&must)?);
    assert!(flow.no_source.is_equal(&"{R[]->M[0]}".parse()?)?);
    assert!(flow.may_no_source.is_equal(&"{R[]->M[0];R[]->M[2]}".parse()?)?);
    let incomplete = "{W[]->K[];K[]->R[]}".parse()?;
    assert!(Flow::partial(&reads, &writes, &Relation::default(), &kills, &incomplete).is_err());
    Ok(())
}

#[test]
fn unordered_writes_are_possible_but_neither_is_guaranteed() -> Result<()> {
    let p: Problem = "domain={A[];B[];R[]}\ndata={A[]->R[];B[]->R[]}".parse()?;
    let mut clock = clock(&["A", "B", "R"]);
    clock.order[2].1 = 1;
    let schedule = p.check_clock(clock)?;
    let siblings: &[&[Name]] = &[&["A".into()], &["B".into()], &["R".into()]];
    let order = unordered(&schedule, 1, siblings)?.order(None)?;
    let reads = "{R[]->M[]}".parse()?;
    let writes = "{A[]->M[];B[]->M[]}".parse()?;
    let empty = Relation::default();
    let flow = Flow::partial(&reads, &writes, &empty, &empty, &order)?;
    let (must, may) = flow.projected()?;
    assert!(must.is_empty()?);
    assert!(may.is_equal(&order)?);
    assert!(flow.may_no_source.is_empty()?);
    Ok(())
}

#[test]
fn sequences_reorder_entire_subtrees_without_ordering_parallel_siblings() -> Result<()> {
    let problem: Problem = "domain=[N]->{A[i]:0<=i<N; B[i]:0<=i<N; C[i]:0<=i<N; D[i]:0<=i<N}
    data={A[i]->C[i]; B[i]->C[i]}"
        .parse()?;
    let serial = problem.check_clock(clock(&["D", "A", "B", "C"]))?;
    let root = sequence(&serial, 0, &[&["A".into(), "B".into(), "D".into()], &["C".into()]])?;
    let schedule = |children: &[&[Name]]| {
        let split = unordered(&root, 0, children)?;
        let tile = Edit::Tile { path: split.path("A".into())?, sizes: vec![3] };
        sequence(&split.edit(&[tile])?, 1, &[&["B".into()], &["A".into()]])
    };
    let tree = schedule(&[&["A".into(), "B".into()], &["D".into()]])?;
    let alternate = schedule(&[&["D".into()], &["A".into(), "B".into()]])?;
    let separated = "[N]->{A[i]->C[0]:0<=i<N}".parse()?;
    assert!(tree.guarantees(&separated)?);
    assert!(tree.guarantees(&"[N]->{B[2]->A[0]:N>=3}".parse()?)?);
    assert!(tree.guarantees(&"[N]->{A[0]->B[3]:N>=4}".parse()?)?);
    assert!(!tree.guarantees(&"[N]->{A[0]->D[0]:N>=1}".parse()?)?);
    let common = tree.serial().order(None)?.intersection(&alternate.serial().order(None)?)?;
    assert!(tree.order(None)?.is_equal(&common)?);
    assert!(alternate.order(None)?.is_equal(&common)?);
    let map = tree.map()?;
    assert!(map.domain()?.is_equal(problem.domain())? && map.is_injective()?);
    Ok(())
}

#[test]
fn transformations_recheck_the_named_scoped_relation() -> Result<()> {
    let problem: Problem = "domain=[N]->{A[i,j]:0<=i<N and 0<=j<N; Z[]}
    inner={A[i,j]->A[i,j+1]}
    outer={A[i,j]->A[i+1,k]}"
        .parse()?;
    let solved = pluto(&problem, &AffineOptions::default())?;
    let tree = sequence(&solved, 0, &[&["A".into()], &["Z".into()]])?;
    assert!(matches!(
        interchange(&tree, "A"),
        Err(Error::Violation(w))
            if w.reason == icosa::schedule::OrderFailure::Reversed && w.rule == Some("outer".into())
    ));
    let pipeline: Problem = "domain=[N]->{A[i]:0<=i<N;B[i]:0<=i<N}
    feed={A[i]->B[i]}"
        .parse()?;
    let order = pipeline.check_clock(clock(&["A", "B"]))?;
    assert!(matches!(
        sequence(&order, 0, &[&["B".into()], &["A".into()]]),
        Err(Error::Violation(w))
            if w.reason == icosa::schedule::OrderFailure::Reversed && w.rule == Some("feed".into())
    ));
    Ok(())
}

#[test]
fn interchangeable_bands_can_be_permuted_in_only_one_sibling() -> Result<()> {
    let problem: Problem = "domain={A[i,j]:0<=i<4 and 0<=j<4;B[i,j]:0<=i<4 and 0<=j<4}
    edges={A[i,j]->A[i,j+1]; A[i,j]->A[i+1,j-1]; B[i,j]->B[i,j+1]; B[i,j]->B[i+1,j-1]}"
        .parse()?;
    let solved = pluto(&problem, &AffineOptions::default())?;
    let tree = unordered(&solved, 0, &[&["A".into()], &["B".into()]])?;
    let changed = interchange(&tree, "A")?;
    let a = "{A[0,3]->A[1,0]}".parse()?;
    let b = "{B[0,3]->B[1,0]}".parse()?;
    assert_ne!(tree.guarantees(&a)?, changed.guarantees(&a)?);
    assert_eq!(tree.guarantees(&b)?, changed.guarantees(&b)?);
    assert!(!changed.guarantees(&"{A[0,0]->B[1,1]}".parse()?)?);
    Ok(())
}

#[test]
fn a_pullback_breaks_ties_in_the_given_order() -> Result<()> {
    let merged: Problem = "domain={S[i]:0<=i<4}\nstep={S[i]->S[i+1]}".parse()?;
    let schedule = pluto(&merged, &AffineOptions::default())?;
    let contraction = "{A[i]->S[i]; B[i]->S[i]}".parse()?;
    let original: Problem = "domain={A[i]:0<=i<4; B[i]:0<=i<4}\nread={B[i]->A[i]}".parse()?;
    let order = ["B", "A"].map(Name::from);
    let pulled = schedule.pullback(original.clone(), &contraction, &order)?;
    assert_eq!(pulled.notes().order, order);
    assert!(pulled.guarantees(&"{B[i]->A[i]:0<=i<4; A[i]->B[i+1]:0<=i<3}".parse()?)?);
    assert!(matches!(
        schedule.pullback(original, &contraction, &["A", "B"].map(Name::from)),
        Err(Error::Violation(w)) if w.reason == icosa::schedule::OrderFailure::Reversed
    ));
    Ok(())
}
