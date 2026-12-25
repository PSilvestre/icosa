use icosa::schedule::Clock;
use icosa::{
    Accesses, Error, Problem, Relation, Request, Result, Rule, Schedule, Set, algebra::Flow,
    schedule::Times,
};

fn accesses(reads: &str, must_writes: &str) -> Result<Accesses> {
    Ok(Accesses { reads: reads.parse()?, must_writes: must_writes.parse()?, ..Accesses::default() })
}

/// Instances with equal timestamps are unordered.
fn times(map: &str) -> Result<Times> {
    Times::from_maps([&map.parse()?])
}

#[test]
fn caller_rules_extend_only_the_requested_problem() -> Result<()> {
    let domain = "[N] -> { W[i] : 0<=i<2; R[i] : 0<=i<2 }".parse()?;
    let a = accesses("{ R[i] -> X[i] : 0<=i<2 }", "{ W[i] -> X[i] : 0<=i<2 }")?;
    let facts = a.analyze_order(&domain, &"{ W[i] -> R[i] : 0<=i<2 }".parse()?)?;
    let next = Rule::before("next", "{ R[i] -> W[i+1] }".parse()?);
    let extended = facts.problem_with([next])?;
    for rule in extended.rules() {
        assert_eq!(rule.pairs().parameters(), domain.parameters());
    }
    let extra = extended.rules().iter().find(|r| r.name() == "next".into()).unwrap();
    assert!(extra.pairs().is_equal(&"{ R[0] -> W[1] }".parse()?)?);

    let problem = facts.problem()?;
    let schedule = problem.check_clock(Clock {
        coefficients: vec![],
        order: vec![("W".into(), 0), ("R".into(), 1)],
    })?;
    facts.check(&schedule)?;
    assert!(matches!(
        schedule.check(&extended),
        Err(Error::Violation(w))
            if w.rule == Some("next".into())
                && (w.before.to_string(), w.after.to_string()) == ("R[0]".into(), "W[1]".into())
                && w.reason == icosa::schedule::OrderFailure::Reversed
    ));
    Ok(())
}

#[test]
fn derived_rules_keep_their_original_domain_and_names() -> Result<()> {
    let domain = "{ A[] }".parse()?;
    let facts = Accesses::default().analyze_order(&domain, &Relation::default())?;
    for extra in
        [Rule::near("RAW", Relation::default()), Rule::before("other", "{ A[] -> B[] }".parse()?)]
    {
        assert!(matches!(facts.problem_with([extra]), Err(Error::Invalid(_))));
    }
    let other: Problem = "domain = { B[] }".parse()?;
    let schedule =
        other.check_clock(Clock { order: vec![("B".into(), 0)], coefficients: vec![] })?;
    assert!(matches!(facts.check(&schedule), Err(Error::Invalid(_))));

    let ambiguous = "{ A[]; A[0] }".parse()?;
    let facts = Accesses::default().analyze_order(&ambiguous, &Relation::default())?;
    assert!(matches!(facts.problem(), Err(Error::Invalid(_))));
    Ok(())
}

#[test]
fn empty_owner_spaces_still_require_a_declared_statement() -> Result<()> {
    let a = Accesses {
        reads: "{ Load[] -> X[] }".parse()?,
        must_writes: "{ Store[] -> X[] }".parse()?,
        sites: "{ Load[] -> R[]; Store[] -> W[]; Store[] -> Absent[] : false }".parse()?,
        phases: "{ Load[] -> [0]; Store[] -> [0] }".parse()?,
        ..Accesses::default()
    };
    let domain = "{ W[]; R[] }".parse()?;
    let facts = a.analyze_order(&domain, &"{ W[] -> R[] }".parse()?)?;
    assert!(matches!(facts.problem(), Err(Error::Invalid(_))));
    Ok(())
}

#[test]
fn sources_survive_by_location_at_reads_and_exit() -> Result<()> {
    let a = Accesses {
        reads: "{ R[] -> X[i] : 0 <= i < 2 }".parse()?,
        must_writes: "{ A[] -> X[i] : 0 <= i < 2; B[] -> X[0] }".parse()?,
        exit: "{ X[0]; X[1] }".parse()?,
        ..Accesses::default()
    };
    let domain = "{ A[]; B[]; R[] }".parse()?;
    let facts = a.analyze(&domain, &times("{ A[] -> [0]; B[] -> [1]; R[] -> [2] }")?)?;
    assert!(
        facts.flow().must.is_equal(&"{ A[] -> [R[] -> X[1]]; B[] -> [R[] -> X[0]] }".parse()?)?
    );
    assert!(facts.raw().is_equal(&"{ A[] -> R[]; B[] -> R[] }".parse()?)?);
    assert!(facts.live_out().is_equal(&"{ A[] -> X[1]; B[] -> X[0] }".parse()?)?);
    assert!(facts.waw().is_equal(&"{ A[] -> B[] }".parse()?)?);
    let reversed = "{ B[] -> A[]; A[] -> R[]; B[] -> R[] }".parse()?;
    assert!(matches!(
        facts.problem()?.check_order(&reversed),
        Err(Error::Violation(w))
            if w.reason == icosa::schedule::OrderFailure::Reversed && w.rule == Some("WAW".into())
    ));
    Ok(())
}

#[test]
fn anti_dependence_prevents_clobbering_a_live_value() -> Result<()> {
    let a = accesses("{ R[] -> X[]; S[] -> X[] }", "{ A[] -> X[]; B[] -> X[] }")?;
    let domain = "{ A[]; B[]; R[]; S[] }".parse()?;
    let order = times("{ A[] -> [0]; R[] -> [1]; B[] -> [2]; S[] -> [3] }")?;
    let facts = a.analyze(&domain, &order)?;
    assert!(facts.raw().is_equal(&"{ A[] -> R[]; B[] -> S[] }".parse()?)?);
    assert!(facts.war().is_equal(&"{ R[] -> B[] }".parse()?)?);
    let candidate = "{ A[] -> B[]; A[] -> R[]; A[] -> S[];
                       B[] -> R[]; B[] -> S[]; R[] -> S[] }"
        .parse()?;
    assert!(matches!(
        facts.problem()?.check_order(&candidate),
        Err(Error::Violation(w))
            if w.reason == icosa::schedule::OrderFailure::Reversed && w.rule == Some("WAR".into())
    ));
    Ok(())
}

#[test]
fn erasure_and_entry_are_distinct_even_with_optional_writes() -> Result<()> {
    let mut a = Accesses {
        reads: "{ R[] -> X[]; R[] -> Y[] }".parse()?,
        must_writes: "{ A[] -> X[] }".parse()?,
        kills: "{ K[] -> X[] }".parse()?,
        may_writes: "{ B[] -> X[] }".parse()?,
        entry: "{ X[]; Y[] }".parse()?,
        exit: "{ X[] }".parse()?,
        ..Accesses::default()
    };
    let domain = "{ A[]; K[]; B[]; R[] }".parse()?;
    let order = times("{ A[] -> [0]; K[] -> [1]; B[] -> [2]; R[] -> [3] }")?;
    let facts = a.analyze(&domain, &order)?;
    assert!(facts.live_in().is_equal(&"{ R[] -> Y[] }".parse()?)?);
    assert!(facts.flow().killed.is_equal(&"{ R[] -> X[] }".parse()?)?);
    assert!(facts.flow().no_source.is_equal(facts.live_in())?);
    assert!(facts.flow().may_no_source.is_equal(&a.reads)?);
    assert!(facts.problem().is_err());
    a.reads = Relation::default();
    assert!(a.analyze(&domain, &order)?.problem().is_err());
    a.exit = "{ Y[] }".parse()?;
    a.analyze(&domain, &order)?.problem()?;
    a.entry = Set::default();
    assert!(a.analyze(&domain, &order)?.problem().is_err());
    Ok(())
}

#[test]
fn ambiguous_writers_cannot_be_resolved_by_a_solver_tie_break() -> Result<()> {
    let a = accesses("{ R[] -> X[] }", "{ A[] -> X[]; B[] -> X[] }")?;
    let domain = "{ A[]; B[]; R[] }".parse()?;
    let before = "{ A[] -> R[]; B[] -> R[] }".parse()?;
    let facts = a.analyze_order(&domain, &before)?;
    assert!(facts.flow().must.is_empty()?);
    assert!(facts.raw().is_equal(&before)?);
    assert!(facts.ambiguous().is_equal(&"{ A[] -> B[]; B[] -> A[] }".parse()?)?);
    assert!(matches!(
        facts.problem(),
        Err(Error::Violation(w)) if w.reason == icosa::schedule::OrderFailure::Unordered
    ));
    Ok(())
}

#[test]
fn invalid_orders_and_infinite_histories_fail_closed() -> Result<()> {
    let a = accesses("{ C[] -> X[] }", "{ A[] -> X[] }")?;
    let domain = "{ A[]; B[]; C[] }".parse()?;
    assert!(a.analyze_order(&domain, &"{ A[] -> B[]; B[] -> C[] }".parse()?).is_err());
    let empty = Relation::default();
    assert!(matches!(
        Flow::partial(
            &a.reads,
            &"{ W[i] -> X[] : i >= 0 }".parse()?,
            &empty,
            &empty,
            &"{ W[i] -> W[j] : 0 <= i < j; W[i] -> C[] : i >= 0 }".parse()?
        ),
        Err(Error::Unbounded)
    ));
    Ok(())
}

#[test]
fn phases_select_the_source_inside_one_statement() -> Result<()> {
    let mut a = Accesses {
        reads: "{ Load[] -> X[] }".parse()?,
        must_writes: "{ Store[] -> X[] }".parse()?,
        sites: "{ Load[] -> S[]; Store[] -> S[] }".parse()?,
        phases: "{ Store[] -> [0]; Load[] -> [1] }".parse()?,
        ..Accesses::default()
    };
    let domain = "{ S[] }".parse()?;
    let facts = a.analyze_order(&domain, &Relation::default())?;
    assert!(facts.flow().must.is_equal(&"{ Store[] -> [Load[] -> X[]] }".parse()?)?);
    assert!(facts.raw().is_empty()?);
    facts.problem()?;
    a.phases = "{ Store[] -> [1]; Load[] -> [0] }".parse()?;
    let incoming = a.analyze_order(&domain, &Relation::default())?;
    assert!(incoming.live_in().is_equal(&a.reads)?);
    assert!(incoming.problem().is_err());
    Ok(())
}

#[test]
fn independent_updates_need_no_pair_comparisons() -> Result<()> {
    let updates: Relation = "[N] -> { A[i] -> X[i] : 0 <= i < N;
                                     B[i] -> Y[i] : 0 <= i < N }"
        .parse()?;
    let a = Accesses {
        entry: updates.range()?,
        reads: updates.clone(),
        must_writes: updates.clone(),
        ..Accesses::default()
    };
    let facts = a.analyze_order(&updates.domain()?, &Relation::default())?;
    assert_eq!(facts.visited_pairs(), 0);
    assert!(facts.live_in().is_equal(&updates)?);
    facts.problem()?;
    Ok(())
}

#[test]
fn consecutive_writers_leave_only_real_gaps_in_a_read() -> Result<()> {
    let pieces = (0..160)
        .filter(|&i| i != 130)
        .map(|i| format!("W{i}[] -> M[{i}]"))
        .collect::<Vec<_>>()
        .join("; ");
    let a = Accesses {
        reads: "{R[]->M[i]:0<=i<=160}".parse()?,
        must_writes: format!("{{{pieces}}}").parse()?,
        entry: "{M[130];M[160]}".parse()?,
        ..Accesses::default()
    };
    let writes = a.must_writes.domain()?;
    let readers = a.reads.domain()?;
    let facts = a.analyze_order(&writes.union(&readers), &writes.product(&readers)?)?;
    assert!(facts.live_in().is_equal(&"{R[]->M[130];R[]->M[160]}".parse()?)?);
    facts.problem()?;
    Ok(())
}

#[test]
fn shared_storage_only_orders_overlapping_events() -> Result<()> {
    let a = Accesses {
        reads: "{ R[i] -> X[i] : 0<=i<20; R[i] -> X[i+40] : 0<=i<20 }".parse()?,
        must_writes: "{ W[i] -> X[i%20] : 0<=i<40; Spare[] -> X[30] }".parse()?,
        entry: "{ X[i] : 40<=i<60 }".parse()?,
        exit: "{ X[i] : 0<=i<20 }".parse()?,
        ..Accesses::default()
    };
    let domain = "{ W[i] : 0<=i<40; R[i] : 0<=i<20; Spare[] }".parse()?;
    let order = times("{ W[i] -> [i] : 0<=i<40; R[i] -> [i+10] : 0<=i<20; Spare[] -> [0] }")?;
    let facts = a.analyze(&domain, &order)?;
    // Unrelated ties do not change the source or create a missing input.
    assert_eq!(facts.visited_pairs(), 3);
    assert!(facts.ambiguous().is_empty()?);
    let sources = "{ W[i] -> [R[i] -> X[i]] : 0<=i<20 }".parse()?;
    for actual in [&facts.flow().must, &facts.flow().may] {
        assert!(actual.is_equal(&sources)?);
    }
    let incoming = "{ R[i] -> X[i+40] : 0<=i<20 }".parse()?;
    for actual in [facts.live_in(), &facts.flow().no_source, &facts.flow().may_no_source] {
        assert!(actual.is_equal(&incoming)?);
    }
    assert!(facts.war().is_equal(&"{ R[i] -> W[i+20] : 0<=i<20 }".parse()?)?);
    assert!(facts.waw().is_equal(&"{ W[i] -> W[i+20] : 0<=i<20 }".parse()?)?);
    assert!(facts.live_out().is_equal(&"{ W[i+20] -> X[i] : 0<=i<20 }".parse()?)?);
    let serial =
        "{ W[i] -> [i,0] : 0<=i<40; R[i] -> [i+10,1] : 0<=i<20; Spare[] -> [0,2] }".parse()?;
    Schedule::from_map(facts.problem()?, &serial)?;
    Ok(())
}

#[test]
fn dense_conflicts_honor_the_analysis_budget() -> Result<()> {
    let pieces = (0..128).map(|i| format!("W{i}[] -> X[{i}]")).collect::<Vec<_>>().join("; ");
    let a = accesses("{ R[] -> X[i] : 0<=i<128 }", &format!("{{ {pieces} }}"))?;
    let writers = a.must_writes.domain()?;
    let readers = a.reads.domain()?;
    let domain = writers.union(&readers);
    let order = writers.product(&readers)?;
    let analyze = || a.analyze_order(&domain, &order);
    let request = Request::new(Some(4096), None);
    let facts = request.run(analyze)?;
    assert_eq!(facts.visited_pairs(), 256);
    assert!(facts.live_in().is_empty()?);
    assert!(facts.raw().is_equal(&order)?);
    // Publishing the analyzed facts does not visit the writer-reader product again.
    Request::new(Some(0), None).run(|| facts.problem())?;
    let exact = request.total();
    Request::new(Some(exact), None).run(analyze)?;
    let short = Request::new(Some(exact - 1), None);
    assert!(matches!(short.run(analyze), Err(Error::Limit(_))));
    Ok(())
}
