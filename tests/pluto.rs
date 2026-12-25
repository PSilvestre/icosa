use icosa::schedule::explain::Explanation;
use icosa::{
    Error, Goals, Name, Point, Problem, Relation, Request, Result, Rule, Schedule, Solver, Values,
    algebra::MatrixLimits,
    runtime::{Limit, Work},
    schedule::{AffineOptions, Fusion, Hyperplane, Kind, SharedOptions},
};
use std::collections::BTreeMap;
use std::ops::Range;

fn nm(name: &str) -> Name {
    Name::from(name)
}

fn pluto(problem: &Problem, options: &AffineOptions) -> Result<Schedule> {
    problem.solve(&Solver::Pluto(options.clone()))
}

fn feautrier(problem: &Problem, options: &AffineOptions) -> Result<Schedule> {
    problem.solve(&Solver::Feautrier(options.clone()))
}

fn shared(problem: &Problem, goals: Goals) -> Result<Schedule> {
    problem.solve(&Solver::Shared(SharedOptions { goals, ..SharedOptions::default() }))
}

/// The affine rows, without the statement rank that ends them.
fn rows_of(schedule: &Schedule) -> Vec<BTreeMap<Name, Hyperplane>> {
    schedule.rows().expect("affine rows")
}

/// The first row of each band.
fn starts_of(schedule: &Schedule) -> Vec<usize> {
    schedule.notes().bands.iter().map(|band| band.levels.start).collect()
}

/// Solve with Pluto and check the schedule against every required rule.
fn solve(problem: &Problem, options: &AffineOptions) -> Result<Schedule> {
    let schedule = pluto(problem, options)?;
    assert!(schedule.guarantees(&problem.channel(Kind::Before))?);
    Ok(schedule)
}

/// Join one copy of `template` per index. `#` is the index and `@` its successor.
fn copies(indices: Range<usize>, template: &str) -> String {
    let copy = |i: usize| template.replace('#', &i.to_string()).replace('@', &(i + 1).to_string());
    indices.map(copy).collect::<Vec<_>>().join(";")
}

/// Unrelated statements that make a statement list longer.
fn padding(n: usize) -> String {
    format!(";{}", copies(0..n, "P#[]"))
}

/// One schedule row for the statement `name`.
fn row(name: &str, coefficients: &[i64]) -> BTreeMap<Name, Hyperplane> {
    let plane =
        Hyperplane { coefficients: coefficients.to_vec(), offset: 0, parameters: Values::new() };
    BTreeMap::from([(nm(name), plane)])
}

#[test]
fn statement_specific_slopes_can_align_a_strided_pipeline() -> Result<()> {
    let p: Problem = "domain=[N]->{A[i]:0<=i<N; B[j]:0<=j<2*N}
    sequence={A[i]->A[i+1]; B[j]->B[j+1]}
    data={A[i]->B[2*i]}
    reuse={A[i] ~ B[2*i]}"
        .parse()?;
    let s = solve(&p, &AffineOptions::default())?;
    let row = &rows_of(&s)[0];
    assert_eq!(row[&nm("A")].coefficients, [2]);
    assert_eq!(row[&nm("B")].coefficients, [1]);
    let params = Values::from([("N".into(), 8.into())]);
    assert_eq!(s.instantiate(&params, 256)?.observations()[&nm("reuse")].gap, 0);
    assert!(
        shared(&p, Goals::new())?.instantiate(&params, 256)?.observations()[&nm("reuse")].gap > 0
    );
    Ok(())
}

#[test]
fn descending_pipeline_aligns_at_the_signed_coefficient_limits() -> Result<()> {
    let problem: Problem = "domain=[N]->{A[i]:0<=i<N; B[j]:-4*N<=j<-2*N}
        order=[N]->{A[i]->A[i-1]; B[j]->B[j-1]; A[i]->B[2*i-4*N]}
        reuse=[N]->{A[i]~B[2*i-4*N]}"
        .parse()?;
    let opts = AffineOptions { max_coefficient: Some(2), ..AffineOptions::default() };
    let schedule = solve(&problem, &opts)?;
    let row = &rows_of(&schedule)[0];
    for (name, slope, shift) in [("A", -2, 2), ("B", -1, -2)] {
        let plane = &row[&nm(name)];
        assert_eq!(plane.coefficients, [slope]);
        assert_eq!(plane.parameters, Values::from([("N".into(), shift.into())]));
    }
    let plan = schedule.instantiate(&Values::from([("N".into(), 8.into())]), 64)?;
    assert_eq!(plan.observations()[&nm("reuse")].gap, 0);
    Ok(())
}

#[test]
fn streaming_blocks_keep_the_optimal_gap_with_bounded_work() -> Result<()> {
    for width in [10, 16, 32] {
        let block = format!("{width}*i<=j<{width}*i+{width}");
        let problem: Problem = format!(
            "domain={{ Consumer[i]:0<=i<4; Producer[i]:0<=i<4; Stream[j]:0<=j<{} }}
             order={{ Producer[i]->Consumer[i]; \
                     Producer[i]->Stream[j]:{block}; Stream[j]->Consumer[i]:{block} }}
             near={{ Producer[i]~Stream[j]:{block}; Stream[{width}*i+{}]~Consumer[i] }}",
            4 * width,
            width - 1
        )
        .parse()?;
        let limited = AffineOptions { budget: 2, ..AffineOptions::default() };
        let short = Request::new(Some(1_000), None);
        assert!(matches!(short.run(|| pluto(&problem, &limited)), Err(Error::Limit(_))));
        assert!(short.count(Work::AffineNode) <= limited.budget);

        let request = Request::new(Some(1_000), None);
        let schedule = request.run(|| pluto(&problem, &AffineOptions::default()))?;
        assert_eq!(rows_of(&schedule).len(), 1);
        let required = problem.channel(Kind::Before);
        assert!(schedule.guarantees(&required)?);
        let plan = schedule.instantiate(&Values::new(), 512)?;
        assert!(plan.guarantees(&required)?);
        // The stream needs one distinct tick per element of the block.
        assert_eq!(plan.observations()[&nm("near")].gap, width - 1);
    }
    Ok(())
}

#[test]
fn disconnected_strides_share_one_budget_and_global_ties() -> Result<()> {
    for pairs in [2, 4, 6] {
        let domain = copies(0..pairs, "A#[t]:0<=t<N; B#[t]:0<=t<N");
        let order = copies(0..pairs, "A#[t]->B#[3*t]");
        let near = order.replace("->", "~");
        let p: Problem =
            format!("domain=[N]->{{{domain}}}\norder={{{order}}}\nnear={{{near}}}").parse()?;
        let goals = Goals::new().tie_break(["A1", "A0"]);
        let opts = AffineOptions { goals, ..AffineOptions::default() };
        let request = Request::new(Some(100 * pairs), None);
        let s = request.run(|| pluto(&p, &opts))?;
        assert!(s.guarantees(&p.channel(Kind::Before))?);
        let rank = |name| s.notes().order.iter().position(|&x| x == nm(name)).unwrap();
        assert!(rank("A1") < rank("A0"));
        let plan = s.instantiate(&Values::from([("N".into(), 12.into())]), 256)?;
        assert_eq!(plan.observations()[&nm("near")].gap, 0);

        let budget = request.count(Work::AffineNode);
        pluto(&p, &AffineOptions { budget, ..opts.clone() })?;
        let short = AffineOptions { budget: budget - 1, ..opts };
        assert!(matches!(pluto(&p, &short), Err(Error::Limit(_))));
    }
    Ok(())
}

#[test]
fn disconnected_groups_keep_the_shared_distance_bound() -> Result<()> {
    let p: Problem = "domain={A[i]:0<=i<=1; B[i]:0<=i<=3; C[i]:0<=i<=3}
        data={A[i]->B[3*i]; C[i]->C[i+1]}
        near={A[i]~B[3*i]; C[i]~C[i+2]}"
        .parse()?;
    // The recurrence already costs two ticks. The strided pair can use
    // that slack to minimize its slopes instead of matching exactly.
    let s = pluto(&p, &AffineOptions::default())?;
    let joint = pluto(&p, &AffineOptions { fusion: Fusion::Joint, ..AffineOptions::default() })?;
    assert_eq!(s.rows(), joint.rows());
    assert_eq!(rows_of(&s)[0][&nm("A")].coefficients, [1]);
    assert_eq!(s.instantiate(&Values::new(), 16)?.observations()[&nm("near")].gap, 2);
    Ok(())
}

#[test]
fn independent_groups_keep_the_full_band_height() -> Result<()> {
    let p: Problem = "domain={A[i]:0<=i<4; B[i,j]:0<=i<4 and 0<=j<4}
        data={A[i]->A[i+1]; B[i,j]->B[i,j+1]}
        near={A[i]~A[i+1]}"
        .parse()?;
    let s = solve(&p, &AffineOptions::default())?;
    assert_eq!(rows_of(&s)[0][&nm("A")].coefficients, [0]);
    assert_eq!(rows_of(&s)[1][&nm("A")].coefficients, [1]);
    Ok(())
}

#[test]
fn bounded_window_fits_the_inner_row_under_a_work_limit() -> Result<()> {
    let p: Problem = "domain=[N]->{A[i]:0<=i<=4 and 1<=N<=6; B[i]:0<=i<=5 and 1<=N<=6; \
        C[i]:2<=i<=5 and 1<=N<=6; D[i]:2<=i<=5 and 1<=N<=6; \
        E[i]:0<=i<=5 and 1<=N<=6; F[k,i]:0<=k<=2 and 2<=i<=5 and 1<=N<=6}
        data={D[i]->B[j]:i-2<=j<=i; D[i]->C[i]; D[i]->E[j]:i<j; \
        E[i]->D[j]:i<=j<=i+2; F[k,i]->C[i]; E[i]->A[i]; E[i]->A[i-1]; \
        E[i]->B[i]; D[i]->F[k,i]; E[i]->F[k,i+2]; E[i]->E[i+1]}
        near={D[5]~B[j]:3<=j<=5; D[i]~B[i-2]; E[i]~D[i]; \
        F[2,i]~C[i]; E[i]~A[i-1]; E[i]~E[i+1]}"
        .parse()?;
    let request = Request::new(Some(2_000), None).with_workspace_limit(1 << 20);
    let s = request.run(|| pluto(&p, &AffineOptions::default()))?;
    assert!(s.guarantees(&p.channel(Kind::Before))?);
    assert_eq!(rows_of(&s).len(), 2);
    let plan = s.instantiate(&Values::from([("N".into(), 6.into())]), 128)?;
    assert_eq!(plan.observations()[&nm("near")].gap, 0);
    Ok(())
}

#[test]
fn varying_loop_bounds_keep_the_recurrence_in_the_search() -> Result<()> {
    let p: Problem = "domain=[T]->{A[t]:0<=t<T; B[t]:0<=t<T; C[t]:0<=t<T; D[t]:0<=t<T; \
        E[t]:0<=t<T; F[t]:0<=t<T; G[t]:0<=t<T; H[t]:0<=t<T}
        data={A[t]->B[t]; B[t]->C[t]; C[t]->D[t]; D[t]->E[t]; \
        E[t]->F[t]; F[t]->G[t]; G[t]->H[t]; H[t]->A[t+1]}
        near={A[t]~H[t-3]}"
        .parse()?;
    // At T = 1 both the recurrence and the proximity rule disappear.
    let s = Request::new(Some(400), None).run(|| pluto(&p, &AffineOptions::default()))?;
    assert!(s.guarantees(&p.channel(Kind::Before))?);
    Ok(())
}

#[test]
fn parameter_slices_preserve_every_conditional_edge() -> Result<()> {
    let p: Problem = "domain=[N]->{A[i]:0<=i<=5 and 1<=N<=2; B[i]:0<=i<=5 and 1<=N<=2}
        data=[N]->{A[i]->A[i+1]; B[i]->B[i+1]; A[i]->B[i-1]:N=1; A[i]->B[i-2]:N=2}
        near=[N]->{A[i]~B[i-1]:N=1; A[i]~B[i-2]:N=2}"
        .parse()?;
    // No single binding retains both shifts. The clock must depend on N.
    let opts = AffineOptions { max_offset: 0, ..AffineOptions::default() };
    let s = solve(&p, &opts)?;
    for n in [1, 2] {
        let plan = s.instantiate(&Values::from([("N".into(), n.into())]), 32)?;
        assert_eq!(plan.observations()[&nm("near")].gap, 0);
    }
    Ok(())
}

#[test]
fn negative_projected_offsets_retry_with_the_remaining_budget() -> Result<()> {
    let p: Problem = "domain=[N]->{A[i]:0<=i<=5 and 1<=N<=6; B[i]:0<=i<=5 and 1<=N<=6; \
        C[i]:0<=i<=5 and 1<=N<=6}
        data={A[i]->A[i+1]; B[i]->B[i+1]; C[i]->C[i+1]; A[2*i+1]->B[i]; A[2*i+1]->C[i]}
        near={A[2*i+1]~B[i]; A[2*i+1]~C[i]}"
        .parse()?;
    // Signed offsets (-1, 0, 0) minimize the projection but cannot be returned.
    let request = Request::new(None, None);
    let s = request.run(|| pluto(&p, &AffineOptions::default()))?;
    let row = &rows_of(&s)[0];
    assert_eq!(["A", "B", "C"].map(|name| row[&nm(name)].offset), [0, 1, 1]);
    assert!(s.guarantees(&p.channel(Kind::Before))?);
    let budget = request.count(Work::AffineNode);
    let opts = AffineOptions { budget, ..AffineOptions::default() };
    assert_eq!(s.rows(), pluto(&p, &opts)?.rows());
    let short = AffineOptions { budget: budget - 1, ..opts };
    assert!(matches!(pluto(&p, &short), Err(Error::Limit(_))));
    Ok(())
}

#[test]
fn parameter_slices_refine_fractional_vertices_and_respect_caps() -> Result<()> {
    let p: Problem = "domain=[N]->{A[i]:0<=i<=5 and -6<=N<=-1; B[i]:0<=i<=5 and -6<=N<=-1}
        data={A[i]->A[i+1]; B[i]->B[i+1]; A[2*i]->B[i]}
        near={A[2*i]~B[i]}"
        .parse()?;
    // The projected segment ends at i = 5/2. Its last integer point is i = 2.
    for (cap, gap) in [(2, 0), (1, 2)] {
        let opts = AffineOptions { max_coefficient: Some(cap), ..AffineOptions::default() };
        let s = solve(&p, &opts)?;
        assert_eq!(rows_of(&s)[0][&nm("B")].coefficients, [i64::from(cap)]);
        let plan = s.instantiate(&Values::from([("N".into(), (-1).into())]), 16)?;
        assert_eq!(plan.observations()[&nm("near")].gap, gap);
    }
    Ok(())
}

#[test]
fn overlapping_windows_fit_offsets_with_bounded_work() -> Result<()> {
    let text = "domain={Input[t]:0<=t<8; Output[i]:0<=i<5; \
        Project[i,j]:0<=i<5 and 0<=j<4; Reduce[i,j]:0<=i<5 and 0<=j<4; \
        Window[i,j]:0<=i<5 and 0<=j<4}
        data={Input[i+j]->Window[i,j]; Project[i,j]->Reduce[i,j]; \
              Reduce[i,3]->Output[i]; Reduce[i,j]->Reduce[i,j+1]; Window[i,j]->Project[i,j]}
        near={Input[i+j]~Window[i,j]; Project[i,j]~Reduce[i,j]; \
              Reduce[i,3]~Output[i]; Reduce[i,j]~Reduce[i,j+1]; Window[i,j]~Project[i,j]}";
    // Put the projection on either side of the reduction in statement order.
    for name in ["Project", "Transform"] {
        let problem: Problem = text.replace("Project", name).parse()?;
        let goals = Goals::new().tie_break(["Input", name, "Window", "Reduce", "Output"]);
        let opts = AffineOptions { goals, ..AffineOptions::default() };
        let request = Request::new(Some(1_600), None).with_workspace_limit(1 << 20);
        let schedule = request.run(|| pluto(&problem, &opts))?;
        assert_eq!(rows_of(&schedule).len(), 2);
        let required = problem.channel(Kind::Before);
        assert!(schedule.guarantees(&required)?);
        let plan = schedule.instantiate(&Values::new(), 512)?;
        assert!(plan.guarantees(&required)?);
        assert_eq!(plan.observations()[&nm("near")].gap, 1);
    }
    Ok(())
}

#[test]
fn parametric_windows_pay_for_every_required_direction() -> Result<()> {
    let problem: Problem = "domain=[N]->{A[i]:0<=i<=4 and 1<=N<=6; D[i]:2<=i<=5 and 1<=N<=6; \
        E[i]:0<=i<=5 and 1<=N<=6; F[k,i]:0<=k<=2 and 2<=i<=5 and 1<=N<=6}
        data={E[i]->A[i-1]; E[i]->F[k,i+2]}
        near={E[i]~A[i-1]; E[i]~D[i]; E[i]~E[i+1]}"
        .parse()?;
    let goals = Goals::new().tie_break(["A", "E", "D", "F"]);
    let opts = AffineOptions { goals, ..AffineOptions::default() };
    let schedule = Request::new(Some(2_000), None).run(|| pluto(&problem, &opts))?;
    assert_eq!(rows_of(&schedule).len(), 2);
    let required = problem.channel(Kind::Before);
    assert!(schedule.guarantees(&required)?);
    for n in 1..=6 {
        let plan = schedule.instantiate(&Values::from([("N".into(), n.into())]), 128)?;
        assert!(plan.guarantees(&required)?);
        assert_eq!(plan.observations()[&nm("near")].gap, 0);
    }
    Ok(())
}

#[test]
fn offset_limit_applies_to_either_end_of_a_shift() -> Result<()> {
    for (early, late) in [("A", "B"), ("B", "A")] {
        let problem: Problem = format!(
            "domain={{A[i]:0<=i<5; B[i]:0<=i<5}}
             order={{A[i]->A[i+1]; B[i]->B[i+1]}}
             near={{{early}[3]~{late}[0]; {early}[4]~{late}[0]}}"
        )
        .parse()?;
        let opts =
            AffineOptions { fusion: Fusion::Joint, max_offset: 2, ..AffineOptions::default() };
        let schedule = solve(&problem, &opts)?;
        let row = &rows_of(&schedule)[0];
        assert_eq!((row[&nm(early)].offset, row[&nm(late)].offset), (0, 2));
    }
    Ok(())
}

#[test]
fn skew_produces_two_independent_permutable_rows() -> Result<()> {
    let p: Problem = "domain=[N]->{S[i,j]:0<=i<N and 0<=j<N}
    stencil={S[i,j]->S[i,j+1]; S[i,j]->S[i+1,j-1]}
    reuse={S[i,j] ~ S[i,j+1]; S[i,j] ~ S[i+1,j-1]}"
        .parse()?;
    let s = pluto(&p, &AffineOptions::default())?;
    assert_eq!(starts_of(&s), [0]);
    assert_eq!(rows_of(&s)[0][&nm("S")].coefficients, [1, 0]);
    assert_eq!(rows_of(&s)[1][&nm("S")].coefficients, [1, 1]);
    let required = p.channel(Kind::Before);
    assert!(s.guarantees(&required)?);
    assert!(!s.guarantees(&required.reverse())?);
    assert!(s.instantiate(&Values::from([("N".into(), 6.into())]), 256)?.guarantees(&required)?);
    Ok(())
}

#[test]
fn crossing_a_band_restricts_only_the_residual_pairs() -> Result<()> {
    let p: Problem = "domain=[N]->{ S[i,j]:0<=i<N and 0<=j<N }
    inner={S[i,j]->S[i,j+1]}
    outer={S[i,j]->S[i+1,k]}"
        .parse()?;
    let s = solve(&p, &AffineOptions::default())?;
    assert_eq!(starts_of(&s), [0, 1]);
    assert!(s.guarantees(&"{S[0,0]->S[-1,0]}".parse()?).is_err());
    Ok(())
}

#[test]
fn budget_and_incompatible_dependences_are_distinct() -> Result<()> {
    let problem: Problem = "domain={ S[t]:0<=t<=4 }
    reverse={S[t]->S[t-1]}"
        .parse()?;
    assert!(matches!(
        pluto(&problem, &AffineOptions { budget: 1, ..AffineOptions::default() }),
        Err(Error::Limit(_))
    ));
    let schedule = pluto(&problem, &AffineOptions::default())?;
    assert_eq!(rows_of(&schedule)[0][&nm("S")].coefficients, [-1]);
    let cycle: Problem = "domain={ X[]; Y[] }
    edges={X[]->Y[]; Y[]->X[]}"
        .parse()?;
    assert!(matches!(pluto(&cycle, &AffineOptions::default()), Err(Error::Stalled)));
    let linearize = || cycle.linearize(&Values::new(), 8);
    let (result, report) = Explanation::run(&Request::default(), linearize);
    assert!(matches!(result, Err(Error::Cycle(_))));
    assert_eq!(report.outcome, "cycle");
    assert!(report.attempts.is_empty());
    Ok(())
}

#[test]
fn shared_distance_bound_can_grow_with_a_parameter() -> Result<()> {
    let p: Problem = "domain=[N]->{ S[i,j] : 0<=i<2*N and 0<=j<N }
    positive={ S[i,j]->S[i+1,j]; S[i,j]->S[i,j+1] }
    origin={ S[0,0] ~ S[i,j] }"
        .parse()?;
    let s = pluto(&p, &AffineOptions::default())?;
    // The j distance is bounded by N. The i distance needs 2N.
    assert_eq!(rows_of(&s)[0][&nm("S")].coefficients, [0, 1]);
    Ok(())
}

#[test]
fn coincidence_is_tried_before_locality_and_relaxed_for_validity() -> Result<()> {
    let p: Problem = "domain={A[i]:0<=i<4; B[0]}
    chain={A[i]->A[i+1]}
    align={A[1] ~! B[0]}
    near={A[3] ~ B[0]}"
        .parse()?;
    let checked = pluto(&p, &AffineOptions::default())?.instantiate(&Values::new(), 32)?;
    assert_eq!(checked.observations()[&nm("align")].gap, 0);
    assert_eq!(checked.observations()[&nm("near")].gap, 2);
    let pipeline: Problem = include_str!("../examples/pipeline.poly").parse()?;
    let schedule = pluto(&pipeline, &AffineOptions::default())?;
    let checked = schedule.instantiate(&Values::new(), 32)?;
    assert_eq!(checked.observations()[&nm("pair")].gap, 0);
    assert!(checked.guarantees(&pipeline.channel(Kind::Before))?);
    let conflict: Problem = "domain={A[i]:0<=i<4}
    chain={A[i]->A[i+1]}
    align={A[0] ~! A[3]}"
        .parse()?;
    let checked = pluto(&conflict, &AffineOptions::default())?.instantiate(&Values::new(), 32)?;
    assert_eq!(checked.observations()[&nm("align")].gap, 3);
    Ok(())
}

#[test]
fn arbitrary_stride_requires_no_direction_enumeration() -> Result<()> {
    for stride in [3, 17, 1009] {
        let p: Problem = format!(
            "domain=[N]->{{A[i]:0<=i<N;B[j]:0<=j<{stride}*N}}
            order={{A[i]->B[{stride}*i];B[{stride}*i]->A[i+1];B[j]->B[j+1]}}
            near={{A[i]~B[{stride}*i]}}"
        )
        .parse()?;
        let s = solve(&p, &AffineOptions::default())?;
        assert_eq!(rows_of(&s)[0][&nm("A")].coefficients, [stride]);
        assert_eq!(rows_of(&s)[0][&nm("B")].coefficients, [1]);
    }
    Ok(())
}

#[test]
fn feautrier_carries_whole_relations_then_orders_ties() -> Result<()> {
    let p: Problem = "domain=[N]->{S[i,j]:0<=i<N and 0<=j<N}
        outer={S[i,j]->S[i+1,k]}
        inner={S[i,j]->S[i,j+1]}"
        .parse()?;
    let s = feautrier(&p, &AffineOptions::default())?;
    assert_eq!(rows_of(&s).len(), 2);
    assert!(s.guarantees(&p.channel(Kind::Before))?);
    s.instantiate(&Values::from([("N".into(), 4.into())]), 256)?;
    Ok(())
}

#[test]
fn parameter_offsets_align_shifted_domains_for_every_length() -> Result<()> {
    let p: Problem = "domain=[N]->{A[i]:0<=i<N; B[j]:N<=j<2*N}
    order=[N]->{A[i]->B[i+N]; B[j]->A[j-N+1]; B[j]->B[j+1]}
    reuse=[N]->{A[i]~B[i+N]}"
        .parse()?;
    let s = pluto(&p, &AffineOptions::default())?;
    for n in [1, 5, 13] {
        let params = Values::from([("N".into(), n.into())]);
        assert_eq!(s.instantiate(&params, 64)?.observations()[&nm("reuse")].gap, 0);
    }
    Ok(())
}

#[test]
fn components_can_distribute_then_carry_with_different_axis_numbers() -> Result<()> {
    let p: Problem = format!(
        "domain={{A[i,j]:0<=i<4 and 0<=j<4;B[j]:0<=j<4;{}}}
        links={{A[i,j]->B[j];B[j]->A[k,j+1];{}}}",
        copies(0..32, "C#[]"),
        copies(0..32, "C#[]->A[0,0]")
    )
    .parse()?;
    solve(&p, &AffineOptions::default())?.instantiate(&Values::new(), 256)?;
    Ok(())
}

#[test]
fn aligned_recurrence_survives_disconnected_statements() -> Result<()> {
    let source = include_str!("data/aligned_recurrence.poly");
    for extra in ["", "; X[]", "; X[t]:0<=t<3", "; X[]; Y[]"] {
        let mut text = source.replacen("Z[1,0,1,1]", &format!("Z[1,0,1,1]{extra}"), 1);
        if extra.contains("Y[]") {
            text.push_str("separate = { X[] -> Y[] }\n");
        }
        let problem: Problem = text.parse()?;
        let required = problem.channel(Kind::Before);
        let schedule = pluto(&problem, &AffineOptions::default())?;
        assert!(schedule.guarantees(&required)?);
        assert!(schedule.instantiate(&Values::new(), 256)?.guarantees(&required)?);
    }
    Ok(())
}

#[test]
fn an_aligned_final_consumer_does_not_batch_the_pipeline() -> Result<()> {
    let extra = padding(40);
    for end in ["End[]", "End[0]", "Z[0]"] {
        let p: Problem = format!(
            "domain={{A[i]:0<=i<8; B[i]:0<=i<8; {end}{extra}}}
             data={{A[i]->B[i]; B[i]->{end}}}
             near={{A[i]~B[i]}}
             align={{A[i]~!B[i]; B[i]~!{end}}}"
        )
        .parse()?;
        let s = solve(&p, &AffineOptions::default())?;
        let next: Relation = "{B[i]->A[i+1]}".parse()?;
        assert!(s.guarantees(&next.restrict(p.domain(), p.domain())?)?, "{end}");
    }
    Ok(())
}

#[test]
fn alignment_groups_respect_intervening_hard_dependences() -> Result<()> {
    let extra = padding(32);
    let p: Problem = format!(
        "domain={{A[];B[];C[]{extra}}}
    chain={{A[]->C[];C[]->B[]}}
    pair={{A[]~!B[]}}"
    )
    .parse()?;
    let checked = pluto(&p, &AffineOptions::default())?.instantiate(&Values::new(), 64)?;
    assert_eq!(checked.observations()[&nm("pair")].gap, 0);
    assert!(checked.guarantees(&p.channel(Kind::Before))?);
    Ok(())
}

#[test]
fn releases_follow_both_readers_before_the_next_iteration() -> Result<()> {
    let source = include_str!("data/cleanup.poly");
    let order = source.lines().next().unwrap().strip_prefix("# tie_break = ").unwrap();
    let opts = AffineOptions {
        goals: Goals::new().tie_break(order.split_whitespace()),
        ..Default::default()
    };
    for n in [4, 32] {
        let p: Problem = source.replace("i<4", &format!("i<{n}")).parse()?;
        let req = Request::new(None, None);
        let s = req.run(|| pluto(&p, &opts))?;
        let next: Relation = "{ F0[i]->P0[i+1]; F1[i]->P1[i+1]; F2[i]->P2[i+1] }".parse()?;
        assert!(s.guarantees(&next.restrict(p.domain(), p.domain())?)?);
        assert!(s.guarantees(&p.channel(Kind::Before))?);
        let limit = req.total();
        Request::new(Some(limit), None).run(|| pluto(&p, &opts))?;
        let short = Request::new(Some(limit - 1), None);
        assert!(matches!(short.run(|| pluto(&p, &opts)), Err(Error::Limit(_))));
    }
    Ok(())
}

#[test]
fn groups_can_share_an_outer_loop_on_different_axes() -> Result<()> {
    let extra = padding(40);
    let p: Problem = format!(
        "domain={{A[i,j]:0<=i<4 and 0<=j<8; B[j,i]:0<=i<4 and 0<=j<8; End[];\
                  C[i,j]:0<=i<4 and 0<=j<8; D[i,j]:0<=i<4 and 0<=j<8{extra}}}
         data={{A[i,j]->B[j,i]; B[7,3]->End[]; B[j,i]->C[i,j]; C[i,j]->D[i,j]}}
         near={{A[i,j]~B[j,i]; B[j,i]~C[i,j]; C[i,j]~D[i,j]}}
         align={{A[i,j]~!B[j,i]; B[7,3]~!End[]; C[i,j]~!D[i,j]}}"
    )
    .parse()?;
    let next = "{ D[i,j]->A[i+1,0] : 0<=i<3 and 0<=j<8 }".parse()?;
    let req = Request::new(None, None);
    let s = req.run(|| pluto(&p, &AffineOptions::default()))?;
    assert!(s.guarantees(&p.channel(Kind::Before))?);
    assert!(s.guarantees(&next)?);
    let separate = AffineOptions { fusion: Fusion::Separate, ..Default::default() };
    assert!(!pluto(&p, &separate)?.guarantees(&next)?);
    let short = Request::new(Some(req.total() - 1), None);
    assert!(matches!(short.run(|| pluto(&p, &AffineOptions::default())), Err(Error::Limit(_))));
    Ok(())
}

#[test]
fn terminal_consumers_follow_nested_loops_after_earlier_readers() -> Result<()> {
    let extra = padding(40);
    for (reader, fused) in [("B[i,j]->F[i,j]", true), ("B[i,j]->F[i,k]", false)] {
        let p: Problem = format!(
            "domain={{Early[]; A[i,j]:0<=i<4 and 0<=j<8; B[i,j]:0<=i<4 and 0<=j<8;\
                      End[]; F[i,j]:0<=i<4 and 0<=j<8{extra}}}
             data={{Early[]->A[i,j]; Early[]->F[i,j]; A[i,j]->B[i,j]; B[i,j]->End[]; {reader}}}
             near={{Early[]~F[i,j]; A[i,j]~B[i,j]; B[i,j]~F[i,j]}}
             align={{A[i,j]~!B[i,j]; B[i,j]~!End[]}}"
        )
        .parse()?;
        let s = solve(&p, &AffineOptions::default())?;
        let next = "{ F[i,j]->A[i,j+1] : 0<=i<4 and 0<=j<7 }".parse()?;
        assert_eq!(s.guarantees(&next)?, fused);
    }
    Ok(())
}

#[test]
fn a_large_recurrence_can_share_a_loop_with_its_consumer() -> Result<()> {
    let p: Problem = format!(
        "domain={{Start[]; F[i]:0<=i<4; {}}}
        order={{Start[]->S0[0]; S64[i]->S0[i+1]; S64[i]->F[i]; {}}}
        near={{S64[i]~F[i]}}",
        copies(0..65, "S#[i]:0<=i<4"),
        copies(0..64, "S#[i]->S@[i]")
    )
    .parse()?;
    let next = "{ F[i]->S0[i+1]:0<=i<3 }".parse()?;
    let s = pluto(&p, &AffineOptions::default())?;
    assert!(s.guarantees(&next)?);
    let separate = AffineOptions { fusion: Fusion::Separate, ..Default::default() };
    assert!(!pluto(&p, &separate)?.guarantees(&next)?);
    Ok(())
}

#[test]
fn loop_fusion_respects_a_final_reader() -> Result<()> {
    let extra = padding(40);
    let p: Problem = format!(
        "domain={{ P[i]:0<=i<8; R[i]:0<=i<8; F[i]:0<=i<8; Last[]{extra} }}
         order={{ P[i]->R[i]; R[i]->F[i]; R[i]->Last[]; Last[]->F[i] }}
         near={{ R[i]~F[i] }}"
    )
    .parse()?;
    assert!(solve(&p, &AffineOptions::default())?.guarantees(&"{ R[7]->F[0] }".parse()?)?);
    Ok(())
}

#[test]
fn distribution_keeps_independent_chains_close() -> Result<()> {
    let p: Problem = format!(
        "domain={{{};A[];B[]}}
        chain={{{};A[]->B[]}}
        reuse={{A[]~S17[];B[]~S18[]}}",
        copies(0..36, "S#[]"),
        copies(0..35, "S#[]->S@[]")
    )
    .parse()?;
    let plan = pluto(&p, &AffineOptions::default())?.instantiate(&Values::new(), 64)?;
    assert_eq!(plan.observations()[&nm("reuse")].gap, 0);
    Ok(())
}

#[test]
fn fusion_can_cross_an_unrelated_sibling_but_not_a_predecessor() -> Result<()> {
    let extra = padding(44);
    for (link, gap) in [("", 0), (";B[]->C[]", 2)] {
        let p: Problem = format!(
            "domain={{A[];B[];C[]{extra}}}
            chain={{A[]->B[];A[]->C[]{link}}}
            reuse={{A[]~C[]}}"
        )
        .parse()?;
        let plan = pluto(&p, &AffineOptions::default())?.instantiate(&Values::new(), 64)?;
        assert!(plan.guarantees(&p.channel(Kind::Before))?);
        assert_eq!(plan.observations()[&nm("reuse")].gap, gap);
    }
    Ok(())
}

#[test]
fn spare_slack_closes_an_interior_gap_at_fixed_radius() -> Result<()> {
    let extra = padding(32);
    let p: Problem = format!(
        "domain={{A[];B[];C[];D[];E[];X[];Y[];Z[];W[]{extra}}}
        chain={{A[]->B[];B[]->C[];C[]->D[];D[]->E[]}}
        tied={{X[]~!Y[];X[]~!Z[];X[]~!W[]}}
        span={{A[]~E[]}}
        middle={{X[]~C[]}}"
    )
    .parse()?;
    let plan = pluto(&p, &AffineOptions::default())?.instantiate(&Values::new(), 64)?;
    assert_eq!(plan.observations()[&nm("span")].gap, 4);
    assert_eq!(plan.observations()[&nm("middle")].gap, 0);
    assert_eq!(plan.observations()[&nm("tied")].gap, 0);
    Ok(())
}

#[test]
fn all_solvers_price_named_rules_and_preserve_required_order() -> Result<()> {
    let p: Problem = "domain={A[i]:0<=i<=3;B[0]}
        chain={A[i]->A[i+1]}
        early={A[0]~B[0]}
        late={A[3]~B[0]}
        align={A[0]~!B[0]}"
        .parse()?;
    for (goals, expected) in [
        (Goals::new().tier([("early", 3), ("late", 1)]), 0),
        (Goals::new().tier([("early", 1), ("late", 3)]), 3),
        (Goals::new().tier([("early", 1)]).tier([("late", u32::MAX)]), 0),
        (Goals::new().tier([("late", 1), ("align", 2)]), 3),
        (Goals::new().tier([("late", 1), ("align", 4)]), 0),
    ] {
        let clock = shared(&p, goals.clone())?;
        let opts = AffineOptions { goals, ..Default::default() };
        for schedule in [clock, pluto(&p, &opts)?, feautrier(&p, &opts)?] {
            let checked = schedule.instantiate(&Values::new(), 16)?;
            assert_eq!(checked.observations()[&nm("early")].gap, expected, "{opts:?}");
            assert!(checked.guarantees(&p.channel(Kind::Before))?);
        }
    }
    Ok(())
}

#[test]
fn goals_validate_before_shortcuts() -> Result<()> {
    let p: Problem = "domain={A[i]}
        chain={A[i]->A[i+1]}
        reuse={A[i]~A[i]}"
        .parse()?;
    for goals in [
        Goals::new().tier([("reuse", 1)]).tier([("reuse", 1)]),
        Goals::new().tier([("missing", 1)]),
        Goals::new().tier([("chain", 1)]),
        Goals::new().tier([("reuse", 0)]),
        Goals::new().tier(Vec::<(Name, u32)>::new()),
    ] {
        let opts = AffineOptions { goals: goals.clone(), ..Default::default() };
        assert!(matches!(pluto(&p, &opts), Err(Error::Invalid(_))));
        assert!(matches!(feautrier(&p, &opts), Err(Error::Invalid(_))));
        assert!(matches!(shared(&p, goals), Err(Error::Invalid(_))));
    }
    Ok(())
}

#[test]
fn affine_caps_apply_to_each_coefficient_and_to_shortcuts() -> Result<()> {
    let p: Problem = "domain=[N]->{A[i]:0<=i<N; B[j]:0<=j<3*N}
        chain={A[i]->B[3*i]; B[3*i]->A[i+1]; B[j]->B[j+1]}
        reuse={A[i]~B[3*i]}"
        .parse()?;
    let opts = AffineOptions { max_coefficient: Some(2), ..Default::default() };
    assert!(matches!(pluto(&p, &opts), Err(Error::Stalled)));
    let unit: Problem = "domain={A[i]}\nchain={A[i]->A[i+1]}".parse()?;
    let opts = AffineOptions { max_coefficient: Some(0), ..opts };
    assert!(matches!(pluto(&unit, &opts), Err(Error::Stalled)));
    let shifted: Problem = "domain=[N]->{A[i]:0<=i<N; B[j]:N<=j<2*N}
        order=[N]->{A[i]->B[i+N];B[j]->B[j+1]}
        reuse=[N]->{A[i]~B[i+N]}"
        .parse()?;
    let opts = AffineOptions { goals: Goals::new().tier([("reuse", 1)]), ..Default::default() };
    assert!(rows_of(&pluto(&shifted, &opts)?)[0].values().any(|h| !h.parameters.is_empty()));
    let constant = solve(&shifted, &AffineOptions { parametric: false, ..opts })?;
    assert!(rows_of(&constant)[0].values().all(|h| h.parameters.is_empty()));
    Ok(())
}

#[test]
fn unsatisfiable_proximity_does_not_hide_lower_tiers() -> Result<()> {
    let p: Problem = "domain={A[i]:i>=0;B[0]}
        chain={A[i]->A[i+1]}
        far={A[i]~B[0]}
        reuse={A[3]~B[0]}"
        .parse()?;
    let opts = AffineOptions {
        goals: Goals::new().tier([("far", 1)]).tier([("reuse", 1)]),
        ..Default::default()
    };
    for s in [pluto(&p, &opts)?, feautrier(&p, &opts)?] {
        let first = &rows_of(&s)[0];
        assert_eq!(
            first[&nm("B")].offset,
            first[&nm("A")].offset + 3 * first[&nm("A")].coefficients[0]
        );
        assert!(s.guarantees(&p.channel(Kind::Before))?);
    }
    assert!(matches!(pluto(&p, &AffineOptions { budget: 1, ..opts }), Err(Error::Limit(_))));
    Ok(())
}

#[test]
fn one_rule_costs_once_across_tuple_spaces() -> Result<()> {
    let p: Problem = "domain={A[i]:0<=i<=3;B[0];C[0]}
        chain={A[i]->A[i+1]}
        tie={B[0]~!C[0]}
        early={A[0]~B[0]; A[0]~C[0]}
        late={A[3]~B[0]}"
        .parse()?;
    let opts = AffineOptions {
        goals: Goals::new().tier([("tie", 1)]).tier([("early", 2), ("late", 3)]),
        ..Default::default()
    };
    for s in [pluto(&p, &opts)?, feautrier(&p, &opts)?] {
        let checked = s.instantiate(&Values::new(), 32)?;
        assert_eq!(checked.observations()[&nm("late")].gap, 0);
        assert_eq!(checked.observations()[&nm("tie")].gap, 0);
    }
    Ok(())
}

#[test]
fn explicit_goals_do_not_silently_switch_to_unweighted_clustering() -> Result<()> {
    let p: Problem = format!(
        "domain={{A[i]:0<=i<4;B[0]{}}}
        chain={{A[i]->A[i+1]}}
        reuse={{A[3]~B[0]}}",
        padding(260)
    )
    .parse()?;
    let opts = AffineOptions { goals: Goals::new().tier([("reuse", 1)]), ..Default::default() };
    for s in [pluto(&p, &opts)?, feautrier(&p, &opts)?] {
        assert!(s.guarantees(&p.channel(Kind::Before))?);
        assert_eq!(s.instantiate(&Values::new(), 300)?.observations()[&nm("reuse")].gap, 0);
    }
    Ok(())
}

#[test]
fn weighted_spacing_prices_one_worst_gap_across_a_large_graph() -> Result<()> {
    // The two early pairs reach different statements. The first tier
    // keeps them together, so charging both gaps would reverse the winner.
    let fan = copies(0..260, "D[]->P#[]");
    let p: Problem = format!(
        "domain={{A[];B[];C[];D[];X[];Y[]{}}}
        chain={{A[]->B[];B[]->C[];C[]->D[];{fan}}}
        together={{X[]~!Y[]}}
        early={{A[]~X[];A[]~Y[]}}
        late={{D[]~X[]}}",
        padding(260)
    )
    .parse()?;
    for (goals, gap) in [
        (Goals::new().tier([("together", 1)]).tier([("early", 2), ("late", 3)]), 3),
        (Goals::new().tier([("together", 1)]).tier([("early", 4), ("late", 3)]), 0),
        (Goals::new().tier([("together", 1), ("early", 1)]).tier([("late", 99)]), 0),
    ] {
        let opts = AffineOptions { goals, ..Default::default() };
        for s in [pluto(&p, &opts)?, feautrier(&p, &opts)?] {
            let plan = s.instantiate(&Values::new(), 512)?;
            assert!(plan.guarantees(&p.channel(Kind::Before))?);
            assert_eq!(plan.observations()[&nm("together")].gap, 0);
            assert_eq!(plan.observations()[&nm("early")].gap, gap);
            assert_eq!(plan.observations()[&nm("late")].gap, 3 - gap);
        }
    }
    Ok(())
}

#[test]
fn disconnected_pairs_share_the_same_goal_ceiling() -> Result<()> {
    // A's chain already costs three, so moving Y to X[3] is free.
    let p: Problem = format!(
        "domain={{A[i]:0<=i<=3;X[i]:0<=i<=3;Y[0]{}}}
        chain={{A[i]->A[i+1];X[i]->X[i+1]}}
        early={{A[0]~A[3];X[0]~Y[0]}}
        late={{X[3]~Y[0]}}",
        padding(260)
    )
    .parse()?;
    let opts = AffineOptions {
        goals: Goals::new().tier([("early", 5), ("late", 1)]),
        ..Default::default()
    };
    for s in [pluto(&p, &opts)?, feautrier(&p, &opts)?] {
        assert_eq!(s.instantiate(&Values::new(), 300)?.observations()[&nm("late")].gap, 0);
    }
    Ok(())
}

#[test]
fn weighted_cycles_can_share_a_trailing_axis() -> Result<()> {
    let p: Problem = format!(
        "domain={{{}}}\nlinks={{{}}}\nreuse={{{}}}",
        copies(0..10, "A#[i,j];B#[j]"),
        copies(0..10, "A#[i,j]->B#[j];B#[j]->A#[i,j+1]"),
        copies(0..10, "A#[i,j]~B#[j]")
    )
    .parse()?;
    let opts = AffineOptions { goals: Goals::new().tier([("reuse", 1)]), ..Default::default() };
    for s in [pluto(&p, &opts)?, feautrier(&p, &opts)?] {
        assert!(s.guarantees(&p.channel(Kind::Before))?);
        let row = &rows_of(&s)[0];
        assert_eq!(row[&nm("A0")].coefficients, [0, 1]);
        assert_eq!(row[&nm("B0")].coefficients, [1]);
    }
    Ok(())
}

#[test]
fn weighted_axes_share_ranges_until_a_prefix_changes_the_pairs() -> Result<()> {
    const STATEMENTS: usize = 24;
    // The second distance is unbounded below until the first row fixes k=i.
    // Only reuse stays tied. The other preference skips zero within its range.
    let p: Problem = format!(
        "domain={{{}}}\nouter={{{}}}\ninner={{{}}}\nreuse={{{}}}\nskip={{{}}}",
        copies(0..STATEMENTS, "S#[i,j]"),
        copies(0..STATEMENTS, "S#[i,j]->S#[i-1,j]"),
        copies(0..STATEMENTS, "S#[i,j]->S#[k,j+1+k-i]:k<=i"),
        copies(0..STATEMENTS, "S#[i,j]~S#[i,j+1]"),
        copies(0..STATEMENTS, "S#[i,j]~S#[i-1,j];S#[i,j]~S#[i+1,j]"),
    )
    .parse()?;
    let opts = AffineOptions {
        goals: Goals::new().tier([("reuse", 1), ("skip", 1)]),
        ..Default::default()
    };
    for solve in [pluto, feautrier] {
        let request = Request::default();
        let schedule = request.run(|| solve(&p, &opts))?;
        assert!(schedule.guarantees(&p.channel(Kind::Before))?);
        assert_eq!(rows_of(&schedule)[0][&nm("S0")].coefficients, [-1, 0]);
        assert_eq!(rows_of(&schedule)[1][&nm("S0")].coefficients, [0, 1]);
        assert!(request.count(Work::Distance) < STATEMENTS);
    }
    Ok(())
}

#[test]
fn opposite_directions_share_one_distance_proof() -> Result<()> {
    let opts = AffineOptions { fusion: Fusion::Separate, ..Default::default() };
    let proofs = |next: &str| -> Result<usize> {
        let p: Problem = format!("domain={{S[i,j]}}\norder={{S[i,j]->S[{next},j]}}").parse()?;
        let request = Request::default();
        let schedule = request.run(|| pluto(&p, &opts))?;
        assert!(schedule.guarantees(&p.channel(Kind::Before))?);
        Ok(request.count(Work::Distance))
    };
    // A descending loop rules out the positive axis and the constant row first.
    // The range of the positive axis then also settles the negative one.
    assert!(proofs("i-1")? <= proofs("i+1")? + 1);
    Ok(())
}

#[test]
fn parallel_is_a_preference_with_a_separate_proof() -> Result<()> {
    let p: Problem = "domain={S[i,j]:0<=i<4 and 0<=j<4}
        serial={S[i,j]->S[i+1,j]}
        reuse={S[i,j]~S[i,j+1]}"
        .parse()?;
    let opts = AffineOptions {
        goals: Goals::new().parallel([("serial", 1)]).tier([("reuse", 100)]),
        ..Default::default()
    };
    let s = pluto(&p, &opts)?;
    assert!(s.is_parallel(0)?);
    assert!(s.carried_dependence(0)?.is_none());
    assert!(!s.is_parallel(1)?);
    assert!(matches!(s.is_parallel(2), Err(Error::Invalid(_))));
    assert!(!feautrier(&p, &opts)?.is_parallel(0)?);
    Ok(())
}

#[test]
fn carried_dependence_explains_the_first_advancing_row() -> Result<()> {
    let p: Problem = "domain=[N,P]->{S[i,j]:0<=i<N and 0<=j<2 and N=2}
        outer={S[0,0]->S[1,1]}
        inner={S[0,0]->S[0,1]}"
        .parse()?;
    let rows = vec![row("S", &[1, 0]), row("S", &[0, 1])];
    let ranks = BTreeMap::from([(nm("S"), 0)]);
    let schedule = Schedule::from_rows(p, &rows, &[0], &ranks)?;
    assert_eq!(schedule.carried_dependence(0)?.unwrap().rule, nm("outer"));
    let edge = schedule.carried_dependence(1)?.unwrap();
    assert_eq!(edge.rule, nm("inner"));
    assert_eq!(edge.before, Point::new("S", [0, 0]));
    assert_eq!(edge.after, Point::new("S", [0, 1]));
    assert_eq!(edge.parameters, Values::from([(nm("N"), 2.into()), (nm("P"), 0.into())]));
    assert!(matches!(schedule.carried_dependence(2), Err(Error::Invalid(_))));
    Ok(())
}

#[test]
fn lifetime_preserves_producer_order() -> Result<()> {
    let p: Problem = "domain={A[i]:0<=i<4;B[0]}
        chain={A[i]->A[i+1]}
        release={A[0]->B[0]}
        late={A[3]~B[0]}"
        .parse()?;
    let goals = Goals::new().lifetime([("release", 1)]).tier([("late", 20)]);
    let clock = shared(&p, goals.clone())?;
    let opts = AffineOptions { goals, ..Default::default() };
    for (s, gap) in [(clock, 3), (pluto(&p, &opts)?, 3), (feautrier(&p, &opts)?, 2)] {
        assert_eq!(s.instantiate(&Values::new(), 20)?.observations()[&nm("late")].gap, gap);
        assert!(s.instantiate(&Values::new(), 20)?.guarantees(&p.channel(Kind::Before))?);
    }
    Ok(())
}

#[test]
fn only_ready_statements_can_win_a_tie() -> Result<()> {
    let p: Problem = "domain={A[];B[];C[]}\nedge={A[]->C[]}".parse()?;
    let goals = Goals::new().tie_break(["C", "B"]);
    let clock = shared(&p, goals.clone())?;
    let opts = AffineOptions { goals, ..Default::default() };
    for s in [clock, pluto(&p, &opts)?, feautrier(&p, &opts)?] {
        assert!(s.instantiate(&Values::new(), 20)?.guarantees(&"{B[]->A[];A[]->C[]}".parse()?)?);
    }
    for goals in [
        Goals::new().tie_break(["X"]),
        Goals::new().tie_break(["B", "B"]),
        Goals::new().lifetime([("X", 1)]),
    ] {
        let opts = AffineOptions { goals, ..Default::default() };
        assert!(matches!(pluto(&p, &opts), Err(Error::Invalid(_))));
    }
    Ok(())
}

#[test]
fn auto_keeps_parallel_iterations_on_both_sides_of_a_barrier() -> Result<()> {
    let options = AffineOptions {
        goals: Goals::new().near("[N]->{A[i]->B[i]}".parse()?),
        ..Default::default()
    };
    let domain: icosa::Set = "[N]->{A[i]:0<=i<N; B[i]:0<=i<N}".parse()?;
    for (extra, barrier) in [("; A[i]->B[j]", true), ("", false), ("; A[i]->B[j]:N=2", false)] {
        let edges = format!("[N]->{{A[i]->B[i]{extra}}}").parse()?;
        let p = Problem::from_dependencies(domain.clone(), edges)?;
        let schedule = solve(&p, &options)?;
        if barrier {
            assert!(!schedule.is_parallel(0)?);
            assert!(schedule.is_parallel(1)?);
        } else {
            let joint = AffineOptions { fusion: Fusion::Joint, ..options.clone() };
            assert_eq!(schedule.map()?, solve(&p, &joint)?.map()?);
        }
    }
    Ok(())
}

#[test]
fn separation_adds_a_serial_row_between_components() -> Result<()> {
    let p: Problem = "domain={A[i];B[i]}\ndata={A[i]->B[i]}\nreuse={A[i]~B[i]}".parse()?;
    let goals = Goals::new().tier([("reuse", 1)]);
    let joint = AffineOptions { goals, fusion: Fusion::Joint, ..Default::default() };
    let fused = pluto(&p, &joint)?;
    assert!(fused.is_parallel(0)?);
    let split = AffineOptions { fusion: Fusion::Separate, ..joint };
    let separated = pluto(&p, &split)?;
    assert!(!separated.is_parallel(0)?);
    assert_eq!(starts_of(&separated), [0, 1]);
    Ok(())
}

#[test]
fn supplied_rows_are_checked_against_the_rules() -> Result<()> {
    let chain: Problem = "domain={ A[i] : 0<=i<4 }
    next={ A[i] -> A[i+1] }"
        .parse()?;
    let s = pluto(&chain, &AffineOptions::default())?;
    let ranks = BTreeMap::from([(nm("A"), 0)]);
    let checked = Schedule::from_rows(chain.clone(), &rows_of(&s), &starts_of(&s), &ranks)?;
    assert_eq!(checked.rows(), s.rows());
    let reversed = vec![row("A", &[-1])];
    assert!(matches!(
        Schedule::from_rows(chain, &reversed, &[0], &ranks),
        Err(Error::Violation(w)) if w.reason == icosa::schedule::OrderFailure::Reversed
    ));
    Ok(())
}

#[test]
fn an_empty_domain_rejects_a_rank_for_an_unknown_statement() -> Result<()> {
    let empty = Problem::new(icosa::Set::default(), [])?;
    let ranks = BTreeMap::from([(nm("A"), 0)]);
    assert!(matches!(Schedule::from_rows(empty, &[], &[], &ranks), Err(Error::Invalid(_))));
    Ok(())
}

#[test]
fn ranks_order_the_statements_on_equal_rows() -> Result<()> {
    let pair: Problem = "domain={ A[i] : 0<=i<4; B[i] : 0<=i<4 }
    next={ A[i] -> B[i] }"
        .parse()?;
    let supply = |rows: &[_], a, b| {
        let ranks = BTreeMap::from([(nm("A"), a), (nm("B"), b)]);
        Schedule::from_rows(pair.clone(), rows, &[0], &ranks)
    };
    assert!(matches!(supply(&[row("A", &[1])], 0, 1), Err(Error::Invalid(_))));
    // Ranks only need distinct values. They order the statements on equal rows.
    let mut both = row("A", &[1]);
    both.extend(row("B", &[1]));
    assert_eq!(supply(std::slice::from_ref(&both), 2, 7)?.notes().order, [nm("A"), nm("B")]);
    assert!(matches!(supply(std::slice::from_ref(&both), 7, 2), Err(Error::Violation { .. })));
    assert!(matches!(supply(&[both], 3, 3), Err(Error::Invalid(_))));
    Ok(())
}

// Check rows of one band on a 3 by 3 grid of S[i,j] against the given rules.
fn check_grid_rows(rules: &str, rows: &[[i64; 2]]) -> Result<()> {
    let problem: Problem = format!("domain={{S[i,j]:0<=i<3 and 0<=j<3}}\n{rules}").parse()?;
    let rows: Vec<_> = rows.iter().map(|coefficients| row("S", coefficients)).collect();
    Schedule::from_rows(problem, &rows, &[0], &BTreeMap::from([(nm("S"), 0)]))?;
    Ok(())
}

#[test]
fn rows_must_separate_required_instances_of_one_statement() -> Result<()> {
    let inner = "inner={S[i,j]->S[i,j+1]}";
    check_grid_rows(inner, &[[1, 0], [0, 1]])?;

    // Row i ties S[i,j] with S[i,j+1]. Instance coordinates are no evidence.
    let tie = check_grid_rows(inner, &[[1, 0]]).unwrap_err();
    assert_eq!(tie.name(), "unordered");
    let Error::Violation(pair) = tie else { unreachable!() };
    assert_eq!(pair.rule, Some(nm("inner")));
    assert_ne!(pair.before, pair.after);
    assert_eq!(pair.before.coordinates[0], pair.after.coordinates[0]);

    let reversal = check_grid_rows(inner, &[[1, 0], [0, -1]]).unwrap_err();
    assert_eq!(reversal.name(), "violation");

    // One rule leaves some pairs tied and reverses others. Report a reversed pair.
    let mixed = "mixed={S[i,j]->S[i,j+1]:i=0; S[i,j]->S[i-1,j]:i=1}";
    let Err(Error::Violation(pair)) = check_grid_rows(mixed, &[[1, 0]]) else {
        panic!("expected a violation");
    };
    assert_eq!(pair.reason, icosa::schedule::OrderFailure::Reversed);
    assert!(pair.before.coordinates[0] > pair.after.coordinates[0]);
    Ok(())
}

#[test]
fn strict_self_edges_are_violations_even_among_ties() {
    let again = "again={S[i,j]->S[i,k]:j<=k}";
    for rows in [&[[1, 0]][..], &[[1, 0], [0, 1]]] {
        let Err(Error::Violation(pair)) = check_grid_rows(again, rows) else {
            panic!("expected a violation");
        };
        assert_eq!(pair.reason, icosa::schedule::OrderFailure::Reversed);
        assert_eq!(pair.before, pair.after);
    }
}

#[test]
fn band_guarantees_use_rows_and_ranks_only() -> Result<()> {
    let p: Problem = "domain={S[i,j]:0<=i<3 and 0<=j<3}\nouter={S[i,j]->S[i+1,j]}".parse()?;
    let ranks = BTreeMap::from([(nm("S"), 0)]);
    let schedule = Schedule::from_rows(p, &[row("S", &[1, 0])], &[0], &ranks)?;
    assert!(schedule.guarantees(&"{S[0,0]->S[1,2]}".parse()?)?);
    for unproved in ["{S[0,0]->S[0,1]}", "{S[1,0]->S[0,0]}", "{S[0,0]->S[0,0]}"] {
        assert!(!schedule.guarantees(&unproved.parse()?)?);
    }
    // The serial schedule also orders tied instances by their coordinates.
    let serial = schedule.serial();
    assert!(serial.guarantees(&"{S[0,0]->S[0,1]}".parse()?)?);
    assert!(!serial.guarantees(&"{S[0,1]->S[0,0]}".parse()?)?);
    Ok(())
}

#[test]
fn pullback_checks_the_original_statements() -> Result<()> {
    let original: Problem = "domain={ A[i] : 0<=i<4; B[i] : 0<=i<4 }
    next={ A[i] -> B[i] }
    back={ B[i] -> A[i+1] }"
        .parse()?;
    let solved: Problem = "domain={ G[i] : 0<=i<4 }
    next={ G[i] -> G[i+1] }"
        .parse()?;
    let schedule = pluto(&solved, &AffineOptions::default())?;
    let contraction: Relation = "{ A[i] -> G[i]; B[i] -> G[i] }".parse()?;
    let pulled = schedule.pullback(original.clone(), &contraction, &[nm("A"), nm("B")])?;
    assert!(pulled.guarantees(&"{ A[i] -> B[i] : 0<=i<4 }".parse()?)?);
    assert!(matches!(
        schedule.pullback(original.clone(), &contraction, &[nm("B"), nm("A")]),
        Err(Error::Violation { .. })
    ));
    let halves: Relation = "{ A[i] -> G[j] : 2*j <= i <= 2*j+1; B[i] -> G[i] }".parse()?;
    assert!(matches!(
        schedule.pullback(original.clone(), &halves, &[nm("A"), nm("B")]),
        Err(Error::Unsupported(_))
    ));
    for partial in [
        "{ A[i] -> G[i] : i < 3; B[i] -> G[i] }",
        "{ A[i] -> G[i+4]; B[i] -> G[i] }",
        "{ A[i] -> G[i] }",
    ] {
        assert!(matches!(
            schedule.pullback(original.clone(), &partial.parse()?, &[nm("A"), nm("B")]),
            Err(Error::Invalid(_))
        ));
    }
    Ok(())
}

#[test]
fn a_supplied_order_breaks_the_ties_of_a_pullback() -> Result<()> {
    let group: Problem = "domain={ G[i] : 0<=i<4 }".parse()?;
    let free: Problem = "domain={ A[i] : 0<=i<4; B[i] : 0<=i<4 }".parse()?;
    let contraction = "{ A[i] -> G[i]; B[i] -> G[i] }".parse()?;
    let schedule = pluto(&group, &AffineOptions::default())?;
    let pulled = schedule.pullback(free, &contraction, &[nm("B"), nm("A")])?;
    assert_eq!(pulled.notes().order, [nm("B"), nm("A")]);
    assert!(pulled.guarantees(&"{ B[i] -> A[i] : 0<=i<4 }".parse()?)?);
    Ok(())
}

#[test]
fn a_component_mixes_statements_that_follow_and_skip_a_direction() -> Result<()> {
    // Reduced from a two-stage zero-bubble training pipeline: the (iteration, microbatch)
    // statements advance with the iteration, while one chain of per-iteration statements
    // must keep one time along that row. No shared direction orders the component.
    let problem: Problem = include_str!("data/mixed_direction.poly").parse()?;
    pluto(&problem, &AffineOptions::default())?;
    feautrier(&problem, &AffineOptions::default())?;
    Ok(())
}

#[test]
fn a_direction_follows_one_loop_across_axis_positions() -> Result<()> {
    let problem: Problem = include_str!("data/pipeline_window.poly").parse()?;
    solve(&problem, &AffineOptions::default())?;
    Ok(())
}

#[test]
fn guarded_links_reveal_a_loop_across_different_axis_positions() -> Result<()> {
    // Guards distinguish outer iterations of t. In the nested case, the
    // recurrences in K, L and M also distinguish steps of the inner loop j.
    for text in [
        include_str!("data/guarded_original.poly"),
        include_str!("data/guarded_shared.poly"),
        include_str!("data/guarded_nested.poly"),
    ] {
        let p: Problem = text.parse()?;
        let order = text.lines().next().unwrap().strip_prefix("# tie_break = ").unwrap();
        let opts = AffineOptions {
            goals: Goals::new().tie_break(order.split_whitespace()),
            ..Default::default()
        };
        let required = p.channel(Kind::Before);
        for s in [pluto(&p, &opts)?, feautrier(&p, &opts)?] {
            assert!(s.guarantees(&required)?);
            assert!(s.instantiate(&Values::new(), 256)?.guarantees(&required)?);
        }
    }
    Ok(())
}

#[test]
fn overlapping_ranges_expose_a_loop_when_the_widest_seed_is_fixed() -> Result<()> {
    // L sends iterations 0..3 to A at 1..4. The path through Z fixes t
    // at 0, so no loop motion is visible from Z's middle coordinate.
    let p: Problem = include_str!("data/overlapping_ranges.poly").parse()?;
    let required = p.channel(Kind::Before);
    for s in [pluto(&p, &AffineOptions::default())?, feautrier(&p, &AffineOptions::default())?] {
        assert!(s.guarantees(&required)?);
        assert!(s.instantiate(&Values::new(), 256)?.guarantees(&required)?);
    }
    Ok(())
}

#[test]
fn fused_scalar_groups_respect_hard_order_and_reject_cycles() -> Result<()> {
    let domain: icosa::Set = format!("{{P19[]{}}}", padding(19)).parse()?;
    let chain: Relation = format!("{{{}}}", copies(0..19, "P#[]->P@[]")).parse()?;
    let make = |required| {
        Problem::new(
            domain.clone(),
            [Rule::before("chain", required), Rule::near("reuse", chain.clone())],
        )
    };
    let opts = AffineOptions { goals: Goals::new().tie_break(["P19", "P0"]), ..Default::default() };
    let p = make(chain.clone())?;
    let s = pluto(&p, &opts)?;
    assert!(s.guarantees(&chain)?);
    let plan = s.instantiate(&Values::new(), 64)?;
    assert_eq!(plan.observations()[&nm("reuse")].gap, 0);
    let cycle = make(chain.union(&"{P19[]->P0[]}".parse()?))?;
    assert!(matches!(pluto(&cycle, &opts), Err(Error::Stalled)));
    assert!(matches!(cycle.linearize(&Values::new(), 64), Err(Error::Cycle(_))));
    Ok(())
}

#[test]
fn a_fixed_parameter_adds_no_search_work() -> Result<()> {
    let solve = |text: &str| -> Result<_> {
        let problem: Problem = text.parse()?;
        let request = Request::default();
        let schedule = request.run(|| pluto(&problem, &AffineOptions::default()))?;
        assert!(schedule.guarantees(&problem.channel(Kind::Before))?);
        Ok((rows_of(&schedule), request.count(Work::Pivot)))
    };
    let constant = solve("domain={A[];B[i]:0<=i<32;C[i]:0<=i<32}\ndata={A[]->B[i];B[i]->C[i]}")?;
    let fixed = solve(
        "domain=[N]->{A[]:N=32;B[i]:0<=i<N and N=32;C[i]:0<=i<N and N=32}
        data=[N]->{A[]->B[i];B[i]->C[i]}",
    )?;
    assert_eq!(fixed, constant);
    Ok(())
}

#[test]
fn a_pipeline_needs_a_skew_of_two_loops() -> Result<()> {
    // Reduced from a pipeline that replays the tokens of a microbatch before a later microbatch
    // starts: no loop alone orders the component, and neither does their plain sum.
    let problem: Problem = include_str!("data/skewed_pipeline.poly").parse()?;
    solve(&problem, &AffineOptions { fusion: Fusion::Separate, ..AffineOptions::default() })?;
    Ok(())
}

#[test]
fn accepted_rows_export_all_parameters() -> Result<()> {
    let p: Problem = "domain={A[]}".parse()?;
    let row = BTreeMap::from([(
        nm("A"),
        Hyperplane {
            coefficients: vec![],
            offset: 0,
            parameters: Values::from([("K".into(), 1.into())]),
        },
    )]);
    let ranks = BTreeMap::from([("A".into(), 0)]);
    let s = Schedule::from_rows(p, &[row], &[0], &ranks)?;
    let selection = s.instances_at(&"{[0]}".parse()?)?;
    assert_eq!(selection.parameters(), &[nm("K")]);
    assert!(selection.is_equal(&"[K]->{A[]:K=0}".parse()?)?);
    let map = s.map()?;
    map.sparse_constraint_matrices(MatrixLimits { max_cells: 100, max_pieces: 10 })?;
    assert_eq!(map.parameters(), &[nm("K")]);
    let copy = Relation::from_basic_spaces(
        map.parameters(),
        map.basic_views().map(|(k, v)| (k, v.map(icosa::algebra::BasicView::into_piece))),
    )?;
    assert!(copy.is_equal(&map)?);
    Ok(())
}

#[test]
fn a_band_must_allow_interchange() -> Result<()> {
    let p: Problem = "domain={A[i]:0<=i<4}\nnext={A[i]->A[i+1]}".parse()?;
    let ranks = BTreeMap::from([(nm("A"), 0)]);
    let rows = vec![row("A", &[1]), row("A", &[-1])];
    Schedule::from_rows(p.clone(), &rows, &[0, 1], &ranks)?;
    assert!(matches!(Schedule::from_rows(p, &rows, &[0], &ranks), Err(Error::Invalid(_))));
    Ok(())
}

#[test]
fn a_coefficient_limit_applies_to_every_fusion_mode() -> Result<()> {
    let p: Problem =
        "domain={A[i]:0<=i<=5;B[j]:0<=j<=10}\nx={A[i]->B[2*i]}\ny={B[2*i]->A[i+1]}".parse()?;
    for fusion in [Fusion::Auto, Fusion::Separate, Fusion::Joint] {
        let options = AffineOptions { fusion, max_coefficient: Some(1), ..Default::default() };
        for result in [pluto(&p, &options), feautrier(&p, &options)] {
            let schedule = match result {
                Ok(s) => s,
                Err(Error::Stalled) => continue,
                Err(e) => return Err(e),
            };
            assert!(schedule.guarantees(&p.channel(Kind::Before))?);
            for plane in rows_of(&schedule).iter().flat_map(|row| row.values()) {
                let bounded = plane.coefficients.iter().all(|k| k.abs() <= 1);
                assert!(bounded, "{fusion:?} returned {plane:?}");
            }
        }
    }
    Ok(())
}

#[test]
fn skew_trials_spend_the_solve_budget() -> Result<()> {
    let p: Problem = "domain={S[i,j]}\nx={S[i,j]->S[i+2,j-3]; S[i,j]->S[i-2,j+5]}".parse()?;
    let options = AffineOptions { fusion: Fusion::Separate, ..Default::default() };
    let request = Request::default();
    request.run(|| solve(&p, &options))?;
    let budget = request.count(Work::Direction) + request.count(Work::AffineNode);
    solve(&p, &AffineOptions { budget, ..options.clone() })?;
    let short = Request::default();
    let options = AffineOptions { budget: budget - 1, ..options };
    assert!(matches!(short.run(|| pluto(&p, &options)), Err(Error::Limit(_))));
    assert!(short.count(Work::Direction) <= options.budget);
    Ok(())
}

fn check_stalled_attempts(report: &Explanation, request: &Request) {
    let last = report.attempts.last().unwrap();
    assert_eq!(last.outcome, "stalled");
    assert!(last.reason.is_some());
    assert!(!last.remaining.is_empty());
    assert_eq!(report.attempts.iter().map(|a| a.work).sum::<usize>(), request.total());
    assert_eq!(last.peak_workspace_bytes, request.peak_workspace_bytes());
}

#[test]
fn a_joint_stall_needs_only_one_attempt_at_the_exact_work_limit() -> Result<()> {
    let problem: Problem = include_str!("data/join_cycle.poly").parse()?;
    let opts = AffineOptions { fusion: Fusion::Joint, ..Default::default() };
    for solver in [Solver::Pluto(opts.clone()), Solver::Feautrier(opts)] {
        let solve = || problem.solve(&solver);
        let request = Request::default();
        let (result, report) = Explanation::run(&request, solve);
        assert_eq!(result.unwrap_err(), Error::Stalled);
        assert_eq!(report.attempts.len(), 1);
        let attempt = &report.attempts[0];
        check_stalled_attempts(&report, &request);
        assert!(attempt.work > 0);

        let exact = Request::new(Some(attempt.work), None);
        assert_eq!(exact.run(solve).unwrap_err(), Error::Stalled);
        let short = Request::new(Some(attempt.work - 1), None);
        assert_eq!(short.run(solve).unwrap_err(), Error::Limit(Limit::Work));
    }
    Ok(())
}

#[test]
fn automatic_fallback_keeps_the_dense_limit_and_the_sparse_witness() -> Result<()> {
    let problem: Problem = include_str!("data/join_cycle.poly").parse()?;
    for workspace in [None, Some(0)] {
        let request = Request::default().with_workspace_limit(workspace);
        let solve = || pluto(&problem, &AffineOptions::default());
        let (result, trace) = Explanation::run(&request, solve);
        let [dense, _, ..] = trace.attempts.as_slice() else { panic!("{trace:?}") };
        if workspace.is_some() {
            assert!(matches!(result, Err(Error::Limit(Limit::Workspace { .. }))));
            assert_eq!(dense.outcome, "limit");
        } else {
            assert_eq!(result.unwrap_err(), Error::Stalled);
            assert_eq!(dense.outcome, "stalled");
        }
        check_stalled_attempts(&trace, &request);
    }
    Ok(())
}

#[test]
fn an_inner_order_can_depend_on_the_outer_step() -> Result<()> {
    // Projecting out i would require both A before B and B before A.
    // The forward distances make the outer search sparse.
    let steps: Vec<_> = (1..=48).map(|d| format!("step{d}={{A[i]->A[i+{d}]}}")).collect();
    let text = "domain={A[i]; B[i]}\nfirst={A[0]->B[0]}\nsecond={B[1]->A[1]}\n";
    let problem: Problem = (text.to_owned() + &steps.join("\n")).parse()?;
    let opts = AffineOptions { fusion: Fusion::Separate, ..Default::default() };
    let (result, trace) = Explanation::run(&Request::default(), || feautrier(&problem, &opts));
    assert!(result?.guarantees(&problem.channel(Kind::Before))?);
    assert!(trace.attempts.iter().any(|a| a.merge && a.outcome == "stalled"));
    assert!(!trace.attempts.last().unwrap().merge);
    Ok(())
}

#[test]
fn explanations_keep_original_links_when_components_renumber_statements() -> Result<()> {
    let p: Problem = "domain={A[];X[];Y[]}
        input={A[]->X[]}
        hint={A[]~X[]}
        back={Y[]->X[]}
        forward={X[]->Y[]}"
        .parse()?;
    let opts = AffineOptions { fusion: Fusion::Separate, ..AffineOptions::default() };
    for solver in [Solver::Pluto(opts.clone()), Solver::Feautrier(opts)] {
        let request = Request::default();
        let (result, report) = Explanation::run(&request, || p.solve(&solver));
        assert!(matches!(result, Err(Error::Stalled)));
        assert_eq!(report.solver, Some(solver.name()));
        assert_eq!(report.outcome, "stalled");
        let last = report.attempts.last().unwrap();
        check_stalled_attempts(&report, &request);
        let names: Vec<_> =
            last.remaining.iter().map(|link| [link.rule, link.before, link.after]).collect();
        assert_eq!(names, [["back", "Y", "X"], ["forward", "X", "Y"]].map(|link| link.map(nm)));
    }
    Ok(())
}

#[test]
fn explanations_preserve_work_and_reuse_the_checked_parallelism_query() -> Result<()> {
    let p: Problem = "domain={S[i]:0<=i<=5}
        reverse={S[i]->S[i-1]}"
        .parse()?;
    let solve = || {
        let schedule = p.solve(&Solver::default())?;
        Ok((schedule.map()?, schedule.is_parallel(0)?))
    };
    let baseline = Request::default();
    let expected = baseline.run(solve)?;
    let exact = Request::new(Some(baseline.total()), None);
    let (result, report) = Explanation::run(&exact, solve);
    let actual = result?;
    assert_eq!(expected, actual);
    assert!(!actual.1);
    assert!(baseline.counts().eq(exact.counts()));
    assert_eq!(report.outcome, "checked");
    assert_eq!(report.carried.len(), 1);
    assert_eq!(report.carried[0].row, 0);
    assert_eq!(report.carried[0].witness.rule, nm("reverse"));
    Ok(())
}

#[test]
fn a_report_covers_the_last_solve_of_its_request() -> Result<()> {
    let p: Problem = "domain={S[i]:0<=i<=5}
        reverse={S[i]->S[i-1]}"
        .parse()?;
    let limited = || pluto(&p, &AffineOptions { budget: 0, ..Default::default() });
    let (result, report) = Explanation::run(&Request::default(), limited);
    assert_eq!(result.unwrap_err().to_string(), "work limit reached: affine rows");
    assert_eq!(report.outcome, "limit");
    assert_eq!(report.attempts.last().unwrap().outcome, "limit");
    let (result, report) = Explanation::run(&Request::default(), || {
        assert_eq!(limited().unwrap_err().to_string(), "work limit reached: affine rows");
        feautrier(&p, &AffineOptions::default())
    });
    result?;
    assert_eq!(report.solver, Some("feautrier"));
    assert_eq!(report.outcome, "checked");
    Ok(())
}

#[test]
fn stall_reports_ignore_empty_strict_links() -> Result<()> {
    let problem: Problem = "domain={S[i]:0<=i<=5}
        live={S[i]->S[i+1]}
        empty={S[i]->S[i-1]:0=1}"
        .parse()?;
    let limits = AffineOptions {
        fusion: Fusion::Joint,
        max_coefficient: Some(0),
        ..AffineOptions::default()
    };
    let (result, trace) = Explanation::run(&Request::default(), || pluto(&problem, &limits));
    assert!(matches!(result, Err(Error::Stalled)));
    let last = trace.attempts.last().unwrap();
    assert_eq!(last.remaining.len(), 1);
    assert_eq!(last.remaining[0].rule, nm("live"));
    Ok(())
}

#[test]
fn a_branch_cap_of_the_model_does_not_end_the_solve() -> Result<()> {
    let p: Problem = "domain=[N]->{ S0[i]:0<=i<N; S1[i,j]:0<=i<N and 0<=j<N; S2[]; S3[i]:0<=i<N }
        r0=[N]->{ S1[i,j]->S2[]:i+2*j<=3 }
        r4=[N]->{ S0[i]~S2[] }"
        .parse()?;
    for goals in [Goals::new(), Goals::new().tier([("r4", 1)])] {
        solve(&p, &AffineOptions { goals, ..AffineOptions::default() })?;
    }
    Ok(())
}

#[test]
fn a_named_goal_does_not_decide_whether_a_schedule_is_found() -> Result<()> {
    let p: Problem = "domain={ A[i]:0<=i<3; B[i]:0<=i<3 }
        r0={ A[0]->B[j] }
        r2={ B[i]->A[2] }
        near={ A[i]~B[i+2] }"
        .parse()?;
    for fusion in [Fusion::Auto, Fusion::Separate] {
        for goals in [Goals::new(), Goals::new().tier([("near", 1)])] {
            solve(&p, &AffineOptions { goals, fusion, ..AffineOptions::default() })?;
        }
    }
    Ok(())
}

#[test]
fn unrelated_statements_do_not_stall_a_solvable_problem() -> Result<()> {
    for extra in [0, 21, 22, 30] {
        let others = if extra == 0 {
            String::new()
        } else {
            format!("; {}", copies(0..extra, "X#[i]:0<=i<=10"))
        };
        // The unit row leaves ties in both directions between A and B.
        let p: Problem = format!(
            "domain={{ A[i]:0<=i<=10; B[i]:0<=i<=10{others} }}
             first={{ A[0]->B[j] }}
             last={{ B[i]->A[10] }}"
        )
        .parse()?;
        solve(&p, &AffineOptions::default())?;
    }
    Ok(())
}

#[test]
fn repeated_pairs_under_other_names_keep_the_rows() -> Result<()> {
    let solved = |names: usize| -> Result<_> {
        let rules: Vec<_> =
            (0..names).map(|k| format!("r{k}={{ A[i,j]->B[i,j+1]; B[i,j]->C[i+1,j] }}")).collect();
        let p: Problem = format!(
            "domain=[N]->{{ A[i,j]:0<=i<N and 0<=j<N; B[i,j]:0<=i<N and 0<=j<N;\
                            C[i,j]:0<=i<N and 0<=j<N }}\n{}",
            rules.join("\n")
        )
        .parse()?;
        let schedule = solve(&p, &AffineOptions::default())?;
        Ok((rows_of(&schedule), starts_of(&schedule)))
    };
    let once = solved(1)?;
    for names in [2, 40] {
        assert_eq!(solved(names)?, once);
    }
    Ok(())
}

#[test]
fn the_budget_bounds_the_integer_search_of_the_model() -> Result<()> {
    let p: Problem = "domain=[N]->{ S0[i,j]:0<=i<N and 0<=j<N; S1[i]:0<=i<N }
        r1=[N]->{ S1[i]~S0[1-i,j] }
        r2=[N]->{ S0[i,j]~S1[0] }
        r3=[N]->{ S1[i]->S1[1]:i<=0 }"
        .parse()?;
    let goals = Goals::new().tier([("r1", 1), ("r2", 1)]);
    let options = AffineOptions { goals, ..AffineOptions::default() };
    let schedule = Request::new(Some(40_000), None).run(|| pluto(&p, &options))?;
    assert!(schedule.guarantees(&p.channel(Kind::Before))?);
    // Without another search to turn to, a small budget still ends the model.
    let joint = AffineOptions { fusion: Fusion::Joint, budget: 4, ..options };
    let request = Request::new(Some(40_000), None);
    assert!(request.run(|| pluto(&p, &joint)).is_err_and(|e| e.name() == "limit"));
    assert!(request.total() < 40_000);
    Ok(())
}

/// A xorshift generator, so that a seed names one problem.
struct Random(u64);

impl Random {
    fn below(&mut self, n: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        usize::try_from(self.0 >> 40).unwrap() % n
    }

    /// Pairs of two of the statements. Most required pairs go to a later statement or step.
    fn pairs(&mut self, dims: &[usize], arrow: &str) -> String {
        let (a, b) = (self.below(dims.len()), self.below(dims.len()));
        let forward = arrow == "->" && self.below(4) != 0;
        let (a, b) = if forward { (a.min(b), a.max(b)) } else { (a, b) };
        let mut target = Vec::new();
        for axis in 0..dims[b] {
            let shift = ["", "+1", "-1", ""][self.below(4)];
            target.push(match self.below(5) {
                _ if forward && a == b && axis == 0 => "i+1".to_owned(),
                0 => format!("k{axis}"),
                1 => "1".to_owned(),
                _ if dims[a] == 0 => "0".to_owned(),
                _ => format!("{}{shift}", AXES[self.below(dims[a])]),
            });
        }
        format!("S{a}[{}]{arrow}S{b}[{}]", AXES[..dims[a]].join(","), target.join(","))
    }
}

const AXES: [&str; 2] = ["i", "j"];

/// Up to four statements of up to two loops, with required, near and aligned pairs.
fn generated(seed: u64) -> String {
    let mut random = Random((seed + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15));
    let size = ["3", "N"][random.below(2)];
    let count = 1 + random.below(4);
    let dims: Vec<usize> = (0..count).map(|_| random.below(3)).collect();
    let statement = |(s, &dim): (usize, &usize)| {
        let bounds: Vec<_> = AXES[..dim].iter().map(|x| format!("0<={x}<{size}")).collect();
        let guard = if dim == 0 { String::new() } else { format!(":{}", bounds.join(" and ")) };
        format!("S{s}[{}]{guard}", AXES[..dim].join(","))
    };
    let domain: Vec<_> = dims.iter().enumerate().map(statement).collect();
    let mut lines = vec![format!("domain=[N]->{{{}}}", domain.join("; "))];
    for rule in 0..=random.below(4) {
        lines.push(format!("r{rule}=[N]->{{{}}}", random.pairs(&dims, "->")));
    }
    lines.push(format!("near=[N]->{{{}}}", random.pairs(&dims, "~")));
    lines.push(format!("align=[N]->{{{}}}", random.pairs(&dims, "~!")));
    lines.join("\n")
}

#[test]
fn generated_problems_get_a_legal_schedule_or_no_answer() -> Result<()> {
    let params = Values::from([("N".into(), 3.into())]);
    let named =
        AffineOptions { goals: Goals::new().tier([("near", 1)]), ..AffineOptions::default() };
    let separate = AffineOptions { fusion: Fusion::Separate, ..AffineOptions::default() };
    let solvers = [
        Solver::default(),
        Solver::Pluto(separate),
        Solver::Pluto(named.clone()),
        Solver::Feautrier(named),
        Solver::Feautrier(AffineOptions::default()),
    ];
    let mut solved = [0; 5];
    for seed in 0..100 {
        let text = generated(seed);
        let p: Problem = text.parse()?;
        for (solver, solved) in solvers.iter().zip(&mut solved) {
            let request = Request::new(Some(5_000), None);
            match request.run(|| p.solve(solver)) {
                Ok(schedule) => {
                    let plan = schedule.instantiate(&params, 256)?;
                    assert!(plan.guarantees(&p.channel(Kind::Before))?, "{solver:?}\n{text}");
                    *solved += 1;
                }
                Err(Error::Stalled | Error::Exhausted | Error::Limit(_)) => {}
                Err(error) => panic!("{error}\n{solver:?}\n{text}"),
            }
        }
    }
    // Some seeds have a cycle.
    assert!(solved.iter().all(|&n| n >= 50), "{solved:?}");
    Ok(())
}
