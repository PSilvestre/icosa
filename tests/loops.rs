#[path = "support/compile.rs"]
mod compile;
use compile::{compile, run};
use icosa::schedule::{Clock, Entry, Step, rust};
use icosa::{
    Affine, Edit, Error, Floor, Level, LoopIndex, LoopNode, LoopRange, Name, Notes, Pluto, Problem,
    Schedule, SharedOptions, Solver, Space, Split, Times, Values,
};
use std::fs;

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

const SPLITS: [(Split, &str); 2] = [(Split::Whole, "whole"), (Split::Ordered, "ordered")];

fn nm(name: &str) -> Name {
    Name::from(name)
}

fn clock<const N: usize>(coefficients: &[i64], order: [(&str, i64); N]) -> Clock {
    let order = order.map(|(name, offset)| (name.into(), offset)).into();
    Clock { coefficients: coefficients.to_vec(), order }
}

fn shared(p: &Problem) -> icosa::Result<Schedule> {
    p.solve(&Solver::Shared(SharedOptions::default()))
}

/// Tile the first levels of a schedule without branches.
fn tile(sizes: &[u32]) -> Edit {
    Edit::Tile { path: vec![], sizes: sizes.to_vec() }
}

fn strip(statement: &str, level: usize, size: u32) -> Edit {
    Edit::Strip { statements: vec![nm(statement)], level, size }
}

/// The instances in execution order.
fn trace(schedule: &Schedule, params: &Values) -> Result<Vec<String>> {
    let checked = schedule.instantiate(params, 4096)?;
    let points = checked.plan().0.iter().flat_map(Step::points);
    Ok(points.map(ToString::to_string).collect())
}

fn compare(schedule: &Schedule, tag: &str) -> Result<()> {
    compare_source(schedule, tag, &Values::new(), schedule.rust()?)
}

/// Compare the compiled loops of both policies with the schedule.
fn compare_splits(schedule: &Schedule, tag: &str) -> Result<()> {
    let known = Values::new();
    for (split, label) in SPLITS {
        let code = rust(&schedule.lower(&known, split)?)?;
        compare_source(schedule, &format!("{tag}-{label}"), &known, code)?;
    }
    Ok(())
}

/// Append `main` to generated code and run it. The program checks itself.
fn check_main(tag: &str, code: String, main: &str) -> Result<()> {
    run(&compile(tag, &(code + main))?, &[])?;
    Ok(())
}

fn compare_source(schedule: &Schedule, tag: &str, known: &Values, code: String) -> Result<()> {
    assert!(code.contains("for ") || code.contains("while let "));
    let main = r#"
fn main(){
    let n:i128=std::env::args().nth(1).unwrap().parse().unwrap();
    let params=std::collections::BTreeMap::from([("N".into(),n)]);
    run(&params,|s,coords|println!("{}[{}]",s,coords.iter().map(i128::to_string).collect::<Vec<_>>().join(","))).unwrap();
}
"#;
    let path = compile(tag, &(code + main))?;
    // The scan benchmark gives ISL the exact same serialization.
    fs::write(path.with_extension("isl"), schedule.map()?.to_string())?;
    for n in [-4, -2, -1, 0, 1, 5, 8] {
        let mut params = known.clone();
        params.insert("N".into(), n.into());
        let actual = run(&path, &[&n.to_string()])?;
        let expected = trace(schedule, &params)?;
        assert_eq!(actual.lines().collect::<Vec<_>>(), expected, "{tag} at N = {n}");
    }
    Ok(())
}

fn assert_unconditional(nodes: &[LoopNode]) {
    assert_ne!(nodes, []);
    for node in nodes {
        match node {
            LoopNode::Scan { ranges, body, .. } => {
                assert!(ranges.iter().all(|range| range.guard.is_empty()));
                assert_unconditional(body);
            }
            LoopNode::Let { body, .. } => assert_unconditional(body),
            LoopNode::If { .. } => panic!("unexpected test: {node:?}"),
            LoopNode::Call { .. } => {}
        }
    }
}

/// The most scans around one call.
fn scan_depth(nodes: &[LoopNode]) -> usize {
    let depth = |node: &LoopNode| match node {
        LoopNode::Scan { body, .. } => 1 + scan_depth(body),
        LoopNode::Let { body, .. } | LoopNode::If { body, .. } => scan_depth(body),
        LoopNode::Call { .. } => 0,
    };
    nodes.iter().map(depth).max().unwrap_or_default()
}

/// The ranges and the body of the only scan, below any assignments.
fn only_scan(nodes: &[LoopNode]) -> (&[LoopRange], &[LoopNode]) {
    match nodes {
        [LoopNode::Let { body, .. }] => only_scan(body),
        [LoopNode::Scan { ranges, body, .. }] => (ranges.as_slice(), body.as_slice()),
        _ => panic!("expected one scan: {nodes:?}"),
    }
}

/// The calls in order, each with the number of tests around it.
fn calls(nodes: &[LoopNode]) -> Vec<(Name, usize)> {
    let mut found = Vec::new();
    for node in nodes {
        match node {
            LoopNode::Let { body, .. } | LoopNode::Scan { body, .. } => found.extend(calls(body)),
            LoopNode::If { body, .. } => {
                found.extend(calls(body).into_iter().map(|(name, tests)| (name, tests + 1)));
            }
            LoopNode::Call { name, .. } => found.push((*name, 0)),
        }
    }
    found
}

#[test]
fn generated_loops_merge_overlaps_and_guard_holes() -> Result<()> {
    let p: Problem = "domain=[N]->{A[i]:-3<=i<N and i%3!=1; A[i]:0<=i<N; B[i]:-1<=i<N}
    data={A[i]->B[i]}"
        .parse()?;
    let schedule = shared(&p)?;
    assert!(p.channel(icosa::Kind::Before).is_subset(&schedule.order(None)?)?);
    let known = Values::new();
    let whole = schedule.lower(&known, Split::Whole)?;
    assert_eq!(whole.len(), 1);
    compare_source(&schedule, "fused-merged", &known, rust(&whole)?)?;
    let ordered = schedule.lower(&known, Split::Ordered)?;
    // Ticks -3 and -2 test the hole. Tick -1 has the same body as the entire tail.
    assert_eq!(ordered.len(), 2);
    assert_unconditional(&ordered[1..]);
    compare(&schedule, "fused")
}

#[test]
fn scan_tiled_windows_with_floor_guards() -> Result<()> {
    for width in [7, 64, 256, 1024] {
        let p: Problem = format!(
            "domain=[N]->{{A[i,j]:-9<=i<N and exists(q: \
            {width}q<=i+1<{width}q+{width} and 0<=j and {width}j<={width}*2+i-{width}q); \
            A[i,1]:-4<=i<N}}"
        )
        .parse()?;
        let schedule = p.check_clock(clock(&[1, 0], [("A", 0)]))?;
        compare_splits(&schedule, &format!("window-{width}"))?;
    }
    Ok(())
}

#[test]
fn nested_floors_keep_partial_residues_and_divisibility() -> Result<()> {
    let p: Problem = "domain=[N]->{S[i]:-19<=i<N and exists(q,r,k: \
        7q<=i+2<7q+6 and 256r<=q+1<256r+256 and 2k=i and r!=1)}"
        .parse()?;
    compare(&p.check_clock(clock(&[1], [("S", 0)]))?, "nested-floor")
}

#[test]
fn scan_tiled_windows_selects_one_of_many_witnesses() -> Result<()> {
    for d in [7, 64, 256, 1024] {
        let p: Problem = format!(
            "domain={{S[i,t]: -9<=i<=9 and exists(q,r: \
            {d}-1-i+{d}t+{d}q>=0 and 1-4*{d}+i-{d}q>=0 and \
            {d}-2-i+{d}r>=0 and 4*{d}+i-{d}t-{d}r>=0)}}"
        )
        .parse()?;
        let schedule = p.check_clock(clock(&[1, 0], [("S", 0)]))?;
        let main = format!(
            r"
fn main() {{
    let mut trace = Vec::new();
    run(&Default::default(), |_, p| trace.push((p[0],p[1]))).unwrap();
    let expected: Vec<_> = (-9i128..=9).map(|i|
        (i, 4 + i.div_euclid({d}) - (i+1).div_euclid({d}))).collect();
    assert_eq!(trace, expected);
}}
"
        );
        for (split, label) in SPLITS {
            let code = rust(&schedule.lower(&Values::new(), split)?)?;
            assert!(code.len() < 8192);
            check_main(&format!("witness-{d}-{label}"), code, &main)?;
        }
    }
    Ok(())
}

#[test]
fn tile_skew_and_compile_partial_tiles() -> Result<()> {
    let p: Problem = "domain=[N]->{S[i,j]:-2<=i<N and -2<=j<N}
    deps={S[i,j]->S[i,j+1]; S[i,j]->S[i+1,j-1]}"
        .parse()?;
    let schedule = p.solve(&Solver::default())?.edit(&[tile(&[3, 2])])?;
    let required = p.channel(icosa::Kind::Before);
    assert!(schedule.guarantees(&required)?);
    assert!(!schedule.guarantees(&required.reverse())?);
    // Two tile loops and two point loops. The coordinates need no search of their own.
    assert!(scan_depth(&schedule.lower(&Values::new(), Split::Ordered)?) <= 4);
    compare(&schedule, "tiles")
}

#[test]
fn interchange_requires_a_symbolic_legality_proof() -> Result<()> {
    let p: Problem = "domain=[N]->{S[i,j]:0<=i<N and 0<=j<N}
    inner={S[i,j]->S[i,j+1]}
    outer={S[i,j]->S[i+1,k]}"
        .parse()?;
    let schedule = p.solve(&Solver::default())?;
    drop(p);
    let swap = Edit::Interchange { path: vec![], a: 0, b: 1 };
    assert!(matches!(schedule.edit(&[swap]), Err(Error::Violation { .. })));
    Ok(())
}

#[test]
fn sparse_prefix_tracks_a_parameter_over_millions_of_ticks() -> Result<()> {
    let p: Problem = "domain=[N]->{S[i]:-3000009<=i<=3000009 and (i-N)%1000003=0}".parse()?;
    let schedule = shared(&p)?;
    assert_unconditional(&schedule.lower(&Values::new(), Split::Ordered)?);
    compare(&schedule, "sparse")
}

#[test]
fn compatible_residues_can_depend_on_outer_coordinates() -> Result<()> {
    let p: Problem = "domain=[N]->{S[i,j]:-21<=i<N and -12<=j<=15 \
        and (i-N)%4=1 and (i-N)%6=3 and (2*j-i)%5=0 and (j-N)%2=1}"
        .parse()?;
    let schedule = shared(&p)?;
    let nodes = schedule.lower(&Values::new(), Split::Ordered)?;
    assert_unconditional(&nodes);
    // The tick fixes i, so only j needs a second scan.
    let (_, body) = only_scan(&nodes);
    let (ranges, body) = only_scan(body);
    assert_eq!(ranges.len(), 1);
    assert_eq!(scan_depth(body), 0);
    compare(&schedule, "residues")
}

#[test]
fn final_stride_can_end_at_the_largest_representable_tick() -> Result<()> {
    let p: Problem =
        format!("domain={{S[i]:{}<=i<={} and i%4=3}}", i128::MAX - 9, i128::MAX).parse()?;
    compare(&shared(&p)?, "extreme")
}

#[test]
fn dynamic_stride_crosses_the_full_signed_range() -> Result<()> {
    let p: Problem = format!("domain=[L,H]->{{S[i]:L<=i<=H and i%{}=0}}", i128::MAX).parse()?;
    check_main(
        "stride-distance",
        p.check_clock(clock(&[1], [("S", 0)]))?.rust()?,
        r#"
fn main() {
    let m = i128::MAX;
    for (lo, hi, expected) in [
        (i128::MIN, m, vec![-m, 0, m]),
        (-m + 1, m - 1, vec![0]),
        (1, m - 1, vec![]),
        (1, -1, vec![]),
    ] {
        let params = std::collections::BTreeMap::from([("L".into(), lo), ("H".into(), hi)]);
        let mut events = vec![];
        run(&params, |_, x| events.push(x[0])).unwrap();
        assert_eq!(events, expected);
    }
}
"#,
    )
}

#[test]
fn guards_compare_distant_endpoints_without_subtracting_them() -> Result<()> {
    let (low, high) = (i128::MIN + 1, i128::MAX);
    let p: Problem =
        format!("domain={{A[i]:{low}<=i<={low}+1;B[i]:{high}-1<=i<={high}}}").parse()?;
    compare(&shared(&p)?, "opposite")
}

#[test]
fn compact_expressions_preserve_missing_parameter_and_overflow_errors() -> Result<()> {
    let p: Problem = "domain=[N]->{S[i]:i=2*N}".parse()?;
    check_main(
        "errors",
        shared(&p)?.rust()?,
        r#"
fn main() {
    let mut params = std::collections::BTreeMap::new();
    assert_eq!(run(&params, |_,_|panic!()), Err("missing parameter"));
    params.insert("N".into(), i128::MAX);
    assert_eq!(run(&params, |_,_|panic!()), Err("overflow"));
    for n in [i32::MIN as i128, -3, i32::MAX as i128, 1i128 << 80, -(1i128 << 80)] {
        params.insert("N".into(), n);
        let mut events = vec![];
        run(&params, |_,x|events.push(x[0])).unwrap();
        assert_eq!(events, [2*n]);
    }
}
"#,
    )
}

#[test]
fn wide_products_can_cancel_to_a_small_coordinate() -> Result<()> {
    let p: Problem = "domain=[M,N]->{S[i]:i=5000000001*N-5000000000*M}".parse()?;
    check_main(
        "products",
        shared(&p)?.rust()?,
        r#"
fn main() {
    let n = i32::MAX as i128;
    let params = std::collections::BTreeMap::from([("M".into(), n), ("N".into(), n)]);
    let mut events = vec![];
    run(&params, |_, x| events.push(x[0])).unwrap();
    assert_eq!(events, [n]);
}
"#,
    )
}

#[test]
fn every_parameter_is_read_before_the_first_iteration() -> Result<()> {
    let p: Problem = "domain=[M,N]->{S[i,j]:0<=i<N and j=M+i}".parse()?;
    check_main(
        "parameters",
        shared(&p)?.rust()?,
        r#"
fn main() {
    let mut params = std::collections::BTreeMap::from([("N".into(), 0)]);
    assert_eq!(run(&params, |_, _| panic!()), Err("missing parameter"));
    params.insert("M".into(), 0);
    run(&params, |_, _| panic!()).unwrap();
    params.remove("M");
    params.insert("N".into(), 3);
    assert_eq!(run(&params, |_, _| panic!()), Err("missing parameter"));
    for m in [-2, 1i128 << 80] {
        params.insert("M".into(), m);
        let mut events = vec![];
        run(&params, |_, x| events.push((x[0], x[1]))).unwrap();
        assert_eq!(events, [(0,m), (1,m+1), (2,m+2)]);
    }
    params.insert("M".into(), i128::MAX);
    let mut events = vec![];
    let result = run(&params, |_, x| events.push((x[0], x[1])));
    assert_eq!(result, Err("overflow"));
    assert_eq!(events, [(0,i128::MAX)]);
}
"#,
    )
}

#[test]
fn compiled_component_schedules_preserve_fused_and_distributed_order() -> Result<()> {
    let names = (0..17).map(|i| format!("B{i}[]")).collect::<Vec<_>>();
    let links =
        |op: &str| names.iter().map(|b| format!("A[i]{op}{b}")).collect::<Vec<_>>().join(";");
    let p: Problem = format!(
        "domain=[N]->{{A[i]:-12<=i<N and i%5=3;{}}}
        data={{{}}}
        locality={{{}}}",
        names.join(";"),
        links("->"),
        links("~")
    )
    .parse()?;
    compare(&p.solve(&Solver::Pluto(Pluto::default()))?, "components")?;
    compare(&p.solve(&Solver::Feautrier(Pluto::default()))?, "distributed")
}

#[test]
fn merged_residue_classes_keep_one_copy_of_each_event() -> Result<()> {
    let p: Problem =
        "domain=[N]->{A[i]:-14<=i<N and i%3=0;A[i]:-11<=i<N and i%2=0;B[i]:0<=i<N}".parse()?;
    let schedule = shared(&p)?;
    let known = Values::new();
    let whole = schedule.lower(&known, Split::Whole)?;
    assert_eq!(whole.len(), 1);
    compare_source(&schedule, "mixed-whole", &known, rust(&whole)?)?;
    compare(&schedule, "mixed")
}

#[test]
fn dense_suffix_respects_shifted_statement_bounds() -> Result<()> {
    // Both statements have upper bound N-1. The suffix starting at tick zero
    // is empty at N=0 and includes a shared tick at N=1.
    let problem: Problem = "domain=[N]->{A[i]:-7<=i<N-2 and i%3=1;B[i]:0<=i<N}".parse()?;
    compare(&problem.check_clock(clock(&[1], [("A", 2), ("B", 0)]))?, "shifted")
}

#[test]
fn sparse_scan_continues_past_a_shorter_dense_interval() -> Result<()> {
    let problem: Problem = "domain=[N]->{A[i]:-5<=i<N+6 and i%3=1;B[i]:0<=i<N}".parse()?;
    compare(&shared(&problem)?, "unequal")
}

#[test]
fn one_sparse_branch_cannot_constrain_a_dense_sibling() -> Result<()> {
    // Every tick reaches the body because B is dense. Recovering A's
    // coordinate by assignment must still test its parameterized residue.
    let problem: Problem = "domain=[N]->{A[i]:-6<=i<N and (i-N)%3=1;B[i]:-6<=i<N}".parse()?;
    compare(&problem.check_clock(clock(&[1], [("A", 0), ("B", 0)]))?, "dense-sibling")
}

#[test]
fn specialize_a_parameter_before_emitting_a_strided_scan() -> Result<()> {
    let p: Problem = "domain=[M,N]->{A[i]:-6<=i<N and (i-M)%5=0}".parse()?;
    let schedule = shared(&p)?;
    let known = Values::from([("M".into(), 2.into())]);
    let nodes = schedule.lower(&known, Split::Ordered)?;
    let (ranges, _) = only_scan(&nodes);
    assert_eq!(ranges[0].step, 5.into());
    assert!(ranges[0].phase.parameters().all(|(x, _)| x != nm("M")));
    compare_source(&schedule, "specialized", &known, rust(&nodes)?)
}

#[test]
fn generated_hierarchy_preserves_local_tiles_and_unequal_branch_depths() -> Result<()> {
    let p: Problem = "domain=[N]->{A[i]:-3<=i<N;B[i]:-3<=i<N;C[i]:-3<=i<N;D[]}
        data={A[i]->C[i]; B[i]->C[i]}"
        .parse()?;
    let mut s = p.check_clock(clock(&[1], ["D", "A", "B", "C"].map(|name| (name, 0))))?;
    s = s.edit(&[s.split(0, &[&[nm("A"), nm("B"), nm("D")], &[nm("C")]], false)?])?;
    s = s.edit(&[s.split(0, &[&[nm("A"), nm("B")], &[nm("D")]], true)?])?;
    s = s.edit(&[Edit::Tile { path: s.path(nm("A"))?, sizes: vec![3] }])?;
    s = s.edit(&[s.split(1, &[&[nm("B")], &[nm("A")]], false)?])?;
    compare_splits(&s, "hierarchy")
}

#[test]
fn sparse_fibers_only_scan_active_ranges() -> Result<()> {
    let p: Problem =
        "domain=[N]->{S[i,j]:0<=i<N and i%4=0 and 0<=j<2048 and j%33=10; S[i,7]:0<=i<N}".parse()?;
    let schedule = p.check_clock(clock(&[1], [("S", 0)]))?;
    let nodes = schedule.lower(&Values::new(), Split::Ordered)?;
    let (_, body) = only_scan(&nodes);
    let (ranges, _) = only_scan(body);
    assert!(ranges.iter().any(|range| range.step == 33.into() && !range.guard.is_empty()));
    compare(&schedule, "fibers")
}

#[test]
fn both_splits_preserve_guarded_traces() -> Result<()> {
    let p:Problem="domain=[N]->{A[i]:-8<=i<12;B[i]:-8<=i<12;C[i]:3<=i<19 and i%3!=1;D[j]:25<=j<=40 and (j-N)%4=0}
        data={A[i]->B[i]}".parse()?;
    let schedule = shared(&p)?;
    let ordered = schedule.lower(&Values::new(), Split::Ordered)?;
    // A and B cover the overlap with C, even where C has holes.
    let LoopNode::Scan { ranges, .. } = &ordered[1] else { panic!("{ordered:?}") };
    assert_eq!(ranges.len(), 1);
    assert_eq!(ranges[0].step, 1.into());
    assert_eq!(schedule.rust()?, rust(&ordered)?);
    for (split, label) in SPLITS {
        let code = rust(&schedule.lower(&Values::new(), split)?)?;
        compare_source(&schedule, label, &Values::new(), code)?;
    }
    Ok(())
}

#[test]
fn regions_read_parameters_before_callbacks() -> Result<()> {
    let p: Problem = "domain=[N]->{A[i]:0<=i<32;B[i]:64<=i<96 and (i-N)%4=0}".parse()?;
    let nodes = shared(&p)?.lower(&Values::new(), Split::Ordered)?;
    assert_eq!(nodes.len(), 2);
    check_main(
        "region-parameter",
        rust(&nodes)?,
        r#"
fn main() {
    assert_eq!(run(&Default::default(), |_, _| panic!()), Err("missing parameter"));
}
"#,
    )
}

#[test]
fn grouping_preserves_statement_major_order_and_unordered_guarantees() -> Result<()> {
    let p: Problem = "domain=[N]->{A[i,j]:-3<=i<N and 0<=j<3;B[i,j]:-3<=i<N and 0<=j<3}".parse()?;
    let schedule = shared(&p)?;
    compare(&schedule, "multi")?;
    let split = schedule.split(1, &[&[nm("B")], &[nm("A")]], true)?;
    let partial = schedule.edit(&[split])?;
    let edge = "[N]->{B[0,0]->A[0,0]:N>0}".parse()?;
    assert!(!partial.guarantees(&edge)?);
    assert!(partial.serial().guarantees(&edge)?);
    compare_splits(&partial, "partial")
}

#[test]
fn wide_periods_with_few_witnesses_lower_to_finite_scans() -> Result<()> {
    let p: Problem = "domain={S[i]:-8<=i<=8 and exists(q:\
        100003*q<=i<=100003*q+100001 and i!=q+2)}"
        .parse()?;
    compare(&p.check_clock(clock(&[1], [("S", 0)]))?, "short-witness-range")
}

#[test]
fn overlapping_and_guarded_strides_keep_only_requested_points() -> Result<()> {
    let p: Problem = "domain=[N]->{\
        S[i,j]:0<=i<N and -100<=j<=50 and (j-i)%3=1;\
        S[i,j]:0<=i<N and -80<=j<=80 and j%2=0 and i%2=1;\
        S[i,j]:0<=i<N and 100<=j<=110 and j%3=1 and j!=103\
    }"
    .parse()?;
    compare(&p.check_clock(clock(&[1], [("S", 0)]))?, "guarded-overlap")
}

#[test]
fn count_strides_near_both_integer_limits() -> Result<()> {
    let (low, high) = (i128::MIN + 1, i128::MAX);
    let p: Problem =
        format!("domain={{S[i]:{low}<=i<={low}+12 and i%3=1; T[i]:{high}-9<=i<={high} and i%4=3}}")
            .parse()?;
    compare(&shared(&p)?, "wide-strides")?;
    let overlap: Problem = format!(
        "domain={{S[i]:{high}-8<=i<={high} and i%2=1; T[i]:{high}-6<=i<={high} and i%3=1}}"
    )
    .parse()?;
    compare_splits(&overlap.check_clock(clock(&[1], [("S", 0), ("T", 0)]))?, "overlap-end")
}

#[test]
fn strip_mining_one_statement_keeps_the_order() -> Result<()> {
    let p: Problem = "domain={ A[i] : 0<=i<8 }
    next={ A[i] -> A[i+1] }"
        .parse()?;
    let schedule = p.solve(&Solver::default())?;
    for wrong in [strip("B", 0, 4), strip("A", usize::MAX, 4)] {
        assert!(matches!(schedule.edit(&[wrong]), Err(Error::Invalid(_))));
    }
    assert!(schedule.edit(&[strip("A", 0, 4)])?.map()?.is_injective()?);
    Ok(())
}

/// The values of all assignments, from the outermost one.
fn assigned(nodes: &[LoopNode], values: &mut Vec<Floor>) {
    for node in nodes {
        match node {
            LoopNode::Let { value, body, .. } => {
                values.push(value.clone());
                assigned(body, values);
            }
            LoopNode::If { body, .. } | LoopNode::Scan { body, .. } => assigned(body, values),
            LoopNode::Call { .. } => {}
        }
    }
}

#[test]
fn a_one_point_range_becomes_an_assignment() -> Result<()> {
    let p: Problem = "domain={ A[i] : i = 3 }".parse()?;
    let nodes = shared(&p)?.lower(&Values::new(), Split::Ordered)?;
    assert_eq!(scan_depth(&nodes), 0);
    let mut values = Vec::new();
    assigned(&nodes, &mut values);
    assert!(values.contains(&Floor { numerator: Affine::constant(3), divisor: 1.into() }));
    Ok(())
}

#[test]
fn a_scan_drops_contained_ranges_and_each_region_drops_settled_tests() -> Result<()> {
    // The ranges repeat out of order, and the sparse range of D is inside the dense one of A.
    let p: Problem = "domain=[N]->{A[i]:0<=i<N; B[i]:0<=i<N-1; C[i]:1<=i<N; D[i]:0<=i<N and i%3=1; E[i]:0<=i<N; F[i]:-4<=i<N and i%2=0}".parse()?;
    let order = ["A", "B", "C", "D", "E", "F"].map(|name| (name, 0));
    let schedule = p.check_clock(clock(&[1], order))?;
    let known = Values::new();
    let whole = schedule.lower(&known, Split::Whole)?;
    let [LoopNode::Scan { ranges, .. }] = whole.as_slice() else {
        panic!("expected one outer scan")
    };
    assert_eq!(ranges.len(), 2);
    compare_source(&schedule, "contained", &known, rust(&whole)?)?;

    // At tick 0 the guard of D is false and the guard of F is true.
    let ordered = schedule.lower(&known, Split::Ordered)?;
    let regions: Vec<_> = ordered.iter().map(|node| calls(std::slice::from_ref(node))).collect();
    let expected = [
        vec![("F", 0)],
        vec![("A", 1), ("B", 2), ("E", 1), ("F", 1)],
        vec![("A", 0), ("B", 1), ("C", 0), ("D", 1), ("E", 0), ("F", 1)],
    ];
    let named = |region: Vec<(&str, usize)>| -> Vec<_> {
        region.into_iter().map(|(name, tests)| (nm(name), tests)).collect()
    };
    assert_eq!(regions, expected.map(named));
    compare_source(&schedule, "contained-ordered", &known, rust(&ordered)?)
}

#[test]
fn partial_strips_use_zero_before_statement_rank() -> Result<()> {
    let bad: Problem = "domain={A[-1]; B[-1]}\nrequired={B[-1]->A[-1]}".parse()?;
    let schedule = shared(&bad)?;
    assert!(matches!(schedule.edit(&[strip("A", 0, 4)]), Err(Error::Violation { .. })));
    let good: Problem =
        "domain={A[i]:-4<=i<=5; B[i]:-4<=i<=5}\nrequired={A[0]->B[0];A[-1]->B[-1];B[1]->A[4]}"
            .parse()?;
    let schedule = shared(&good)?.edit(&[strip("A", 0, 4)])?;
    good.check_order(&schedule.order(None)?)?;
    let imported = Times::from_maps([&schedule.map()?])?;
    assert!(imported.guarantees(&good.channel(icosa::Kind::Before))?);
    compare(&schedule, "partial-strip")
}

/// Compile the loops of `domain`, the instances i in [0, N) or [M, K), and compare the visits.
fn check_dense_union(tag: &str, domain: &str, second: &str, inputs: &str) -> Result<()> {
    let p: Problem = format!("domain={domain}").parse()?;
    let schedule = p.check_clock(clock(&[1], [("A", 0)]))?;
    let main = format!(
        r#"
fn main() {{
    for (n, m, k) in {inputs} {{
        let params = std::collections::BTreeMap::from(
            [("N", n), ("M", m), ("K", k)].map(|(name, value)| (name.to_owned(), value)));
        let mut events = vec![];
        run(&params, |_, x| events.push(x[0])).unwrap();
        let second = {second};
        let expected: Vec<i128> =
            (-20..40).filter(|i| (0..n).contains(i) || second.contains(i)).collect();
        assert_eq!(events, expected, "N = {{n}}, M = {{m}}, K = {{k}}");
    }}
}}
"#
    );
    for (split, label) in SPLITS {
        let code = rust(&schedule.lower(&Values::new(), split)?)?;
        assert!(code.contains(" in intervals("), "{code}");
        check_main(&format!("{tag}-{label}"), code, &main)?;
    }
    Ok(())
}

#[test]
fn a_union_of_dense_ranges_visits_each_point_once() -> Result<()> {
    check_dense_union(
        "dense-union",
        "[K,M,N]->{A[i]:0<=i<N; A[i]:M<=i<K}",
        "m..k",
        "[(3, 10, 13), (10, 3, 8), (8, 5, 12), (4, 4, 9), (4, -6, 2), (0, -3, 2), (5, 7, 7), (0, 0, 0)]",
    )
}

#[test]
fn a_provably_disjoint_range_stays_in_the_scan() -> Result<()> {
    check_dense_union(
        "disjoint-union",
        "[K,M,N]->{A[i]:0<=i<N; A[i]:N+2<=i<K}",
        "n + 2..k",
        "[(3, 0, 13), (3, 0, 5), (3, 0, 6), (0, 0, 4), (-5, 0, 2), (0, 0, 0)]",
    )
}

#[test]
fn a_known_parameter_settles_the_guards_that_read_it() -> Result<()> {
    let p: Problem =
        "domain=[M,N]->{A[i]:0<=i<N; B[i]:0<=i<N and M<=1; C[i]:0<=i<N and M>=2}".parse()?;
    let schedule = p.check_clock(clock(&[1], [("A", 0), ("B", 0), ("C", 0)]))?;
    let known = Values::from([("M".into(), 2.into())]);
    for (split, label) in SPLITS {
        let nodes = schedule.lower(&known, split)?;
        assert_unconditional(&nodes);
        assert_eq!(calls(&nodes), [(nm("A"), 0), (nm("C"), 0)]);
        compare_source(&schedule, &format!("settled-{label}"), &known, rust(&nodes)?)?;
    }
    Ok(())
}

#[test]
fn supplied_tie_breaks_run_before_the_default_order() -> Result<()> {
    let p: Problem = "domain=[N]->{A[i]:0<=i<N; B[i]:0<=i<N}\nfirst={B[i]->A[i]}".parse()?;
    // The main level is i. The tail ranks B before A.
    let entry = |name: &str, rank: i64| -> icosa::Result<Entry> {
        let i = LoopIndex::Coordinate(0).affine();
        let levels = [i.clone(), Affine::constant(rank), i];
        let levels = levels.map(|value| Level { value, divisor: 1.into(), unordered: false });
        Entry::new(Space::tuple(name, 1)?, p.domain(), levels.into(), vec![], 1)
    };
    let times = Times::new([entry("A", 1)?, entry("B", 0)?])?;
    let notes = Notes { order: vec![nm("A"), nm("B")], ..Notes::default() };
    let schedule = Schedule::new(p.clone(), times, notes)?;
    let required = p.channel(icosa::Kind::Before);
    let map = schedule.map()?;
    assert!(required.is_subset(&map.lex_less_than(&map)?)?);
    assert!(schedule.serial().guarantees(&required)?);
    let params = Values::from([("N".into(), 2.into())]);
    assert_eq!(trace(&schedule, &params)?, ["B[0]", "A[0]", "B[1]", "A[1]"]);
    compare_splits(&schedule, "tail")
}

#[test]
fn a_level_without_a_floor_form_is_checked_but_not_lowered() -> Result<()> {
    let map = "{A[i]->[i%2,i]:0<=i<6}".parse()?;
    let chain: Problem = "domain={A[i]:0<=i<6}\nnext={A[i]->A[i+1]}".parse()?;
    let rejected = Schedule::from_map(chain, &map);
    assert!(matches!(rejected, Err(Error::Violation { unordered: false, .. })));

    let p: Problem = "domain={A[i]:0<=i<6}\nstep={A[i]->A[i+2]}".parse()?;
    let schedule = Schedule::from_map(p, &map)?;
    let tiled = schedule.edit(&[tile(&[2])])?;
    for schedule in [schedule, tiled] {
        let order = ["A[0]", "A[2]", "A[4]", "A[1]", "A[3]", "A[5]"];
        assert_eq!(trace(&schedule, &Values::new())?, order);
        for (split, _) in SPLITS {
            let lowered = schedule.lower(&Values::new(), split);
            assert!(matches!(lowered, Err(Error::Unsupported(_))));
        }
        assert!(matches!(schedule.rust(), Err(Error::Unsupported(_))));
    }
    Ok(())
}

#[test]
fn a_clock_by_cases_runs_each_instance_once() -> Result<()> {
    let p: Problem = "domain=[N]->{A[i]:0<=i<N and i<=9}".parse()?;
    // The cases agree where they overlap, at i = 4.
    let map = "[N]->{A[i]->[10*i]:0<=i<N and i<=4; A[i]->[44-i]:4<=i<N and i<=9}".parse()?;
    let schedule = Schedule::from_map(p, &map)?;
    let params = Values::from([("N".into(), 7.into())]);
    let order = ["A[0]", "A[1]", "A[2]", "A[3]", "A[6]", "A[5]", "A[4]"];
    assert_eq!(trace(&schedule, &params)?, order);
    compare_splits(&schedule, "cases")
}
