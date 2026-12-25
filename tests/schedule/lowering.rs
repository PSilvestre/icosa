//! Regressions at the boundary between prefix proofs and emitted scans.
#[path = "../support/compile.rs"]
mod compile;
use compile::{compile, run};
use icosa::algebra::Index;
use icosa::schedule::{Clock, Entry, Step, rust};
use icosa::{
    Affine, Edit, Error, Level, LoopNode, Name, Notes, Problem, Relation, Schedule, Split, Times,
    Values,
};
use std::fmt::Write;

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

fn clock<const N: usize>(slope: i64, order: [(&str, i64); N]) -> Clock {
    let order = order.map(|(name, offset)| (name.into(), offset)).into();
    Clock { coefficients: vec![slope], order }
}

#[test]
fn ordered_regions_stay_linear_in_the_number_of_statements() -> Result<()> {
    // Starts and ends at equal distances give 2n-1 regions with n*n active statements in total.
    for (n, shift, regions) in [(2, 1, 3), (2, 30, 3), (3, 1, 1), (4, 1, 1), (5, 1, 1)] {
        let names: Vec<_> = (0..n).map(|k| format!("S{k}")).collect();
        let domain: Vec<_> = names.iter().map(|name| format!("{name}[i]:0<=i<64")).collect();
        let problem: Problem = format!("domain={{ {} }}", domain.join("; ")).parse()?;
        let order = names.iter().zip(0..).map(|(name, k)| (name.as_str().into(), k * shift));
        let schedule =
            problem.check_clock(Clock { coefficients: vec![1], order: order.collect() })?;
        let count = |split| Ok::<_, Error>(schedule.lower(&Values::new(), split)?.len());
        assert_eq!(count(Split::Ordered)?, regions, "{n} statements, shift {shift}");
        assert_eq!(count(Split::Whole)?, 1);
        check_traces(&schedule, &format!("regions-{n}-{shift}"), &[0])?;
    }
    let problem: Problem = "domain={A[i]:0<=i<64;B[i]:0<=i<64;C[i]:i=0}".parse()?;
    let schedule = problem.check_clock(clock(1, [("A", 0), ("B", 0), ("C", 0)]))?;
    assert_eq!(schedule.lower(&Values::new(), Split::Ordered)?.len(), 1);
    check_traces(&schedule, "shared-start", &[0])
}

#[test]
fn ordered_regions_share_coordinates_and_keep_guarded_statements() -> Result<()> {
    let problem: Problem =
        "domain=[N]->{A[i]:0<=i<32;B[i]:0<=i<32;C[i]:48<=i<80 and N>=0}".parse()?;
    let schedule = problem.check_clock(clock(1, [("B", 0), ("A", 0), ("C", 0)]))?;
    let nodes = schedule.lower(&Values::new(), Split::Ordered)?;
    let [LoopNode::Scan { body, .. }, _] = nodes.as_slice() else { panic!("{nodes:?}") };
    let [LoopNode::Let { body, .. }] = body.as_slice() else { panic!("{nodes:?}") };
    assert!(matches!(body.as_slice(), [LoopNode::Call { .. }, LoopNode::Call { .. }]));
    assert_eq!(schedule.lower(&Values::new(), Split::Whole)?.len(), 1);
    check_traces(&schedule, "guarded", &[i128::MIN, -1, 0, 1, i128::MAX])
}

#[test]
fn shifted_stride_proves_both_recovered_coordinates() -> Result<()> {
    let problem: Problem = "domain=[N]->{S[i,j]: -19<=i<=21 and (i-N)%4=1 and j=2*i-N}".parse()?;
    let schedule = problem.check_clock(clock(1, [("S", -2)]))?;
    let nodes = schedule.lower(&Values::new(), Split::Ordered)?;
    let [LoopNode::Scan { ranges, body, .. }] = nodes.as_slice() else { panic!("{nodes:?}") };
    assert_eq!(ranges[0].step, 4.into());

    // The time stride proves the residue after i = time + 2. Neither i
    // nor j needs an interval search or a second membership check.
    let mut inner = body;
    for _ in 0..2 {
        let [LoopNode::Let { value, body, .. }] = inner.as_slice() else { panic!("{nodes:?}") };
        assert_eq!(value.divisor, 1.into());
        inner = body;
    }
    assert!(matches!(inner.as_slice(), [LoopNode::Call { arity: 2, .. }]), "{nodes:?}");
    Ok(())
}

// Compile both splits for a case together. Compare ordered callbacks to the
// original checked schedule, including multiplicity at overlapping boundaries.
fn check_traces(schedule: &Schedule, tag: &str, inputs: &[i128]) -> Result<()> {
    let mut expected = String::new();
    for &n in inputs {
        let params = Values::from([("N".into(), n.into())]);
        let plan = schedule.instantiate(&params, 4096)?;
        for point in plan.plan().0.iter().flat_map(Step::points) {
            writeln!(expected, "{n} {}{:?}", point.space.name(), point.coordinates)?;
        }
    }
    let splits = [Split::Ordered, Split::Whole];
    let mut source = String::from("fn main() {\n");
    for split in splits {
        let code = rust(&schedule.lower(&Values::new(), split)?)?;
        writeln!(source, "{{ {code} for n in {inputs:?} {{")?;
        source.push_str(
            r#"
            let params = std::collections::BTreeMap::from([("N".into(), n)]);
            run(&params, |name, x| println!("{n} {name}{x:?}")).unwrap();
            }
            println!("---");
            }
            "#,
        );
    }
    source.push_str("}\n");
    let output = run(&compile(&format!("lowering-{tag}"), &source)?, &[])?;
    let mut traces = output.split_terminator("---\n");
    for split in splits {
        assert_eq!(traces.next(), Some(expected.as_str()), "{tag} with {split:?}");
    }
    assert_eq!(traces.next(), None);
    Ok(())
}

#[test]
fn dense_region_does_not_fill_another_statements_holes() -> Result<()> {
    // B fills the middle of the time scan. A still needs its two residues,
    // the exclusion at -2, and just one callback where both clauses hold.
    // C has a constant envelope but can disappear entirely at runtime.
    let problem: Problem = "domain=[N]->{\
        A[i]:-13<=i<=7 and (i-N)%4=1 and i!=-2;\
        A[i]:-7<=i<=10 and i%3=1 and i!=-2;\
        B[i]:-5<=i<=4;\
        C[i]:-9<=i<=6 and i>=N and N<=0\
    }"
    .parse()?;
    let schedule = problem.check_clock(clock(1, [("C", 1), ("B", 0), ("A", 0)]))?;
    check_traces(&schedule, "holes", &[-11, -4, -1, 0, 1, 5, 13, 1 << 40])
}

#[test]
fn tiled_negative_clock_keeps_integrality_and_fiber_order() -> Result<()> {
    // Each statement occupies a different parity of the shared time axis.
    // The two A coordinates coincide at i = -1 and reverse order there.
    // A nonintegral solution for B must produce no callback.
    let problem: Problem = "domain=[N]->{\
        A[i,j]:-7<=i<=5 and j=i+2;\
        A[i,j]:-7<=i<=5 and j=-i;\
        B[i,j]:-6<=i<=7 and 2*j=i+N and (j-i)%3!=2\
    }"
    .parse()?;
    let schedule = problem.check_clock(clock(-2, [("B", 0), ("A", 1)]))?;
    let tiled = schedule.edit(&[Edit::Tile { path: vec![], sizes: vec![3] }])?;
    check_traces(&tiled, "parity", &[-11, -4, -1, 0, 1, 5, 13, 1 << 40])
}

#[test]
fn a_prefix_with_one_statement_is_one_region_of_any_length() -> Result<()> {
    // Adjacent ticks with only A share one body. Clipping by N still applies
    // when N falls before, inside or just past that prefix.
    for (tag, start) in [("prefix", -4), ("long-prefix", -400)] {
        let problem: Problem =
            format!("domain=[N]->{{A[i]:{start}<=i<N; B[i]:-1<=i<N}}").parse()?;
        let schedule = problem.check_clock(clock(1, [("A", 0), ("B", 0)]))?;
        assert_eq!(schedule.lower(&Values::new(), Split::Ordered)?.len(), 2);
        assert_eq!(schedule.lower(&Values::new(), Split::Whole)?.len(), 1);
        check_traces(&schedule, tag, &[start - 1, start, start + 1, -2, -1, 0, 2])?;
    }
    Ok(())
}

#[test]
fn a_time_without_a_floor_form_is_checked_but_not_lowered() -> Result<()> {
    let problem: Problem = "domain={A[i]:0<=i<8}\nstep={A[i]->A[i+2]}".parse()?;
    let schedule = Schedule::from_map(problem, &"{A[i]->[i%2,i]:0<=i<8}".parse()?)?;
    assert!(schedule.guarantees(&"{A[i]->A[i+2]:0<=i<6; A[6]->A[1]}".parse()?)?);
    for split in [Split::Ordered, Split::Whole] {
        assert!(matches!(schedule.lower(&Values::new(), split), Err(Error::Unsupported(_))));
    }
    assert!(matches!(schedule.rust(), Err(Error::Unsupported(_))));
    Ok(())
}

#[test]
fn overlapping_clock_pieces_that_agree_run_each_instance_once() -> Result<()> {
    for (tag, clock) in [
        ("cases", "{ A[i] -> [i] : i >= 0; A[i] -> [0] : i <= 0 }"),
        ("floors", "{ A[i] -> [floor(i/2)] : -3 <= i; A[i] -> [floor(i/2)] : i < 0 }"),
    ] {
        let problem: Problem = "domain={A[i]:-3<=i<=2}".parse()?;
        let clock = clock.parse::<Relation>()?.restrict_domain(problem.domain())?;
        let schedule = Schedule::new(problem, Times::from_maps([&clock])?, Notes::default())?;
        assert_eq!(schedule.times().entries().count(), 1);
        check_traces(&schedule, tag, &[0])?;
    }
    Ok(())
}

#[test]
fn tail_ranks_decide_equal_levels_against_the_note_order() -> Result<()> {
    let problem: Problem = "domain={A[i]:0<=i<3; B[i]:0<=i<3}\nread={B[i]->A[i]}".parse()?;
    let level = |value| Level { value, divisor: 1.into(), unordered: false };
    let entries = problem.domain().spaces().map(|space| {
        let statement = format!("{{ {}[i] }}", space.name()).parse()?;
        let active = problem.domain().intersection(&statement)?;
        let (i, rank) = (Index::Coordinate(0).affine(), i32::from(space.name() == Name::from("A")));
        let levels = [i.clone(), Affine::constant(rank), i].map(level);
        Entry::new(space.clone(), &active, levels.into(), vec![], 1)
    });
    let times = Times::new(entries.collect::<icosa::Result<Vec<_>>>()?)?;
    let notes = Notes { order: vec!["A".into(), "B".into()], ..Notes::default() };
    let schedule = Schedule::new(problem.clone(), times, notes)?;
    let map = schedule.map()?;
    assert!(Times::from_maps([&map])?.guarantees(problem.rules()[0].pairs())?);
    let plan = schedule.instantiate(&Values::new(), 6)?;
    let trace: Vec<_> =
        plan.plan().0.iter().flat_map(Step::points).map(ToString::to_string).collect();
    assert_eq!(trace, ["B[0]", "A[0]", "B[1]", "A[1]", "B[2]", "A[2]"]);
    check_traces(&schedule, "tail", &[0])
}
