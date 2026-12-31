use icosa::schedule::{Clock, Step};
use icosa::{
    Edit, Problem, Schedule, Set, Solver, Values,
    schedule::{Form, LoopNode, Loops, Shape, SharedOptions},
};
use icosa_c::{Options, emit};
use std::path::{Path, PathBuf};
use std::{fs, process::Command};

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

const DRIVER: &str = r#"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <inttypes.h>
static int lookup(void *ctx, const char *name, int64_t *value) {
    if (!ctx || strcmp(name, "N")) return 0;
    *value = strtoll(ctx, NULL, 10);
    return 1;
}
static void emit(void *ctx, const char *name, const int64_t *xs, size_t n) {
    (void)ctx;
#ifdef _OPENMP
#pragma omp critical
#endif
    {
        printf("%s[", name);
        for (size_t i = 0; i < n; ++i) printf("%s%" PRId64, i ? "," : "", xs[i]);
        puts("]");
    }
}
int main(int argc, char **argv) {
    return icosa_run(argc > 1 ? argv[1] : NULL, lookup, emit);
}
"#;

/// One loop for each level.
fn whole() -> Shape {
    Shape::default().form(Loops::all(), Form::Whole)
}

fn shared(problem: &Problem) -> icosa::Result<Schedule> {
    problem.solve(&Solver::Shared(SharedOptions::default()))
}

fn compile(schedule: &Schedule, shape: &Shape, tag: &str) -> Result<PathBuf> {
    build(&schedule.lower(&Set::universe(), shape)?, &Options::default(), tag, &[])
}

fn build(nodes: &[LoopNode], options: &Options<'_>, tag: &str, flags: &[&str]) -> Result<PathBuf> {
    let path = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("scan-{tag}"));
    let driver = DRIVER.replace("icosa_run", options.name);
    fs::write(path.with_extension("c"), emit(nodes, options)? + &driver)?;
    let build = Command::new(std::env::var("CC").unwrap_or_else(|_| "cc".into()))
        .args([
            "-std=c11",
            "-O2",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-fsanitize=undefined",
            "-fno-sanitize-recover=all",
        ])
        .args(flags)
        .arg(path.with_extension("c"))
        .arg("-o")
        .arg(&path)
        .output()?;
    assert!(build.status.success(), "{}", String::from_utf8_lossy(&build.stderr));
    Ok(path)
}

/// The exit code and the calls for N = `n`.
fn run(path: &Path, n: i64) -> Result<(Option<i32>, Vec<String>)> {
    let run = Command::new(path).arg(n.to_string()).output()?;
    let calls = String::from_utf8(run.stdout)?.lines().map(str::to_owned).collect();
    Ok((run.status.code(), calls))
}

fn compare(schedule: &Schedule, tag: &str) -> Result<()> {
    let ordered = compile(schedule, &Shape::default(), tag)?;
    let whole = compile(schedule, &whole(), &format!("{tag}-whole"))?;
    for n in [-7, -1, 0, 1, 5, 8] {
        let params = Values::from([("N".into(), n.into())]);
        let plan = schedule.instantiate(&params, 4096)?;
        let expected = plan
            .plan()
            .0
            .iter()
            .flat_map(Step::points)
            .map(ToString::to_string)
            .collect::<Vec<_>>();
        for path in [&ordered, &whole] {
            assert_eq!(run(path, n)?, (Some(0), expected.clone()));
        }
    }
    Ok(())
}

#[test]
fn scans_match_checked_plans() -> Result<()> {
    let p: Problem =
        "domain=[N]->{S[i,t]:-9<=i<N and exists(q:256q<=i+1<256q+256 and 0<=t<=i+2-256q)}"
            .parse()?;
    let order = vec![("S".into(), 0)];
    compare(&p.check_clock(Clock { coefficients: vec![1, 0], order })?, "window")?;
    for (tag, problem) in [
        (
            "union",
            "domain=[N]->{A[i]:-3<=i<N and i%3!=1; A[i]:0<=i<N; B[i]:-1<=i<N}\ndata={A[i]->B[i]}",
        ),
        ("sparse", "domain=[N]->{S[i]:-3000009<=i<=3000009 and (i-N)%1000003=0}"),
        (
            "mixed",
            "domain=[N]->{S[i,j]:-21<=i<N and -12<=j<=15 and (i-N)%4=1 and (2*j-i)%5=0 and (j-N)%2=1}",
        ),
        ("scalar", "domain={A[]}"),
    ] {
        let p: Problem = problem.parse()?;
        compare(&shared(&p)?, tag)?;
    }
    let p: Problem = "domain=[N]->{S[i,j]:-2<=i<N and -2<=j<N}
        deps={S[i,j]->S[i,j+1]; S[i,j]->S[i+1,j-1]}"
        .parse()?;
    let tile = Edit::Tile { path: vec![], sizes: vec![3, 2] };
    compare(&p.solve(&Solver::default())?.edit(&[tile])?, "tiles")
}

#[test]
fn missing_inputs_and_overflow_stop_before_emission() -> Result<()> {
    let p: Problem = "domain=[N]->{S[i]:i=2*N}".parse()?;
    let path = compile(&shared(&p)?, &Shape::default(), "errors")?;
    for (arg, code) in [(None, 1), (Some(i64::MAX), 2), (Some(i64::MIN), 2)] {
        let run = Command::new(&path).args(arg.map(|n| n.to_string())).output()?;
        assert_eq!(run.status.code(), Some(code));
        assert_eq!(run.stdout, b"");
    }
    Ok(())
}

#[test]
fn an_overflow_in_a_later_loop_stops_before_the_first_call() -> Result<()> {
    let p: Problem = "domain=[N]->{S[i]:0<=i<=1 and N>=0; T[j]:j=3*N and N>=0}
        d={S[i]->T[j]}"
        .parse()?;
    let path = compile(&shared(&p)?, &Shape::default(), "late-overflow")?;
    assert_eq!(run(&path, 2)?, (Some(0), vec!["S[0]".into(), "S[1]".into(), "T[6]".into()]));
    assert_eq!(run(&path, i64::MAX / 3 + 1)?, (Some(2), vec![]));
    Ok(())
}

#[test]
fn a_scan_reaches_the_ends_of_the_integer_range() -> Result<()> {
    let max = i64::MAX;
    let p: Problem = "domain=[N]->{S[i]:N-2<=i<=N; T[i]:i=N and N%2=1}".parse()?;
    let schedule = shared(&p)?;
    let plan = schedule.instantiate(&Values::from([("N".into(), max.into())]), 16)?;
    let expected: Vec<_> =
        plan.plan().0.iter().flat_map(Step::points).map(ToString::to_string).collect();
    for (shape, tag) in [(Shape::default(), "last"), (whole(), "last-whole")] {
        assert_eq!(run(&compile(&schedule, &shape, tag)?, max)?, (Some(0), expected.clone()));
    }

    let p: Problem =
        format!("domain={{A[i]:{}<=i<={}; B[i]:{}<=i<={max}}}", -max, 1 - max, max - 1).parse()?;
    let order = vec![("A".into(), 0), ("B".into(), 0)];
    let schedule = p.check_clock(Clock { coefficients: vec![1], order })?;
    let path = compile(&schedule, &whole(), "opposite")?;
    let expected = [("A", -max), ("A", 1 - max), ("B", max - 1), ("B", max)];
    let expected = expected.map(|(name, i)| format!("{name}[{i}]"));
    assert_eq!(run(&path, 0)?, (Some(0), expected.to_vec()));
    Ok(())
}

#[test]
fn only_a_proved_level_gets_a_pragma() -> Result<()> {
    let p: Problem = "domain=[N]->{S[i,j]:0<=i<N and 0<=j<64}\nnext={S[i,j]->S[i+1,j]}".parse()?;
    let order = "[N]->{S[i,j]->[i,j]:0<=i<N and 0<=j<64}".parse()?;
    let schedule = Schedule::from_map(p, &order)?;
    let mut nodes = schedule.lower(&Set::universe(), &Shape::default())?;
    let options = Options { openmp: true, ..Options::default() };
    assert!(!emit(&nodes, &options)?.contains("#pragma"));
    schedule.mark_parallel(&mut nodes)?;
    assert!(!emit(&nodes, &Options::default())?.contains("#pragma"));
    let code = emit(&nodes, &options)?;
    let (outer, inner) = code.split_once("#pragma omp parallel for\n").expect("a pragma");
    assert!(outer.contains("for (int64_t x0") && !outer.contains("for (int64_t x1"), "{code}");
    assert!(inner.trim_start().starts_with("for (int64_t x1"), "{code}");
    assert!(!inner.contains("#pragma"), "{code}");

    let path = build(&nodes, &options, "parallel", &["-fopenmp"])?;
    let (code, calls) = run(&path, 5)?;
    assert_eq!((code, calls.len()), (Some(0), 5 * 64));
    for (i, row) in calls.chunks(64).enumerate() {
        let mut row = row.to_vec();
        row.sort();
        let mut expected: Vec<_> = (0..64).map(|j| format!("S[{i},{j}]")).collect();
        expected.sort();
        assert_eq!(row, expected);
    }
    Ok(())
}

#[test]
fn the_body_of_a_loop_alone_has_no_parameter_limit() -> Result<()> {
    let p: Problem = "domain=[N]->{S[i,j]:0<=i<N and 0<=j<=i}".parse()?;
    let schedule = Schedule::from_map(p, &"[N]->{S[i,j]->[i,j]:0<=j<=i<N}".parse()?)?;
    let nodes = schedule.lower(&Set::universe(), &Shape::default())?;
    assert!(LoopNode::parameter_limit(&nodes).is_some());
    let mut part = &nodes[..];
    while let [LoopNode::If { body, .. }] = part {
        part = body;
    }
    let [LoopNode::Scan { body, .. }] = part else { panic!("expected one outer loop") };
    assert_eq!(LoopNode::parameter_limit(body), None);
    Ok(())
}

#[test]
fn a_caller_names_the_function() -> Result<()> {
    let p: Problem = "domain=[N]->{S[i]:0<=i<N}".parse()?;
    let nodes = shared(&p)?.lower(&Set::universe(), &Shape::default())?;
    let named = |name| Options { name, ..Options::default() };
    assert_eq!(run(&build(&nodes, &named("scan_2"), "named", &[])?, 1)?.1, ["S[0]"]);
    for wrong in [
        "",
        "2d",
        "_run",
        "a-b",
        "\u{e9}",
        "while",
        "icosa_mod",
        "uint64_t",
        "NULL",
        "asm",
        "offsetof",
        "SIZE_MAX",
        "PTRDIFF_MIN",
        "WCHAR_MAX",
    ] {
        assert!(emit(&nodes, &named(wrong)).is_err(), "{wrong}");
    }
    Ok(())
}
