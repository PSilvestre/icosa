use icosa::schedule::{Clock, Step};
use icosa::{
    Edit, Problem, Schedule, Set, Solver, Values,
    schedule::{Form, LoopNode, Loops, Shape, SharedOptions, outline},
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

const KERNEL_DRIVER: &str = r#"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <inttypes.h>
typedef int (*lookup_fn)(void *, const char *, int64_t *);
typedef void (*emit_fn)(void *, const char *, const int64_t *, size_t, const int64_t *, size_t);
typedef void (*launch_fn)(void *, size_t, const int64_t *, size_t, const int64_t *, size_t);
int host(void *, lookup_fn, emit_fn, launch_fn);
int kernel(void *, lookup_fn, emit_fn);
static const char *const names[] = {NAMES};
struct context {
    int64_t n;
    const int64_t *arguments;
    size_t count;
};
static int lookup(void *ctx, const char *name, int64_t *value) {
    struct context *context = ctx;
    if (!strcmp(name, "N")) {
        *value = context->n;
        return 1;
    }
    for (size_t i = 0; i < context->count; ++i) {
        if (!strcmp(name, names[i])) {
            *value = context->arguments[i];
            return 1;
        }
    }
    return 0;
}
static void emit(void *ctx, const char *name, const int64_t *xs, size_t n, const int64_t *values,
                 size_t count) {
    (void)ctx;
    if (n != 2 || count != 2) abort();
    printf("%s[%" PRId64 ",%" PRId64 "] %" PRId64 " %" PRId64 "\n", name, xs[0], xs[1], values[0],
           values[1]);
}
static void launch(void *ctx, size_t number, const int64_t *arguments, size_t n,
                   const int64_t *values, size_t count) {
    struct context context = {((struct context *)ctx)->n, arguments, n};
    if (number != 0 || count != 1) abort();
    printf("launch %" PRId64 "\n", values[0]);
    if (kernel(&context, lookup, emit)) abort();
}
int main(int argc, char **argv) {
    struct context context = {argc > 1 ? strtoll(argv[1], NULL, 10) : 0, NULL, 0};
    return host(&context, lookup, emit, launch);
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
    link(&[emit(nodes, options)? + &DRIVER.replace("icosa_run", options.name)], tag, flags)
}

/// Compile each source as its own unit.
fn link(sources: &[String], tag: &str, flags: &[&str]) -> Result<PathBuf> {
    let path = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("scan-{tag}"));
    let mut build = Command::new(std::env::var("CC").unwrap_or_else(|_| "cc".into()));
    build.args(["-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-fsanitize=undefined"]);
    build.arg("-fno-sanitize-recover=all").args(flags);
    for (k, source) in sources.iter().enumerate() {
        let file = path.with_extension(format!("{k}.c"));
        fs::write(&file, source)?;
        build.arg(file);
    }
    let build = build.arg("-o").arg(&path).output()?;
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
fn threads_share_a_loop_over_several_ranges() -> Result<()> {
    let p: Problem = "domain=[N]->{A[i]:0<=i<N; B[i]:2N<=i<=4N and i%2=0}".parse()?;
    let order = "[N]->{A[i]->[i]:0<=i<N; B[i]->[i]:2N<=i<=4N and i%2=0}".parse()?;
    let schedule = Schedule::from_map(p, &order)?;
    let mut nodes = schedule.lower(&Set::universe(), &whole())?;
    schedule.mark_parallel(&mut nodes)?;
    let options = Options { openmp: true, ..Options::default() };
    assert_eq!(emit(&nodes, &options)?.matches("#pragma omp parallel for").count(), 1);
    let (code, mut calls) = run(&build(&nodes, &options, "parallel-union", &["-fopenmp"])?, 6)?;
    calls.sort();
    let mut expected: Vec<_> = (0..6).map(|i| format!("A[{i}]")).collect();
    expected.extend((12..=24).step_by(2).map(|i| format!("B[{i}]")));
    expected.sort();
    assert_eq!((code, calls), (Some(0), expected));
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

/// Tiles as kernels: the host launches each one with its size, and each call has a slot.
#[test]
fn a_host_and_its_kernels_match_the_checked_plan() -> Result<()> {
    let p: Problem = "domain=[N]->{S[i,j]:0<=i,j<N}".parse()?;
    let order = "[N]->{S[i,j]->[i,j]:0<=i,j<N}".parse()?;
    let tile = Edit::Tile { path: vec![], sizes: vec![4, 3] };
    let schedule = Schedule::from_map(p, &order)?.edit(&[tile])?;
    let shape = Shape::default()
        .form(Loops::at(2), Form::Mark("tile".into()))
        .index("slot", "[N]->{S[i,j]->[i%2,N-j]}".parse()?)
        .index("rows", "[N]->{tile[a,b]->[4]:4a+4<=N; tile[a,b]->[N-4a]:4a+4>N}".parse()?);
    let nodes = schedule.lower(&"[N]->{:N<10}".parse()?, &shape)?;
    let (host, kernels) = outline(nodes, "tile");
    assert_eq!(kernels.len(), 1);
    let mut sources = vec![emit(&host, &Options { name: "host", ..Options::default() })?];
    sources.push(emit(&kernels[0].body, &Options { name: "kernel", ..Options::default() })?);
    let names = kernels[0].parameters.iter().map(|(_, name)| format!("{:?}", name.to_string()));
    let names: Vec<_> = names.collect();
    sources.push(KERNEL_DRIVER.replace("NAMES", &names.join(", ")));
    let path = link(&sources, "kernels", &[])?;
    for n in [-3, 0, 1, 5, 9] {
        let plan = schedule.instantiate(&Values::from([("N".into(), n.into())]), 4096)?;
        let mut expected = Vec::new();
        let mut last = None;
        for point in plan.plan().0.iter().flat_map(Step::points) {
            let x: Vec<i64> = point.coordinates.iter().map(|x| x.try_into().unwrap()).collect();
            let tile = Some((x[0] / 4, x[1] / 3));
            if last != tile {
                expected.push(format!("launch {}", (n - x[0] / 4 * 4).min(4)));
                last = tile;
            }
            expected.push(format!("S[{},{}] {} {}", x[0], x[1], x[0] % 2, n - x[1]));
        }
        assert_eq!(run(&path, n)?, (Some(0), expected), "N = {n}");
    }
    for n in [10, i64::MAX] {
        assert_eq!(run(&path, n)?, (Some(3), vec![]), "N = {n} is outside the context");
    }
    Ok(())
}
