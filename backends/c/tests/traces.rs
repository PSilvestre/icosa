use icosa::schedule::{Clock, Step};
use icosa::{Edit, Problem, Schedule, SharedOptions, Solver, Split, Values};
use std::{fs, path::PathBuf, process::Command};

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
    printf("%s[", name);
    for (size_t i = 0; i < n; ++i) printf("%s%" PRId64, i ? "," : "", xs[i]);
    puts("]");
}
int main(int argc, char **argv) {
    return icosa_run(argc > 1 ? argv[1] : NULL, lookup, emit);
}
"#;

fn shared(problem: &Problem) -> icosa::Result<Schedule> {
    problem.solve(&Solver::Shared(SharedOptions::default()))
}

fn compile(schedule: &Schedule, split: Split, tag: &str) -> Result<PathBuf> {
    let path = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("scan-{tag}"));
    let c = icosa_c::emit(&schedule.lower(&Values::new(), split)?)?;
    fs::write(path.with_extension("c"), c + DRIVER)?;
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
        .arg(path.with_extension("c"))
        .arg("-o")
        .arg(&path)
        .output()?;
    assert!(build.status.success(), "{}", String::from_utf8_lossy(&build.stderr));
    Ok(path)
}

fn compare(schedule: &Schedule, tag: &str) -> Result<()> {
    let ordered = compile(schedule, Split::Ordered, tag)?;
    let whole = compile(schedule, Split::Whole, &format!("{tag}-whole"))?;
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
            let run = Command::new(path).arg(n.to_string()).output()?;
            assert!(run.status.success(), "{}", String::from_utf8_lossy(&run.stderr));
            assert_eq!(String::from_utf8(run.stdout)?.lines().collect::<Vec<_>>(), expected);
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
    let path = compile(&shared(&p)?, Split::Ordered, "errors")?;
    for (arg, code) in [(None, 1), (Some(i64::MAX), 2), (Some(i64::MIN), 2)] {
        let run = Command::new(&path).args(arg.map(|n| n.to_string())).output()?;
        assert_eq!(run.status.code(), Some(code));
        assert!(run.stdout.is_empty());
    }
    Ok(())
}
