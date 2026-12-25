//! The command line tool.
use icosa::{
    AffineOptions, Case, Fusion, Goals, Problem, Request, Schedule, SharedOptions, Solver, Values,
};
use serde_json::Value;
use std::io::Write;
use std::process::{Command, Stdio};

/// A saved solve without limits.
fn save(problem: &Problem, solver: Solver) -> icosa::Result<String> {
    Case::new(problem.clone(), solver, &Request::default()).to_json()
}

fn value(text: &str) -> Value {
    serde_json::from_str(text).unwrap()
}

#[test]
fn a_saved_solve_accepts_no_override() -> icosa::Result<()> {
    let problem: Problem = include_str!("../../../examples/pipeline.poly").parse()?;
    let text = save(&problem, Solver::default())?;
    for flags in [
        &["--solver", "shared"][..],
        &["--tie-break", "B F"],
        &["--budget", "7"],
        &["--limit", "7"],
        &["--workspace-limit", "7"],
        &["--save", "unused.json"],
    ] {
        assert!(replay(&text, flags, false).contains("outcome = invalid_input"));
    }
    let saved = replay(&text, &["--schedule-map"], true);
    assert!(saved.contains("outcome = checked\nschedule_map = "));
    Ok(())
}

#[test]
fn a_saved_solve_reports_its_workspace_limit() -> icosa::Result<()> {
    let input = "domain={A[i,j]:0<=i<4 and 0<=j<4}\nnext={A[i,j]->A[i+1,j]}";
    let solver = Solver::Pluto(AffineOptions { fusion: Fusion::Joint, ..AffineOptions::default() });
    let request = Request::default().with_workspace_limit(0);
    check_workspace_report(input, &Case::new(input.parse()?, solver, &request).to_json()?);
    Ok(())
}

#[test]
fn a_saved_failure_names_its_outcome() -> icosa::Result<()> {
    let cycle: Problem = "domain={ A[] }\nedge={ A[] -> A[] }".parse()?;
    let shared = || Solver::Shared(SharedOptions::default());
    for (solver, limit, outcome) in [
        (Solver::default(), None, "stalled"),
        (shared(), None, "exhausted"),
        (shared(), Some(0), "limit"),
    ] {
        let text = Case::new(cycle.clone(), solver, &Request::new(limit, None)).to_json()?;
        assert!(replay(&text, &[], false).contains(&format!("outcome = {outcome}\n")));
    }
    Ok(())
}

/// Unordered even and odd instances of `A`.
const SPLIT: &str = r#"{
  "format": 1,
  "icosa": "0.20.0",
  "problem": {
    "domain": "{ A[i] : 0 <= i < 8 }",
    "rules": [{"name": "step", "kind": "before", "pairs": "{ A[i] -> A[i+2] : 0 <= i < 6 }"}]
  },
  "entries": [
    {"map": "{ A[i] -> [0, floor(i/3), i, 0, i] : 0 <= i < 8 and i%2 = 0 }",
     "unordered": [0], "branches": [0], "tail": 3},
    {"map": "{ A[i] -> [1, i, 0, i] : 0 <= i < 8 and i%2 = 1 }",
     "unordered": [0], "branches": [0], "tail": 2}
  ],
  "notes": {
    "order": ["A"],
    "bands": [{"path": [0], "levels": {"start": 1, "end": 3}},
              {"path": [1], "levels": {"start": 1, "end": 2}}],
    "marks": [],
    "anchors": []
  }
}"#;

fn replay(input: &str, args: &[&str], success: bool) -> String {
    let mut child = Command::new(env!("CARGO_BIN_EXE_icosa-replay"))
        .arg("-")
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child.stdin.take().unwrap().write_all(input.as_bytes()).unwrap();
    let output = child.wait_with_output().unwrap();
    assert_eq!(output.status.success(), success, "{output:?}");
    String::from_utf8(output.stdout).unwrap()
}

#[test]
fn ranking_replay_preserves_duplicate_key_errors() {
    let input = include_str!("../data/objectives/pipeline.json");
    let report = value(&replay(input, &[], true));
    assert_eq!(report["winner"], "overlap");
    let repeated = input.replacen(r#""gpu": 1"#, r#""gpu": 2, "gpu": 1"#, 1);
    assert_ne!(input, repeated);
    replay(&repeated, &[], false);
}

#[test]
fn guarded_cases_reproduce_the_schedule_map_and_work() -> icosa::Result<()> {
    for input in [
        include_str!("../../../tests/data/guarded_original.poly"),
        include_str!("../../../tests/data/guarded_nested.poly"),
        include_str!("../../../tests/data/guarded_shared.poly"),
    ] {
        let order = input.lines().next().unwrap().strip_prefix("# tie_break = ").unwrap();
        let problem: Problem = input.parse()?;
        let goals = Goals::new().tie_break(order.split_whitespace());
        let solver = Solver::Pluto(AffineOptions { goals, ..AffineOptions::default() });
        let request = Request::default();
        let expected = request.run(|| problem.solve(&solver)?.map())?;
        let report = replay(input, &["--tie-break", order, "--schedule-map"], true);
        assert!(report.contains(&format!("tie_break = {order}\n")));
        assert!(report.ends_with(&format!("schedule_map = {expected}\n")));
        assert!(report.contains(&format!("work = {}\n", request.total())));
        for (name, count) in request.counts().filter(|&(_, n)| n > 0) {
            assert!(report.contains(&format!("{name} = {count}\n")));
        }
    }
    Ok(())
}

#[test]
fn an_unknown_or_repeated_priority_is_invalid() {
    let input = "domain = { A[]; B[] }";
    assert!(replay(input, &["--tie-break", "B A"], true).contains("tie_break = B A\n"));
    for order in ["B B", "X"] {
        let report = replay(input, &["--tie-break", order], false);
        assert!(report.contains("outcome = invalid_input"));
    }
}

#[test]
fn solver_and_request_limits_are_independent() {
    let input = include_str!("../../../examples/pipeline.poly");
    let report = replay(input, &[], true);
    assert!(report.contains("solver = pluto (default)"));
    assert!(report.contains("tie_break = none (default)"));
    for solver in ["pluto", "feautrier", "auto", "shared"] {
        let report = replay(input, &["--solver", solver], true);
        assert!(report.contains(&format!("solver = {solver}\n")));
        let total: usize =
            report.lines().find_map(|s| s.strip_prefix("work = ")).unwrap().parse().unwrap();
        replay(input, &["--solver", solver, "--limit", &total.to_string()], true);
        let short = (total - 1).to_string();
        let limited = replay(input, &["--solver", solver, "--limit", &short], false);
        assert!(limited.contains(&format!("work = {short}\n")));
        assert!(limited.contains("outcome = limit"));
        assert!(!limited.contains("outcome = checked"));
    }
    let limited = replay(input, &["--solver", "shared", "--budget", "0"], false);
    assert!(limited.contains("budget = 0\n"));
    assert!(limited.contains("outcome = limit"));
}

fn check_workspace_report(input: &str, text: &str) {
    let report = replay(text, &[], false);
    assert!(report.contains("workspace_limit = 0\n"));
    assert!(report.contains("available_bytes = 0\n"));
    assert!(report.contains("outcome = limit\n"));
    let flag = ["--workspace-limit", "1048576"];
    assert!(replay(text, &flag, false).contains("outcome = invalid_input"));
    assert!(replay(input, &flag, true).contains("workspace_limit = 1048576\n"));
}

#[test]
fn explain_observes_native_and_saved_calls_without_changing_their_output() -> icosa::Result<()> {
    let text = "domain={S[i]:0<=i<=5}\nreverse={S[i]->S[i-1]}";
    let json = save(&text.parse()?, Solver::default())?;
    for input in [text, json.as_str()] {
        let baseline = replay(input, &["--bands"], true);
        let trace = replay(input, &["--bands", "--explain"], true);
        let report = explanation(&trace);
        assert_eq!(report["outcome"], "checked");
        assert_eq!(report["carried"][0]["rule"], "reverse");
        let unchanged: Vec<_> = trace
            .lines()
            .filter(|line| {
                !line.starts_with("explanation = ") && !line.starts_with("peak_workspace_bytes = ")
            })
            .collect();
        assert_eq!(unchanged, baseline.lines().collect::<Vec<_>>());
    }
    let limited = replay(text, &["--explain", "--limit", "0"], false);
    assert_eq!(explanation(&limited)["outcome"], "limit");
    assert!(limited.contains("outcome = limit"));
    let stalled = replay("domain={A[]}\nself_edge={A[]->A[]}", &["--explain"], false);
    assert_eq!(explanation(&stalled)["outcome"], "stalled");
    assert!(stalled.contains("outcome = stalled"));
    Ok(())
}

#[test]
fn invalid_options_explain_the_problem_before_reading_input() {
    for (flags, detail) in [
        (&["--explain", "--explain"][..], "duplicate option --explain"),
        (&["--diagnose", "--check-cycle", "30"], "--check-cycle cannot be combined"),
        (&["--budget", "-1"], "--budget expects a nonnegative integer"),
        (&["--budget", "--bands"], "--budget requires a value"),
        (&["--tie-break", " "], "--tie-break expects statement names"),
        (&["--param", "N=x"], "--param expects NAME=INTEGER"),
        (&["--param", "N=4", "--param", "N=7"], "more than once"),
        (&["--param", "N=3"], "--param requires"),
        (&["--diagnostic-budget", "4"], "--diagnostic-budget requires"),
        (&["--solver", "bad"], "unknown scheduler bad"),
        (&["--unknown"], "unknown option"),
    ] {
        let output =
            Command::new(env!("CARGO_BIN_EXE_icosa-replay")).arg("-").args(flags).output().unwrap();
        assert!(!output.status.success());
        assert_eq!(output.stdout, b"");
        let error = String::from_utf8(output.stderr).unwrap();
        assert!(error.starts_with("usage:") && error.contains(detail), "{error}");
    }
}

fn explanation(text: &str) -> Value {
    let report = text.lines().find_map(|line| line.strip_prefix("explanation = ")).unwrap();
    serde_json::from_str(report).unwrap()
}

#[test]
fn automatic_replay_preserves_both_searches() -> icosa::Result<()> {
    let flags = ["--solver", "auto", "--bands", "--explain"];
    let tied = [flags.as_slice(), &["--tie-break", "A B"]].concat();
    for (text, ties, flags, checked) in [
        (
            include_str!("../../../tests/data/affine_retry.poly"),
            &["A", "B"][..],
            tied.as_slice(),
            true,
        ),
        (include_str!("../../../tests/data/join_cycle.poly"), &[], &flags, false),
    ] {
        let goals = Goals::new().tie_break(ties.iter().copied());
        let json = save(
            &text.parse()?,
            Solver::Auto(AffineOptions { goals, ..AffineOptions::default() }),
        )?;
        let direct = replay(text, flags, checked);
        let saved = replay(&json, &["--bands", "--explain"], checked);
        let trace = explanation(&direct);
        assert_eq!(trace, explanation(&saved));
        assert_eq!(trace["solver"], "auto");
        let attempts = trace["attempts"].as_array().unwrap();
        let split = attempts.partition_point(|a| a["solver"] == "pluto");
        assert!((1..attempts.len()).contains(&split));
        assert_eq!(attempts[split - 1]["outcome"], "stalled");
        assert!(attempts[split..].iter().all(|a| a["solver"] == "feautrier"));
        assert_eq!(trace["outcome"], if checked { "checked" } else { "stalled" });
    }
    Ok(())
}

#[test]
fn the_cycle_probe_tests_only_the_requested_binding() -> icosa::Result<()> {
    let text = "domain=[N]->{A[]:N>=0}\nback=[N]->{A[]->A[]:N=1}";
    let json = save(&text.parse()?, Solver::default())?;
    for input in [text, json.as_str()] {
        let run = |binding| replay(input, &["--check-cycle", "8", "--param", binding], false);
        let cycle = run("N=1");
        assert!(cycle.contains("cycle_check = cycle\n"));
        assert!(cycle.contains("(back)"));
        assert!(cycle.contains("outcome = stalled"));
        assert!(run("N=0").contains("cycle_check = acyclic"));
        assert!(
            replay(input, &["--check-cycle", "8"], false).contains("cycle_check = inconclusive")
        );
    }
    Ok(())
}

#[test]
fn the_join_and_window_require_a_concrete_three_edge_cycle() -> icosa::Result<()> {
    let source = include_str!("../../../tests/data/join_cycle.poly");
    let problem: Problem = source.parse()?;
    let cycle = problem.diagnose_cycle(&Values::new(), 32)?.unwrap();
    assert_eq!(cycle.witnesses().len(), 3);
    assert_eq!(cycle.rules().len(), 3);
    for solver in ["pluto", "feautrier", "auto"] {
        let log = replay(source, &["--solver", solver, "--check-cycle", "32", "--explain"], false);
        assert_eq!(explanation(&log)["outcome"], "stalled");
        assert!(log.contains("cycle_check = cycle"));
        assert_eq!(log.lines().filter(|s| s.starts_with("edge = ")).count(), 3);
    }
    let legal: Problem =
        source.replace("Produce[3] -> Read[i]", "Produce[i] -> Read[i]").parse()?;
    assert!(legal.diagnose_cycle(&Values::new(), 32)?.is_none());
    Ok(())
}

#[test]
fn symbolic_replay_observes_native_and_saved_failures() -> icosa::Result<()> {
    let text = "domain=[N]->{A[]}\nback=[N]->{A[]->A[]:N=1}";
    let json = save(&text.parse()?, Solver::default())?;
    for input in [text, json.as_str()] {
        let plain = replay(input, &[], false);
        let diag = replay(input, &["--diagnose"], false);
        let evidence = "diagnosis = cycle\nparameter = N=1\nedge = A[] -> A[] (back)\n";
        assert!(diag.contains(evidence));
        assert_eq!(plain, diag.replace(evidence, ""));
        let clear = replay(input, &["--diagnose", "--param", "N=2"], false);
        assert_eq!(plain, clear.replace("diagnosis = acyclic\n", ""));
        let limited = replay(input, &["--diagnose", "--diagnostic-budget", "0"], false);
        assert_eq!(plain, limited.replace("diagnosis = inconclusive\n", ""));
    }
    Ok(())
}

#[test]
fn a_checked_clock_and_a_cycle_proof_use_independent_budgets() {
    let legal = "domain={A[i]}\nnext={A[i]->A[i+1]}";
    let diag = replay(legal, &["--diagnose", "--diagnostic-budget", "0"], true);
    assert!(diag.contains("diagnosis = acyclic\n"));
    assert_eq!(replay(legal, &[], true), diag.replace("diagnosis = acyclic\n", ""));
    let interrupted = replay(
        include_str!("../../../tests/data/join_cycle.poly"),
        &["--limit", "0", "--diagnose"],
        false,
    );
    assert!(interrupted.contains("outcome = limit"));
    assert!(interrupted.contains("diagnosis = cycle"));
    assert!(interrupted.contains("work = 0\n"));
}

#[test]
fn reduce_saves_a_new_solve_without_overwriting() {
    let input = include_str!("../../../tests/data/join_cycle.poly");
    let file = std::env::temp_dir().join(format!("icosa-reduced-{}.json", std::process::id()));
    let path = file.to_str().unwrap();
    let diag = replay(input, &["--reduce", path], false);
    assert!(diag.contains(&format!("reduced = {path}")));
    let saved = std::fs::read_to_string(&file).unwrap();
    let other = "domain={A[]}\nback={A[]->A[]}";
    assert!(!replay(other, &["--reduce", path], false).contains("reduced ="));
    assert_eq!(std::fs::read_to_string(&file).unwrap(), saved);
    std::fs::remove_file(file).unwrap();
    let verified = replay(&saved, &["--check-cycle", "3"], false);
    assert!(verified.contains("cycle_check = cycle"));
    assert_eq!(verified.matches("edge = ").count(), 3);
}

#[test]
fn a_schedule_file_replays_without_a_search() -> icosa::Result<()> {
    let map = Schedule::from_json(SPLIT)?.map()?;
    let report = replay(SPLIT, &["--bands", "--schedule-map"], true);
    assert!(report.starts_with("outcome = checked\nbands = [1, 1]\n"), "{report}");
    assert!(report.ends_with(&format!("schedule_map = {map}\n")));
    for flags in [&["--explain"][..], &["--diagnose"], &["--solver", "auto"]] {
        assert!(replay(SPLIT, flags, false).contains("outcome = invalid_input"));
    }
    let mut broken = value(SPLIT);
    broken["entries"][1]["map"] = "{A[i]->[1,-i,0,i]:0<=i<8 and i%2=1}".into();
    assert!(replay(&broken.to_string(), &[], false).contains("outcome = violation"));
    Ok(())
}
