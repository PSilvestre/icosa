use crate::nm;
use icosa::{
    Case, Edit, Error, Fusion, Goals, Kind, LimitReason, Pluto, Problem, Relation, Request,
    Schedule, SharedOptions, Solver, Values,
};
use serde_json::{Value, json};
use std::io::Write;
use std::process::{Command, Stdio};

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

/// A saved solve without limits.
fn save(problem: &Problem, solver: Solver) -> icosa::Result<String> {
    Case::new(problem.clone(), solver, &Request::default()).to_json()
}

fn value(text: &str) -> Value {
    serde_json::from_str(text).unwrap()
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
fn a_solver_name_selects_its_default_options() -> icosa::Result<()> {
    for name in ["auto", "pluto", "feautrier", "shared"] {
        let mut solver = Solver::named(name)?;
        assert_eq!((solver.name(), solver.budget()), (name, 100_000));
        *solver.budget_mut() = 7;
        assert_eq!(value(&save(&"domain={A[]}".parse()?, solver)?)["solver"][name]["budget"], 7);
    }
    assert!(matches!(Solver::named("family"), Err(Error::Invalid(_))));
    Ok(())
}

#[test]
fn guarded_cases_reproduce_the_schedule_map_and_work() -> icosa::Result<()> {
    for input in [
        include_str!("../data/guarded_original.poly"),
        include_str!("../data/guarded_nested.poly"),
        include_str!("../data/guarded_shared.poly"),
    ] {
        let order = input.lines().next().unwrap().strip_prefix("# tie_break = ").unwrap();
        let problem: Problem = input.parse()?;
        let goals = Goals::new().tie_break(order.split_whitespace());
        let solver = Solver::Pluto(Pluto { goals, ..Pluto::default() });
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
    let input = include_str!("../../examples/pipeline.poly");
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

#[test]
fn a_saved_solve_keeps_rule_scope_order_and_work() -> icosa::Result<()> {
    let problem: Problem = "domain=[N]->{n9[i]:0<=i<N; R[i]:0<=i<N}
        read = {n9[i] -> R[i]}
        next = {n9[i] -> n9[i+1]}
        reuse = {n9[i] ~ R[i]}"
        .parse()?;
    let goals = Goals::new()
        .align("{n9[0]->R[0]; n9[100]->R[100]}".parse()?)
        .lifetime([("read", 3)])
        .parallel([("next", 2)])
        .tier([("align", 1), ("reuse", 5)])
        .tie_break(["R", "n9"]);
    let affine = Pluto {
        goals: goals.clone(),
        fusion: Fusion::Separate,
        max_coefficient: Some(3),

        max_offset: 7,
        parametric: false,

        budget: 12345,
    };
    let shared = SharedOptions {
        goals,
        coefficients: vec![vec![1], vec![2]],
        max_offset: 2,
        ..SharedOptions::default()
    };
    let params = Values::from([("N".into(), 4.into())]);
    for solver in [
        Solver::Pluto(affine.clone()),
        Solver::Feautrier(affine.clone()),
        Solver::Auto(affine),
        Solver::Shared(shared),
    ] {
        let case = Case::new(problem.clone(), solver, &Request::new(Some(500_000), None));
        let saved = Case::from_json(&case.to_json()?)?;
        assert_eq!((saved.limit, saved.workspace_limit), (Some(500_000), None));
        assert_eq!(saved.to_json()?, case.to_json()?);
        let run = |case: &Case| {
            let request = case.request();
            let (schedule, map, bands) = request.run(|| {
                let schedule = case.problem.solve(&case.solver)?;
                let (map, bands) = (schedule.map()?, schedule.bands()?);
                Ok((schedule, map, bands))
            })?;
            let plan = schedule.instantiate(&params, 11)?.plan().clone();
            let counts: Vec<_> = request.counts().collect();
            icosa::Result::Ok((schedule, map, bands, plan, counts))
        };
        let (_, map, bands, plan, counts) = run(&case)?;
        let actual = run(&saved)?;
        assert!(actual.1.is_equal(&map)?);
        assert!(actual.0.guarantees(&problem.channel(Kind::Before))?);
        assert_eq!((actual.2, actual.3, actual.4), (bands, plan, counts));
        assert!(saved.solve()?.map()?.is_equal(&map)?);
    }
    Ok(())
}

fn assert_rejected(file: &Value) {
    let result = Case::from_json(&file.to_string());
    assert!(matches!(result, Err(Error::Invalid(_))), "{result:?}\n{file:#}");
}

/// Without any one field, or with one more, each object at `places` makes the file invalid.
fn check_fields(file: &Value, places: &[&str], reject: impl Fn(&Value)) {
    for place in places {
        let fields = file.pointer(place).unwrap().as_object().unwrap();
        for field in fields.keys() {
            let mut bad = file.clone();
            bad.pointer_mut(place).unwrap().as_object_mut().unwrap().remove(field);
            reject(&bad);
        }
        let mut bad = file.clone();
        bad.pointer_mut(place).unwrap()["extra"] = 1.into();
        reject(&bad);
    }
}

#[test]
fn a_saved_solve_rejects_missing_and_unknown_fields_and_overrides() -> icosa::Result<()> {
    let problem: Problem = include_str!("../../examples/pipeline.poly").parse()?;
    let goals = Goals::new().near("{F[3]->B[0]}".parse()?);
    let text = save(&problem, Solver::Pluto(Pluto { goals, ..Pluto::default() }))?;
    let file = value(&text);
    assert_eq!((&file["limit"], &file["workspace_limit"]), (&Value::Null, &Value::Null));
    let pluto = ["", "/problem", "/problem/rules/0", "/solver/pluto", "/solver/pluto/goals"];
    check_fields(&file, &pluto, assert_rejected);
    let shared = value(&save(&problem, Solver::Shared(SharedOptions::default()))?);
    check_fields(&shared, &["/solver/shared", "/solver/shared/goals"], assert_rejected);
    let mut unknown = file.clone();
    unknown["solver"] = json!({"family": file["solver"]["pluto"]});
    assert_rejected(&unknown);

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

/// The file with a copy of the first item of the list at `place`.
fn repeat(file: &Value, place: &str) -> Value {
    let mut file = file.clone();
    let list = file.pointer_mut(place).unwrap().as_array_mut().unwrap();
    list.push(list[0].clone());
    file
}

#[test]
fn a_saved_solve_rejects_repeated_and_unknown_names() -> icosa::Result<()> {
    let problem: Problem = include_str!("../../examples/pipeline.poly").parse()?;
    let goals = Goals::new().weigh("locality", 1, 2).tie_break(["B", "F"]);
    let options = SharedOptions { goals, ..SharedOptions::default() };
    let weighed = value(&save(&problem, Solver::Shared(options))?);
    let goals =
        Goals::new().near("{F[3]->B[0]}".parse()?).tier([("near", 1)]).tier([("locality", 1)]);
    let tiered = value(&save(&problem, Solver::Pluto(Pluto { goals, ..Pluto::default() }))?);
    for (file, place) in [
        (&weighed, "/problem/rules"),
        (&weighed, "/solver/shared/goals/weights"),
        (&weighed, "/solver/shared/goals/ties"),
        (&tiered, "/solver/pluto/goals/tiers"),
        (&tiered, "/solver/pluto/goals/preferences"),
    ] {
        assert!(Case::from_json(&file.to_string()).is_ok());
        assert_rejected(&repeat(file, place));
    }
    for (file, place) in [
        (&weighed, "/solver/shared/goals/weights/0/0"),
        (&weighed, "/solver/shared/goals/ties/0"),
        (&tiered, "/solver/pluto/goals/preferences/0/name"),
    ] {
        let mut bad = file.clone();
        *bad.pointer_mut(place).unwrap() = "other".into();
        assert_rejected(&bad);
    }
    let compact = tiered.to_string();
    let repeated = compact.replace(r#""budget":100000"#, r#""budget":100000,"budget":7"#);
    assert_ne!(repeated, compact);
    assert!(matches!(Case::from_json(&repeated), Err(Error::Invalid(_))));
    Ok(())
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
fn workspace_limit_is_part_of_the_saved_solve() -> icosa::Result<()> {
    let input = "domain={A[i,j]:0<=i<4 and 0<=j<4}\nnext={A[i,j]->A[i+1,j]}";
    let problem: Problem = input.parse()?;
    let solver = Solver::Pluto(Pluto { fusion: Fusion::Joint, ..Pluto::default() });
    let before = Request::default().with_workspace_limit(0);
    let text = Case::new(problem.clone(), solver.clone(), &before).to_json()?;
    assert_eq!(value(&text)["workspace_limit"], 0);
    let case = Case::from_json(&text)?;
    let after = case.request();
    let expected = before.run(|| problem.solve(&solver)).unwrap_err();
    assert!(matches!(expected, Error::Limit(LimitReason::Workspace { available: 0, .. })));
    assert_eq!(case.solve().unwrap_err(), expected);
    assert_eq!(after.run(|| case.problem.solve(&case.solver)).unwrap_err(), expected);
    assert_eq!(before.total(), after.total());
    check_workspace_report(input, &text);
    Ok(())
}

#[test]
fn failures_replay_without_changing_the_solver_or_budget() -> icosa::Result<()> {
    let cycle: Problem = "domain={ A[] }\nedge={ A[] -> A[] }".parse()?;
    let shared = || Solver::Shared(SharedOptions::default());
    for (solver, limit, outcome) in [
        (Solver::default(), None, "stalled"),
        (shared(), None, "exhausted"),
        (shared(), Some(0), "limit"),
    ] {
        let text = Case::new(cycle.clone(), solver, &Request::new(limit, None)).to_json()?;
        assert_eq!(Case::from_json(&text)?.solve().unwrap_err().name(), outcome);
        assert!(replay(&text, &[], false).contains(&format!("outcome = {outcome}\n")));
    }
    Ok(())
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
        (include_str!("../data/affine_retry.poly"), &["A", "B"][..], tied.as_slice(), true),
        (include_str!("../data/join_cycle.poly"), &[], &flags, false),
    ] {
        let goals = Goals::new().tie_break(ties.iter().copied());
        let json = save(&text.parse()?, Solver::Auto(Pluto { goals, ..Pluto::default() }))?;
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
    let source = include_str!("../data/join_cycle.poly");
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
    let interrupted =
        replay(include_str!("../data/join_cycle.poly"), &["--limit", "0", "--diagnose"], false);
    assert!(interrupted.contains("outcome = limit"));
    assert!(interrupted.contains("diagnosis = cycle"));
    assert!(interrupted.contains("work = 0\n"));
}

#[test]
fn reduce_saves_a_new_solve_without_overwriting() {
    let input = include_str!("../data/join_cycle.poly");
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

/// Two unordered occurrences of `A`: tiled even instances, and odd instances.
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
    "marks": [{"path": [0], "depth": 1, "name": "even"}],
    "anchors": []
  }
}"#;

fn stepped() -> icosa::Result<Problem> {
    "domain={A[i]:0<=i<8}\nstep={A[i]->A[i+2]}".parse()
}

/// Two schedules with equal levels, positions, notes, order and proved bands.
fn assert_same(a: &Schedule, b: &Schedule) -> icosa::Result<()> {
    let shape = |schedule: &Schedule| -> Vec<_> {
        let entries = schedule.times().entries();
        entries.map(|e| (e.space().clone(), e.path(), e.levels().len(), e.tail())).collect()
    };
    assert_eq!(shape(a), shape(b));
    assert_eq!(a.notes(), b.notes());
    assert_eq!(a.bands()?, b.bands()?);
    assert!(a.order(None)?.is_equal(&b.order(None)?)?);
    assert!(a.map()?.is_equal(&b.map()?)?);
    Ok(())
}

#[test]
fn a_schedule_file_keeps_occurrences_tails_and_notes() -> icosa::Result<()> {
    let base = stepped()?.solve(&Solver::Shared(SharedOptions::default()))?;
    let split = base.edit(&[
        Edit::Split {
            path: vec![],
            depth: 0,
            filters: vec!["{A[i]:0<=i<8 and i%2=0}".parse()?, "{A[i]:0<=i<8 and i%2=1}".parse()?],
            unordered: true,
        },
        Edit::Mark { path: vec![0], name: "even".into() },
        Edit::Tile { path: vec![0], sizes: vec![3] },
    ])?;
    assert_same(&Schedule::from_json(SPLIT)?, &split)?;
    let text = split.to_json()?;
    assert!(!text.contains("permutable") && !text.contains("coincident"));
    assert_same(&Schedule::from_json(&text)?, &split)?;

    assert!(base.clock().is_some());
    let saved = Schedule::from_json(&base.to_json()?)?;
    assert_same(&saved, &base)?;
    assert_eq!(saved.clock(), None);
    Ok(())
}

#[test]
fn a_schedule_file_keeps_times_without_an_affine_form() -> icosa::Result<()> {
    let map: Relation = "{A[i]->[i%2,i]:0<=i<8}".parse()?;
    let schedule = Schedule::from_map(stepped()?, &map)?;
    let saved = Schedule::from_json(&schedule.to_json()?)?;
    assert_same(&saved, &schedule)?;
    assert!(saved.map()?.is_equal(&map)?);

    let union: Problem = "domain={A[i]:0<=i<3 or 5<=i<8}\nnext={A[i]->A[i+1]}".parse()?;
    let schedule = union.solve(&Solver::default())?;
    let saved = Schedule::from_json(&schedule.to_json()?)?;
    assert_same(&saved, &schedule)?;
    assert_eq!(saved.times().entries().count(), 1);
    assert!(schedule.rows().is_some());
    assert_eq!(saved.rows(), schedule.rows());
    Ok(())
}

#[test]
fn a_file_keeps_rules_whose_clauses_change_in_text() -> icosa::Result<()> {
    let problem: Problem = "domain={A[i]:0<=i<32 and i%4<=1}
        r={A[i]->A[i+1]; A[i]->A[i+5]:i%8<=2}"
        .parse()?;
    let saved = Case::from_json(&save(&problem, Solver::default())?)?.problem;
    assert!(saved.domain().is_equal(problem.domain())?);
    assert_eq!(saved.rules().len(), 1);
    assert!(saved.rules()[0].pairs().is_equal(problem.rules()[0].pairs())?);
    let schedule = problem.solve(&Solver::default())?;
    assert_same(&Schedule::from_json(&schedule.to_json()?)?, &schedule)
}

fn assert_no_schedule(file: &Value) {
    let result = Schedule::from_json(&file.to_string());
    assert!(matches!(result, Err(Error::Invalid(_))), "{result:?}\n{file:#}");
}

#[test]
fn a_schedule_file_is_checked_again() {
    let file = value(SPLIT);
    let mut altered = file.clone();
    altered["entries"][1]["map"] = "{A[i]->[1,-i,0,i]:0<=i<8 and i%2=1}".into();
    let error = Schedule::from_json(&altered.to_string()).unwrap_err();
    assert!(matches!(error, Error::Violation { rule, .. } if rule == nm("step")), "{error}");

    let places = ["", "/problem", "/problem/rules/0", "/entries/0", "/notes", "/notes/bands/0"];
    check_fields(&file, &places, assert_no_schedule);
    check_fields(&file, &["/notes/marks/0"], assert_no_schedule);
    assert_no_schedule(&repeat(&file, "/entries"));
    for (place, bad) in [
        ("/entries/0/tail", json!(6)),
        ("/entries/0/unordered", json!([0, 0])),
        ("/entries/0/unordered", json!([5])),
        ("/entries/0/branches", json!([0, 0])),
        ("/entries/0/branches", json!([3])),
        ("/entries/1/map", json!("{A[i]->[1,i,0,i]:0<=i<8 and i%2=1; B[]->[1,0,0,0]}")),
        ("/entries/1/map", json!("{A[i]->[1,i,0,i]:0<=i<6 and i%2=1}")),
        ("/notes/order", json!(["A", "A"])),
        ("/notes/order", json!(["B"])),
        ("/notes/bands/1/levels", json!({"start": 1, "end": 3})),
        ("/notes/bands/1/path", json!([7])),
    ] {
        let mut file = file.clone();
        *file.pointer_mut(place).unwrap() = bad;
        assert_no_schedule(&file);
    }
}

#[test]
fn another_file_format_is_named_before_its_fields() -> icosa::Result<()> {
    let case = value(&save(&stepped()?, Solver::default())?);
    for mut file in [case, value(SPLIT)] {
        assert_eq!(file["format"], 1);
        file["format"] = 2.into();
        file["later"] = true.into();
        let text = file.to_string();
        for error in [Case::from_json(&text).unwrap_err(), Schedule::from_json(&text).unwrap_err()]
        {
            assert!(matches!(error, Error::Invalid(_)));
            assert!(error.to_string().contains("format 2"), "{error}");
        }
    }
    Ok(())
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

#[test]
fn a_claim_of_a_stored_band_is_proved() -> icosa::Result<()> {
    let mut file = value(SPLIT);
    let expected = Schedule::from_json(SPLIT)?;
    file["notes"]["bands"][1]["permutable"] = true.into();
    file["notes"]["bands"][1]["coincident"] = json!([false]);
    assert_same(&Schedule::from_json(&file.to_string())?, &expected)?;
    file["notes"]["bands"][1]["coincident"] = json!([true]);
    assert_no_schedule(&file);

    let skewed: Problem = "domain={A[i,j]:0<=i<4 and 0<=j<4}\nskew={A[i,j]->A[i+1,j-1]}".parse()?;
    let map = "{A[i,j]->[i,j]:0<=i<4 and 0<=j<4}".parse()?;
    let schedule = Schedule::from_map(skewed, &map)?;
    assert!(!schedule.bands()?[0].permutable);
    let mut file = value(&schedule.to_json()?);
    file["notes"]["bands"][0]["permutable"] = true.into();
    assert_no_schedule(&file);
    Ok(())
}
