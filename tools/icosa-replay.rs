//! Solve a native problem or repeat a saved solve.
use icosa::schedule::{CycleAnalysis, DependenceWitness, explain::Explanation};
use icosa::{
    Case, Error, Goals, LimitReason, Name, Problem, Relation, Request, Schedule, Solver, Values,
};
use serde_json::Value;
use std::io::Write;
use std::{env, fs, io, process::ExitCode};

const USAGE: &str = "usage: icosa-replay FILE|- [OPTIONS]";

const HELP: &str = "
Read a .poly problem or a saved JSON solve from FILE, or use - for stdin.
Ranking files return a JSON ranking including schedule maps and work counts.

  --diagnose      Seek a cycle at any matching parameter binding
  --diagnostic-budget N  Bound diagnostic work (default 65536)
  --reduce FILE   Save the proven cycle as a new JSON solve (implies --diagnose)
  --check-cycle N Separately check one finite binding with enumeration limit N
  --param X=V     Constrain either cycle query (repeatable)
  --explain       Print a JSON report of the search and any requested band witnesses
  --schedule-map  Print the checked map from instances to ordering coordinates
  --bands         Print the first level of each band and the parallel flags

Options for .poly inputs only
  --solver NAME   pluto (default), feautrier, auto or shared
  --budget N      Set the search budget per solver
  --limit N       Limit total request work, including the requested map and bands
  --workspace-limit BYTES  Bound dense solver workspace
  --save FILE     Write the solve as a new JSON file before solving

A .poly file can start with # tie_break = B A to prefer B over A at a tie.
A saved solve keeps its solver, options and limits. A failed solve exits nonzero.

Examples
  icosa-replay problem.poly --schedule-map
  icosa-replay problem.poly --solver auto --save run.json
  icosa-replay run.json --diagnose --param N=4";

enum Probe {
    Finite(usize),
    Symbolic { budget: usize, reduce: Option<String> },
}

#[derive(Default)]
struct Options {
    solver: Option<Solver>,
    budget: Option<usize>,
    limit: Option<usize>,
    workspace_limit: Option<usize>,
    map_label: Option<&'static str>,
    explain: bool,
    probe: Option<Probe>,
    params: Values,
    bands: bool,
    save: Option<String>,
}

fn bind(params: &mut Values, binding: &str) -> Result<(), String> {
    let invalid = || format!("--param expects NAME=INTEGER, got {binding:?}");
    let (name, integer) =
        binding.split_once('=').filter(|(name, _)| !name.is_empty()).ok_or_else(invalid)?;
    let v = integer.parse().map_err(|_| invalid())?;
    if params.insert(Name::text(name), v).is_some() {
        return Err(format!("--param assigns {name:?} more than once"));
    }
    Ok(())
}

fn options(mut args: impl Iterator<Item = String>) -> Result<Options, String> {
    let mut opts = Options::default();
    let mut finite = None;
    let mut symbolic = false;
    let mut budget = None;
    let mut reduce = None;
    let mut seen = std::collections::BTreeSet::new();
    while let Some(flag) = args.next() {
        if flag != "--param" && !seen.insert(flag.clone()) {
            return Err(format!("duplicate option {flag}"));
        }
        let mut value = || {
            args.next()
                .filter(|s| !s.starts_with("--"))
                .ok_or_else(|| format!("{flag} requires a value"))
        };
        let mut number = || {
            let raw = value()?;
            raw.parse::<usize>()
                .map_err(|_| format!("{flag} expects a nonnegative integer, got {raw:?}"))
        };
        match flag.as_str() {
            "--solver" => {
                opts.solver = Some(Solver::named(&value()?).map_err(|e| e.to_string())?);
            }
            "--budget" => opts.budget = Some(number()?),
            "--limit" => opts.limit = Some(number()?),
            "--workspace-limit" => opts.workspace_limit = Some(number()?),
            "--check-cycle" => finite = Some(number()?),
            "--diagnose" => symbolic = true,
            "--diagnostic-budget" => budget = Some(number()?),
            "--reduce" => reduce = Some(value()?),
            "--param" => bind(&mut opts.params, &value()?)?,
            "--explain" => opts.explain = true,
            "--schedule-map" if opts.map_label.is_none() => opts.map_label = Some("schedule_map"),
            "--timestamps" if opts.map_label.is_none() => opts.map_label = Some("timestamps"),
            "--bands" => opts.bands = true,
            "--save" => opts.save = Some(value()?),
            "--schedule-map" | "--timestamps" => {
                return Err("choose either --schedule-map or --timestamps".into());
            }
            _ => return Err(format!("unknown option {flag:?}")),
        }
    }
    opts.probe = match (finite, symbolic || reduce.is_some()) {
        (None, true) => Some(Probe::Symbolic {
            budget: budget.unwrap_or(CycleAnalysis::DEFAULT_BUDGET),
            reduce,
        }),
        (Some(_), true) => {
            return Err("--check-cycle cannot be combined with --diagnose or --reduce".into());
        }
        (_, false) if budget.is_some() => {
            return Err("--diagnostic-budget requires --diagnose or --reduce".into());
        }
        (Some(limit), false) => Some(Probe::Finite(limit)),
        (None, false) if !opts.params.is_empty() => {
            return Err("--param requires --diagnose, --reduce or --check-cycle".into());
        }
        (None, false) => None,
    };
    Ok(opts)
}

fn saved(text: &str, opts: &Options) -> icosa::Result<()> {
    #[derive(serde::Deserialize)]
    struct Ranking {
        #[serde(rename = "call")]
        _call: serde::de::IgnoredAny,
    }
    if opts.solver.is_some()
        || opts.budget.is_some()
        || opts.limit.is_some()
        || opts.workspace_limit.is_some()
        || opts.save.is_some()
    {
        return Err(Error::Invalid("cannot override a saved solve".into()));
    }
    if serde_json::from_str::<Ranking>(text).is_ok() {
        if opts.explain || opts.bands || opts.probe.is_some() || !opts.params.is_empty() {
            return Err(Error::Invalid("cannot override an objective comparison".into()));
        }
        println!("{}", icosa::schedule::objectives::rank_json(text)?);
        return Ok(());
    }
    let case = Case::from_json(text)?;
    println!("captured = {}", case.icosa);
    println!("running = {}", env!("CARGO_PKG_VERSION"));
    settings(&case, opts, false)?;
    report(&case, opts)
}

fn replay(text: &str, opts: &Options) -> icosa::Result<()> {
    if text.trim_start().starts_with('{') {
        return saved(text, opts);
    }
    let problem: Problem = text.parse()?;
    let mut solver = opts.solver.clone().unwrap_or_default();
    *solver.goals_mut() = Goals::new().tie_break(icosa::tie_break_line(text)?);
    if let Some(budget) = opts.budget {
        *solver.budget_mut() = budget;
    }
    let request = Request::new(opts.limit, None).with_workspace_limit(opts.workspace_limit);
    let case = Case::new(problem, solver, &request);
    settings(&case, opts, true)?;
    if let Some(path) = &opts.save {
        save(path, &case.to_json()?)?;
    }
    report(&case, opts)
}

/// Print the solver, its tie order and the limits. For a `native` problem, mark the defaults.
fn settings(case: &Case, opts: &Options, native: bool) -> icosa::Result<()> {
    let default = |given: bool| if native && !given { " (default)" } else { "" };
    let goals =
        serde_json::to_value(case.solver.goals()).map_err(|e| Error::Invalid(e.to_string()))?;
    let ties = goals["ties"].as_array().into_iter().flatten().filter_map(Value::as_str);
    let ties: Vec<_> = ties.collect();
    let order = if ties.is_empty() { "none".into() } else { ties.join(" ") };
    let limit = case.limit.map_or_else(|| "unlimited".into(), |n| n.to_string());
    println!("solver = {}{}", case.solver.name(), default(opts.solver.is_some()));
    println!("tie_break = {order}{}", default(!ties.is_empty()));
    println!("budget = {}{}", case.solver.clone().budget_mut(), default(opts.budget.is_some()));
    println!("limit = {limit}{}", default(opts.limit.is_some()));
    Ok(())
}

fn save(path: &str, json: &str) -> icosa::Result<()> {
    fs::File::create_new(path)
        .and_then(|mut f| f.write_all(json.as_bytes()))
        .map_err(|e| Error::Invalid(format!("could not save {path}: {e}")))
}

fn edges(witnesses: &[DependenceWitness]) {
    for edge in witnesses {
        println!("edge = {} -> {} ({})", edge.before, edge.after, edge.rule);
    }
}

fn diagnose(problem: &Problem, params: &Values, budget: usize, reduce: Option<&str>) {
    match problem.analyze_cycle(params, budget) {
        Ok(CycleAnalysis::Cycle(proof)) => {
            println!("diagnosis = cycle");
            for (name, value) in &proof.witnesses()[0].parameters {
                println!("parameter = {name}={value}");
            }
            edges(proof.witnesses());
            if let Some(path) = reduce {
                let reduced = proof.problem().and_then(|problem| {
                    let case = Case::new(problem, Solver::default(), &Request::default());
                    save(path, &case.to_json()?)
                });
                match reduced {
                    Ok(()) => println!("reduced = {path}"),
                    Err(e) => eprintln!("could not save the cycle: {e}"),
                }
            }
        }
        Ok(CycleAnalysis::Acyclic) => println!("diagnosis = acyclic"),
        Ok(CycleAnalysis::Inconclusive) => println!("diagnosis = inconclusive"),
        Err(e) => println!("diagnosis = inconclusive ({e})"),
    }
}

fn check_cycle(problem: &Problem, params: &Values, limit: usize) {
    match problem.diagnose_cycle(params, limit) {
        Ok(Some(cycle)) => {
            println!("cycle_check = cycle");
            edges(cycle.witnesses());
        }
        Ok(None) => println!("cycle_check = acyclic"),
        Err(e) => println!("cycle_check = inconclusive ({e})"),
    }
}

/// The first level of each band and a proved parallel flag per level.
type Bands = (Vec<usize>, Vec<bool>);

fn bands(schedule: &Schedule) -> icosa::Result<Bands> {
    let levels = schedule.notes().bands.iter().map(|band| band.levels.clone());
    let starts = levels.clone().map(|levels| levels.start).collect();
    let parallel = levels.flatten().map(|level| schedule.is_parallel(level));
    Ok((starts, parallel.collect::<icosa::Result<_>>()?))
}

/// Solve, then answer the queries that the flags request.
fn answer(case: &Case, opts: &Options) -> icosa::Result<(Option<Relation>, Option<Bands>)> {
    let schedule = case.problem.solve(&case.solver)?;
    let map = opts.map_label.map(|_| schedule.map()).transpose()?;
    let bands = opts.bands.then(|| bands(&schedule)).transpose()?;
    Ok((map, bands))
}

fn report(case: &Case, opts: &Options) -> icosa::Result<()> {
    let (problem, request) = (&case.problem, case.request());
    let solve = || request.run(|| answer(case, opts));
    let result = if opts.explain {
        let (result, trace) = Explanation::run(solve);
        let json = serde_json::to_string(&trace).map_err(|e| Error::Invalid(e.to_string()))?;
        println!("explanation = {json}");
        result
    } else {
        solve()
    };
    if let Some(bytes) = request.workspace_limit() {
        println!("workspace_limit = {bytes}");
    }
    if opts.explain || request.workspace_limit().is_some() {
        println!("peak_workspace_bytes = {}", request.peak_workspace_bytes());
    }
    if let Err(Error::Limit(LimitReason::Workspace { requested, available })) = &result {
        println!("requested_bytes = {requested}");
        println!("available_bytes = {available}");
    }
    println!("work = {}", request.total());
    for (name, count) in request.counts().filter(|&(_, count)| count != 0) {
        println!("{name} = {count}");
    }
    match &opts.probe {
        Some(Probe::Finite(limit)) => check_cycle(problem, &opts.params, *limit),
        // The checked clock orders every strict edge at every binding.
        // Explicit parameter queries still validate the caller's names.
        Some(Probe::Symbolic { .. }) if result.is_ok() && opts.params.is_empty() => {
            println!("diagnosis = acyclic");
        }
        Some(Probe::Symbolic { budget, reduce }) => {
            diagnose(problem, &opts.params, *budget, reduce.as_deref());
        }
        None => (),
    }
    let (map, bands) = result?;
    println!("outcome = checked");
    if let Some((starts, parallel)) = bands {
        println!("bands = {starts:?}");
        println!("parallel = {parallel:?}");
    }
    if let Some((label, map)) = opts.map_label.zip(map) {
        println!("{label} = {map}");
    }
    Ok(())
}

fn run() -> Result<(), Box<dyn std::error::Error>> {
    let mut args = env::args().skip(1);
    let usage = |why: &str| format!("{USAGE}\n{why}\nRun icosa-replay --help for examples.");
    let path = args.next().ok_or_else(|| usage("expected a file or - for stdin"))?;
    if path == "--help" || path == "-h" {
        println!("{USAGE}\n{HELP}");
        return Ok(());
    }
    let opts = options(args).map_err(|why| usage(&why))?;
    let text = if path == "-" {
        io::read_to_string(io::stdin())?
    } else {
        fs::read_to_string(&path).map_err(|e| format!("could not read {path:?}: {e}"))?
    };
    if let Err(error) = replay(&text, &opts) {
        println!("outcome = {}", error.name());
        return Err(error.into());
    }
    Ok(())
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("{error}");
            ExitCode::FAILURE
        }
    }
}
