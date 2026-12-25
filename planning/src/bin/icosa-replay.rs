//! Solve a native problem or repeat a saved solve.
use icosa::schedule::{CycleAnalysis, DependenceWitness, explain::Explanation};
use icosa::{
    Error, Goals, Name, Problem, Relation, Request, Schedule, Solver, Values, runtime::Limit,
    schedule::Case,
};
use icosa_planning::objectives::RankingFile;
use std::io::Write;
use std::{env, fs, io, process::ExitCode};

const USAGE: &str = "usage: icosa-replay FILE|- [OPTIONS]";

const HELP: &str = "
Read a .poly problem, a saved JSON solve or a saved schedule from FILE, or use - for stdin.
A schedule is checked again and accepts only --schedule-map and --bands.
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
  --tie-break 'B A'  Prefer statement B over A at a tie
  --budget N      Set the search budget per solver
  --limit N       Limit total request work, including the requested map and bands
  --workspace-limit BYTES  Bound dense solver workspace
  --save FILE     Write the solve as a new JSON file before solving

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
    tie_break: Vec<String>,
    budget: Option<usize>,
    limit: Option<usize>,
    workspace_limit: Option<usize>,
    schedule_map: bool,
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

fn names(list: &str) -> Result<Vec<String>, String> {
    let names: Vec<_> = list.split_whitespace().map(String::from).collect();
    if names.is_empty() { Err("--tie-break expects statement names".into()) } else { Ok(names) }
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
            "--tie-break" => opts.tie_break = names(&value()?)?,
            "--budget" => opts.budget = Some(number()?),
            "--limit" => opts.limit = Some(number()?),
            "--workspace-limit" => opts.workspace_limit = Some(number()?),
            "--check-cycle" => finite = Some(number()?),
            "--diagnose" => symbolic = true,
            "--diagnostic-budget" => budget = Some(number()?),
            "--reduce" => reduce = Some(value()?),
            "--param" => bind(&mut opts.params, &value()?)?,
            "--explain" => opts.explain = true,
            "--schedule-map" => opts.schedule_map = true,
            "--bands" => opts.bands = true,
            "--save" => opts.save = Some(value()?),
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

impl Options {
    /// Whether an option replaces something that a saved file fixes.
    fn overrides(&self) -> bool {
        self.solver.is_some()
            || !self.tie_break.is_empty()
            || self.budget.is_some()
            || self.limit.is_some()
            || self.workspace_limit.is_some()
            || self.save.is_some()
    }

    /// Whether an option asks about the search or a cycle.
    fn investigates(&self) -> bool {
        self.explain || self.probe.is_some()
    }
}

fn saved(text: &str, opts: &Options) -> icosa::Result<()> {
    /// Fields that only a ranking and only a schedule have.
    #[derive(serde::Deserialize)]
    struct Fields {
        call: Option<serde::de::IgnoredAny>,
        entries: Option<serde::de::IgnoredAny>,
    }
    if opts.overrides() {
        return Err(Error::Invalid("cannot override a saved file".into()));
    }
    let fields: Fields = serde_json::from_str(text)
        .map_err(|error| Error::Invalid(format!("invalid file: {error}")))?;
    if fields.call.is_some() {
        return rank(text, opts);
    }
    if fields.entries.is_some() {
        return check(text, opts);
    }
    let case = Case::from_json(text)?;
    println!("captured = {}", case.icosa);
    println!("running = {}", env!("CARGO_PKG_VERSION"));
    settings(&case, opts, false);
    report(&case, opts)
}

fn rank(text: &str, opts: &Options) -> icosa::Result<()> {
    if opts.investigates() || opts.bands {
        return Err(Error::Invalid("cannot override an objective comparison".into()));
    }
    let file = RankingFile::from_json(text)?;
    let request = file.request();
    println!("{}", file.run(&request)?);
    Ok(())
}

/// Check a saved schedule again, without a search.
fn check(text: &str, opts: &Options) -> icosa::Result<()> {
    if opts.investigates() {
        return Err(Error::Invalid("a saved schedule has no search or cycle query".into()));
    }
    checked(&Answer::new(&Schedule::from_json(text)?, opts)?);
    Ok(())
}

fn replay(text: &str, opts: &Options) -> icosa::Result<()> {
    if text.trim_start().starts_with('{') {
        return saved(text, opts);
    }
    let problem: Problem = text.parse()?;
    let mut solver = opts.solver.clone().unwrap_or_default();
    *solver.goals_mut() = Goals::new().tie_break(opts.tie_break.iter().map(String::as_str));
    if let Some(budget) = opts.budget {
        *solver.budget_mut() = budget;
    }
    let request = Request::new(opts.limit, None).with_workspace_limit(opts.workspace_limit);
    let case = Case::new(problem, solver, &request);
    settings(&case, opts, true);
    if let Some(path) = &opts.save {
        save(path, &case.to_json()?)?;
    }
    report(&case, opts)
}

/// Print the solver, its tie order and the limits. For a `native` problem, mark the defaults.
fn settings(case: &Case, opts: &Options, native: bool) {
    let default = |given: bool| if native && !given { " (default)" } else { "" };
    let ties: Vec<_> = case.solver.goals().ties().iter().map(ToString::to_string).collect();
    let order = if ties.is_empty() { "none".into() } else { ties.join(" ") };
    let limit = case.limit.map_or_else(|| "unlimited".into(), |n| n.to_string());
    println!("solver = {}{}", case.solver.name(), default(opts.solver.is_some()));
    println!("tie_break = {order}{}", default(!opts.tie_break.is_empty()));
    println!("budget = {}{}", case.solver.budget(), default(opts.budget.is_some()));
    println!("limit = {limit}{}", default(opts.limit.is_some()));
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

/// The answers to the queries that the flags request.
struct Answer {
    map: Option<Relation>,
    bands: Option<Bands>,
}

impl Answer {
    fn new(schedule: &Schedule, opts: &Options) -> icosa::Result<Self> {
        let map = opts.schedule_map.then(|| schedule.map()).transpose()?;
        let bands = opts.bands.then(|| bands(schedule)).transpose()?;
        Ok(Self { map, bands })
    }
}

fn checked(answer: &Answer) {
    println!("outcome = checked");
    if let Some((starts, parallel)) = &answer.bands {
        println!("bands = {starts:?}");
        println!("parallel = {parallel:?}");
    }
    if let Some(map) = &answer.map {
        println!("schedule_map = {map}");
    }
}

fn report(case: &Case, opts: &Options) -> icosa::Result<()> {
    let (problem, request) = (&case.problem, case.request());
    let solve = || Answer::new(&problem.solve(&case.solver)?, opts);
    let result = if opts.explain {
        let (result, trace) = Explanation::run(&request, solve);
        let json = serde_json::to_string(&trace).map_err(|e| Error::Invalid(e.to_string()))?;
        println!("explanation = {json}");
        result
    } else {
        request.run(solve)
    };
    if let Some(bytes) = request.workspace_limit() {
        println!("workspace_limit = {bytes}");
    }
    if opts.explain || request.workspace_limit().is_some() {
        println!("peak_workspace_bytes = {}", request.peak_workspace_bytes());
    }
    if let Err(Error::Limit(Limit::Workspace { requested, available })) = &result {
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
    checked(&result?);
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
