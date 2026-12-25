//! A stored measurement and the text of its report.
use super::{Candidate, Frontier, Machine, Objectives, Resources, Search, Tier};
use super::{Rejection, TimedRun, Verdict};
use crate::invalid;
use crate::retention::Storage;
use crate::text::{named, read_format};
use crate::timeline::Task;
use icosa::{
    Error, Int, Name, Point, Problem, Request, Result, Rule, Set, Space,
    schedule::{OrderFailure, SharedOptions},
};
use serde::{Deserialize, Serialize, Serializer};
use serde_json::{Value, json};
use std::collections::BTreeMap;

const FORMAT: u32 = 1;

/// One saved call on [`Objectives`], with the limits of its request.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RankingFile {
    format: u32,
    icosa: String,
    problem: ProblemFile,
    context: Set,
    machine: Machine,
    #[serde(deserialize_with = "Option::deserialize")]
    storage: Option<Storage>,
    tiers: Vec<Tier>,
    #[serde(deserialize_with = "Option::deserialize")]
    request_limit: Option<usize>,
    #[serde(deserialize_with = "Option::deserialize")]
    workspace_limit: Option<usize>,
    call: Call,
}

/// The rules meet the domain inside the request, not while the text is read.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct ProblemFile {
    domain: Set,
    rules: Vec<Rule>,
}

#[derive(Deserialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
enum Call {
    Rank {
        candidates: Vec<Candidate>,
    },
    /// Reads no machine and no tiers.
    Frontier {
        family: SharedOptions,
    },
    Improve {
        seed: Candidate,
        search: Search,
    },
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct TimedFile {
    #[serde(deserialize_with = "named")]
    capacities: BTreeMap<Name, u64>,
    #[serde(deserialize_with = "named")]
    tasks: BTreeMap<Name, Task>,
    #[serde(default)]
    overrides: Vec<Override>,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Override {
    statement: String,
    coordinates: Vec<Int>,
    task: Task,
}

pub(super) fn resources<'de, D: serde::Deserializer<'de>>(
    input: D,
) -> std::result::Result<Resources, D::Error> {
    use serde::de::Error as _;
    let TimedFile { capacities, tasks, overrides: rows } = TimedFile::deserialize(input)?;
    let mut overrides = BTreeMap::new();
    for Override { statement, coordinates, task } in rows {
        let space =
            Space::tuple(Name::text(&statement), coordinates.len()).map_err(D::Error::custom)?;
        if overrides.insert(Point { space, coordinates }, task).is_some() {
            return Err(D::Error::custom("duplicate task override"));
        }
    }
    Ok(Resources { capacities, tasks, overrides })
}

impl RankingFile {
    /// Checks the form of the text. The call checks its algebra.
    pub fn from_json(text: &str) -> Result<Self> {
        let file: Self = read_format(text, FORMAT)?;
        if file.icosa.is_empty() {
            return Err(invalid("missing Icosa version"));
        }
        Ok(file)
    }

    /// A fresh request with the saved limits.
    pub fn request(&self) -> Request {
        Request::new(self.request_limit, None).with_workspace_limit(self.workspace_limit)
    }

    /// Run the call inside `request`, usually that of [`Self::request`], and report it as JSON
    /// with the work and the workspace of the request.
    pub fn run(self, request: &Request) -> Result<String> {
        let machine = match self.machine {
            Machine::Symbolic => "symbolic",
            Machine::Serial { .. } => "serial",
            Machine::Timed { .. } => "timed",
        };
        let mut report = request.run(|| {
            let problem = Problem::new(self.problem.domain, self.problem.rules)?;
            let model = Objectives {
                context: self.context,
                machine: self.machine,
                storage: self.storage.map(Storage::prepare).transpose()?,
                tiers: self.tiers,
            };
            let mut report = self.call.run(&model, &problem)?;
            report["tiers"] = json!(model.tiers);
            Ok(report)
        })?;
        report["format"] = self.format.into();
        report["icosa"] = env!("CARGO_PKG_VERSION").into();
        report["machine"] = machine.into();
        report["work"] = request.total().into();
        report["workspace"] = request.peak_workspace_bytes().into();
        serde_json::to_string(&report).map_err(|e| invalid(e.to_string()))
    }
}

impl Serialize for TimedRun {
    fn serialize<S: Serializer>(&self, out: S) -> std::result::Result<S::Ok, S::Error> {
        let t = &self.timeline;
        let starts = t.starts.iter().map(ToString::to_string).collect::<Vec<_>>();
        let ends = t.ends.iter().map(ToString::to_string).collect::<Vec<_>>();
        let peaks =
            t.peak_times.iter().map(|(n, x)| (n, x.to_string())).collect::<BTreeMap<_, _>>();
        json!({"order":self.order,"starts":starts,"ends":ends,"critical_path":t.critical_path,
    "peak_times":peaks,"idle_intervals":t.idle_intervals})
        .serialize(out)
    }
}

pub(super) fn metrics<S: Serializer>(
    values: &super::Readings,
    out: S,
) -> std::result::Result<S::Ok, S::Error> {
    out.collect_seq(values.iter().map(|(k, v)| json!({"metric":k,"value":v})))
}
pub(super) fn path<S: Serializer>(
    path: &[(Point, u128, u128)],
    out: S,
) -> std::result::Result<S::Ok, S::Error> {
    out.collect_seq(path.iter().map(|(event,start,end)|json!({"event":event,"start":start.to_string(),"end":end.to_string()})))
}

fn verdict(result: &Verdict) -> Value {
    match result {
        Verdict::Improved(p) => json!({"kind":"improved","result":p}),
        Verdict::Tied(p) => json!({"kind":"tied","result":p}),
        Verdict::NoImprovement(p) => json!({"kind":"no_improvement","result":p}),
        Verdict::Precedence(Error::Violation(w)) => {
            let unordered = w.reason == OrderFailure::Unordered;
            json!({"kind":"precedence","witness":{"category":"violation","rule":w.rule,"before":w.before,"after":w.after,"parameters":w.parameters,"unordered":unordered}})
        }
        Verdict::Precedence(e) => {
            json!({"kind":"precedence","witness":{"category":e.name(),"message":e.to_string()}})
        }
        Verdict::Storage(w) => json!({"kind":"storage","before":w.before,
            "after":w.after,"parameters":w.parameters}),
        Verdict::Unchanged => json!({"kind":"unchanged"}),
    }
}

impl Call {
    fn run(self, spec: &Objectives, problem: &Problem) -> Result<Value> {
        Ok(match self {
            Call::Rank { candidates } => {
                let r = spec.rank(problem, &candidates)?;
                let rejected = r
                    .rejected
                    .iter()
                    .map(|(name, reason)| match reason {
                        Rejection::Stalled => json!({"name":name,"reason":"stalled"}),
                        Rejection::Exhausted => json!({"name":name,"reason":"exhausted"}),
                        Rejection::Duplicate(other) => {
                            json!({"name":name,"reason":"duplicate","of":other})
                        }
                    })
                    .collect::<Vec<_>>();
                json!({"baseline":r.baseline,"winner":r.winner,"first_difference":r.first_difference,
                "candidates":r.candidates,"rejected":rejected,"exhaustive_families":r.exhaustive_families})
            }
            Call::Frontier { family } => {
                let Objectives {
                    context,
                    machine: Machine::Symbolic,
                    storage: Some(storage),
                    tiers,
                } = spec
                else {
                    return Err(invalid("a frontier needs storage and symbolic execution"));
                };
                if !tiers.is_empty() {
                    return Err(invalid(
                        "a frontier takes its costs from the family, not from tiers",
                    ));
                }
                let f = Frontier::new(problem, storage, &family, context)?;
                let mut choices = Vec::new();
                for c in f.choices() {
                    choices.push(json!({"schedule_map":c.schedule.map()?,"peaks":c.peaks,"penalties":c.penalties}));
                }
                json!({"choices":choices})
            }
            Call::Improve { seed, search } => {
                let r = spec.improve(problem, &seed, &search)?;
                let winner = r.best.is_feasible().then_some(&r.best.name);
                let mut best = json!(r.best);
                let fields = best.as_object_mut().unwrap();
                let name = fields.remove("name");
                let map = fields.remove("schedule_map");
                best["candidate"] = json!({"name":name,"source":{"schedule_map":map}});
                let trials=r.trials.iter().enumerate().map(|(i,t)|json!({
                    "trial":i+1,"parent":t.parent,"change":t.change,"verdict":verdict(&t.verdict)
                })).collect::<Vec<_>>();
                json!({"baseline":seed.name,"initial":r.baseline,"winner":winner,
                 "best_trial":r.best_trial,"stop":r.stop,"best":best,"trials":trials,"focus":r.focus})
            }
        })
    }
}
