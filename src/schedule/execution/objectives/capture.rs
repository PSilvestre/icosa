//! Strict file input for one measurement request.

use super::{Candidate, Layout, Machine, Objectives, Resources, Search, Tier};
use super::{Rejection, TimedRun, Verdict};
use crate::schedule::{
    retention::Storage,
    solve::{ProblemFile, named, read},
    timeline::Task,
};
use crate::{Name, Point, Request, Result, Set, SharedOptions, Space, invalid};
use serde::{Deserialize, Serialize, Serializer};
use serde_json::{Value, json};
use std::collections::BTreeMap;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct File {
    icosa: String,
    problem: ProblemFile,
    context: Set,
    limit: usize,
    machine: Machine,
    layout: Placement,
    #[serde(deserialize_with = "named")]
    costs: BTreeMap<Name, u64>,
    tiers: Vec<Tier>,
    #[serde(deserialize_with = "Option::deserialize")]
    request_limit: Option<usize>,
    #[serde(deserialize_with = "Option::deserialize")]
    workspace_limit: Option<usize>,
    call: Call,
}
#[derive(Deserialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
enum Call {
    Rank {
        candidates: Vec<Candidate>,
    },
    Best {
        family: SharedOptions,
        #[serde(deserialize_with = "Option::deserialize")]
        memory_time: Option<(u32, u32)>,
    },
    Frontier {
        family: SharedOptions,
    },
    Improve {
        seed: Candidate,
        search: Search,
    },
}
#[derive(Deserialize)]
#[serde(rename_all = "snake_case")]
enum Placement {
    None,
    Pools(Storage),
    Slots(crate::schedule::memory::Memory),
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Model {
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
    coordinates: Vec<crate::Int>,
    task: Task,
}

pub(super) fn timed<'de, D: serde::Deserializer<'de>>(
    input: D,
) -> std::result::Result<Resources, D::Error> {
    use serde::de::Error as _;
    let Model { capacities, tasks, overrides: rows } = Model::deserialize(input)?;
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

/// Evaluate one ranking file under its own request.
pub fn rank_json(input: &str) -> Result<String> {
    let file: File = read(input)?;
    if file.icosa.is_empty() {
        return Err(invalid("missing Icosa version"));
    }
    let request = Request::new(file.request_limit, None).with_workspace_limit(file.workspace_limit);
    request.run(|| {
        let problem = file.problem.problem()?;
        let layout = match file.layout {
            Placement::None => Layout::None,
            Placement::Slots(m) => Layout::Slots(m),
            Placement::Pools(s) => Layout::Pools(s.prepare()?),
        };
        let spec = Objectives {
            context: file.context,
            limit: file.limit,
            machine: file.machine,
            layout,
            costs: file.costs,
            tiers: file.tiers,
        };
        let mut report = file.call.run(&spec, &problem)?;
        report["icosa"] = env!("CARGO_PKG_VERSION").into();
        report["machine"] = match spec.machine {
            Machine::Serial => "serial",
            Machine::Symbolic => "symbolic",
            Machine::Timed(_) => "timed",
        }
        .into();
        report["tiers"] = json!(spec.tiers);
        report["work"] = request.total().into();
        report["workspace"] = request.peak_workspace_bytes().into();
        serde_json::to_string(&report).map_err(|e| invalid(e.to_string()))
    })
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
        Verdict::Precedence(crate::Error::Violation {
            rule,
            before,
            after,
            parameters,
            unordered,
        }) => {
            json!({"kind":"precedence","witness":{"category":"violation","rule":rule,"before":before,"after":after,"parameters":parameters,"unordered":unordered}})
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
    fn run(self, spec: &Objectives, problem: &crate::Problem) -> Result<Value> {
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
            Call::Best { family, memory_time } => {
                let m = spec.best(problem, &family, memory_time)?;
                json!({"schedule_map":m.schedule.map()?,"scores":m.scores,"excess":m.excess,"summary":m.summary})
            }
            Call::Frontier { family } => {
                let f = spec.frontier(problem, &family)?;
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
