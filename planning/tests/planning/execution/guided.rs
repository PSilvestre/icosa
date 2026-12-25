use super::{PIPELINE, problem, rank};
use icosa::{Error, LimitReason, Problem, Relation, Request, Result, Schedule};
use icosa_planning::objectives::{
    Candidate, Cost, Machine, Metric, Objectives, Search, Source, Stop, Tier, Transformation,
    Verdict,
};
use serde_json::{Value, json};

const FUSION: &str = include_str!("../../data/objectives/fusion.json");

fn pipeline(seed: usize, capacity: usize, attempts: usize) -> Value {
    let mut x: Value = serde_json::from_str(PIPELINE).unwrap();
    x["storage"]["pools"][0]["capacity"] = json!(capacity.to_string());
    x["call"] = json!({"improve":{"seed":x["call"]["rank"]["candidates"][seed],"search":{"attempts":attempts}}});
    x
}

fn verify(input: &Value, report: &Value) -> Result<()> {
    let best = &report["best"];
    let mut check = input.clone();
    check["call"] = json!({"rank":{"candidates":[best["candidate"]]}});
    let ranked = rank(&check)?;
    let observed = &ranked["candidates"][0];
    for key in ["scores", "terms", "excess", "violations", "observations"] {
        assert_eq!(observed[key], best[key], "{key}");
    }
    assert_eq!(ranked["winner"].is_null(), report["winner"].is_null());
    Ok(())
}

#[test]
fn one_seed_discovers_both_pipeline_tradeoffs() -> Result<()> {
    // All legal executions of this fixture have two possible cost vectors.
    for seed in 0..2 {
        for cap in [8, 9, 14, 15] {
            let input = pipeline(seed, cap, 48);
            let report = rank(&input)?;
            assert_eq!(report["winner"].is_null(), cap == 8);
            let expected =
                if cap == 15 { json!(["10", "85", "0"]) } else { json!(["13", "87", "2"]) };
            assert_eq!(report["best"]["scores"], expected);
            verify(&input, &report)?;
        }
    }
    Ok(())
}

#[test]
fn the_peak_counts_physical_backing_once() -> Result<()> {
    let pressure = rank(&pipeline(1, 9, 1))?;
    let peak = &pressure["focus"]["0"];
    assert_eq!(peak["kind"], "peak");
    assert_eq!(peak["cut"]["tick"], "5");
    assert_eq!(peak["allocations"].as_array().unwrap().len(), 3);
    assert_eq!(
        peak["allocations"][0],
        json!({"allocation":"X[]","bytes":"8","holders":["SendA[]","WaitA[]"]})
    );
    assert_eq!(pressure["trials"][0]["change"]["through"], "WaitA");
    assert_eq!(pressure["initial"]["excess"], "6");
    assert_eq!(pressure["best"]["excess"], "0");

    Ok(())
}

#[test]
fn tied_peaks_report_the_first_binding_and_guide_from_the_last() -> Result<()> {
    let mut input = pipeline(1, 9, 1);
    input["context"] = json!("[N] -> {[] : 0 <= N <= 1}");
    input["tiers"] = json!([{"worst":{"peak":"hbm"}}]);
    input["storage"]["holds"] = json!("[N] -> {SendA[]->A[];WaitA[]->Alias[]:N=0;WaitB[]->B[]}");

    let guided = rank(&input)?;
    assert_eq!(guided["focus"]["0"]["parameters"]["N"], "1");
    assert_eq!(guided["trials"][0]["change"]["through"], "SendA");

    input["call"] = json!({"rank":{"candidates":[input["call"]["improve"]["seed"]]}});
    let ranked = rank(&input)?;
    let seed = &ranked["candidates"][0];
    assert_eq!(seed["scores"], json!(["15"]));
    assert_eq!(seed["witnesses"], json!([0]));
    assert_eq!(seed["violations"][0]["parameters"]["N"], "0");
    Ok(())
}

#[test]
fn zero_byte_peak_guidance_skips_bindings_without_allocations() -> Result<()> {
    let mut input = pipeline(1, 15, 1);
    input["context"] = json!("[N] -> {[] : 0 <= N <= 1}");
    input["tiers"] = json!([{"worst":{"peak":"scratch"}}]);
    input["storage"]["bytes"] =
        json!("{A[]->[8];Alias[]->[4];B[]->[1];Scratch[]->[0];X[]->[8];Y[]->[1];Z[]->[0]}");
    input["storage"]["pools"] = json!([
        {"name":"scratch","capacity":null,"allocations":"[N] -> {Z[] : N = 0}"},
        {"name":"hbm","capacity":null,"allocations":"[N] -> {X[];Y[];Z[] : N != 0}"}
    ]);
    let guided = rank(&input)?;
    assert_eq!(guided["initial"]["scores"], json!(["0"]));
    assert_eq!(guided["focus"]["0"]["parameters"]["N"], "0");
    assert_eq!(guided["focus"]["0"]["allocations"][0]["allocation"], "Z[]");

    input["context"] = json!("[N] -> {[] : N = 1}");
    assert_eq!(rank(&input)?["focus"]["0"]["kind"], "general");
    Ok(())
}

#[test]
fn critical_path_guides_the_first_change() -> Result<()> {
    let faster = rank(&pipeline(0, 15, 1))?;
    let path = faster["focus"]["0"]["path"].as_array().unwrap();
    assert_eq!(path.first().unwrap()["start"], "0");
    assert_eq!(path.last().unwrap()["end"], "13");
    assert_eq!(faster["initial"]["scores"][0], "13");
    assert_eq!(faster["best"]["scores"][0], "10");
    assert_eq!(faster["trials"][0]["verdict"]["kind"], "improved");
    Ok(())
}

#[test]
fn fusion_reduces_the_symbolic_peak_across_the_whole_domain() -> Result<()> {
    let input: Value = serde_json::from_str(FUSION).unwrap();
    let result = rank(&input)?;
    assert_eq!(result["focus"]["0"]["kind"], "symbolic_peak");
    assert_eq!(result["initial"]["scores"], json!(["128"]));
    assert_eq!(result["best"]["scores"], json!(["16"]));
    let map: Relation =
        result["best"]["candidate"]["source"]["schedule_map"].as_str().unwrap().parse()?;
    assert!(map.is_equal(&"{W[i]->[i,0]:0<=i<8; R[i]->[i,1]:0<=i<8}".parse()?)?);
    assert!(
        result["trials"].as_array().unwrap().iter().any(|t| t["verdict"]["kind"] == "precedence")
    );
    verify(&input, &result)?;
    Ok(())
}

#[test]
fn a_serial_search_starts_from_its_peak() -> Result<()> {
    let mut input: Value = serde_json::from_str(FUSION).unwrap();
    input["machine"] = json!({"serial":{"limit":1000,"costs":{},"slots":null}});
    let result = rank(&input)?;
    let focus = &result["focus"]["0"];
    assert_eq!(focus["kind"], "peak");
    assert_eq!(focus["cut"], json!({"ordinal":7}));
    assert_eq!(focus["allocations"].as_array().unwrap().len(), 8);
    assert_eq!(result["initial"]["scores"], json!(["128"]));
    assert_eq!(result["initial"]["excess"], "112");
    assert_eq!(result["best"]["scores"], json!(["16"]));
    verify(&input, &result)
}

#[test]
fn anytime_prefixes_return_only_completed_improvements() -> Result<()> {
    let mut input = pipeline(0, 15, 0);
    let initial = rank(&input)?;
    assert_eq!(initial["trials"], json!([]));
    input["call"]["improve"]["search"] = json!({"attempts":10,"work_budget":0});
    let short = rank(&input)?;
    assert_eq!(short["stop"], "work_budget");
    assert_eq!(short["best"], initial["best"]);
    input["call"]["improve"]["search"] = json!({"attempts":1});
    let first = rank(&input)?;
    let cost = first["work"].as_u64().unwrap() - initial["work"].as_u64().unwrap();
    for (allowance, best) in [(cost - 1, &initial["best"]), (cost, &first["best"])] {
        input["call"]["improve"]["search"] = json!({"attempts":10,"work_budget":allowance});
        let limited = rank(&input)?;
        assert_eq!(limited["stop"], "work_budget");
        assert_eq!(&limited["best"], best);
    }
    input["request_limit"] = json!(initial["work"]);
    assert_eq!(rank(&input), Err(Error::Limit(LimitReason::RequestWork)));
    Ok(())
}

#[test]
fn generated_edits_cannot_reverse_storage_or_original_rules() -> Result<()> {
    let mut input: Value = serde_json::from_str(FUSION).unwrap();
    input["problem"] = problem("domain={W[i]:0<=i<8;R[i]:0<=i<8}");
    let result = rank(&input)?;
    assert!(result["trials"].as_array().unwrap().iter().any(|t| t["verdict"]["kind"] == "storage"));
    let mut supplied = input.clone();
    supplied["call"]["improve"]["seed"]["source"]["schedule_map"] =
        json!("{W[i]->[1,i]:0<=i<8;R[i]->[0,i]:0<=i<8}");
    assert!(matches!(rank(&supplied), Err(Error::Invalid(_))));
    supplied["problem"] = problem("domain={W[i]:0<=i<8;R[i]:0<=i<8}\nflow={W[i]->R[i]}");
    assert!(
        matches!(rank(&supplied),Err(Error::Violation(pair)) if pair.rule==Some("flow".into()))
    );
    input["problem"] = problem("domain={W[i]:0<=i<8;R[i]:0<=i<8}\nreverse={R[i]->W[i]}");
    assert!(
        matches!(rank(&input),Err(Error::Violation(pair)) if pair.rule==Some("reverse".into()))
    );
    Ok(())
}

#[test]
fn the_full_parameter_space_constrains_a_local_cost_model() -> Result<()> {
    let p: Problem = "domain=[N]->{S[i,j]:0<=i,j<N}\nflow={S[i,j]->S[i+1,j-1]}".parse()?;
    let map = "[N]->{S[i,j]->[i,j]:0<=i,j<N}".parse()?;
    let seed = Candidate { name: "row".into(), source: Source::ScheduleMap(map) };
    let model = Objectives {
        context: "[N]->{[]:N=1}".parse()?,
        machine: Machine::Symbolic,
        storage: None,
        tiers: vec![Tier::Worst(Cost::Metric(Metric::Gap("flow".into())))],
    };
    let config = Search { attempts: 20, lookahead: true, work_budget: None, tile_sizes: vec![2] };
    let request = Request::default();
    let result = request.run(|| model.improve(&p, &seed, &config))?;
    assert_eq!(result.stop, Stop::NeighborhoodExhausted);
    assert!(result.trials.iter().any(|trial| {
        matches!(trial.change,Transformation::Interchange{..})
            && matches!(&trial.verdict,Verdict::Precedence(Error::Violation(pair)) if pair.rule==Some("flow".into()))
    }));
    assert!(result.trials.iter().any(|trial| matches!(trial.change, Transformation::Tile { .. })));
    Schedule::from_map(p.clone(), &result.best.schedule_map)?;
    let exact = Request::new(Some(request.total()), None);
    let rerun = exact.run(|| model.improve(&p, &seed, &config))?;
    assert_eq!(result.best.schedule_map, rerun.best.schedule_map);
    let next = Candidate::from(result);
    let resumed = model.improve(&p, &next, &config)?;
    assert_eq!(resumed.baseline.scores, rerun.best.scores);
    Ok(())
}

#[test]
fn malformed_or_ambiguous_search_inputs_do_not_become_partial_results() {
    let mut x: Value = serde_json::from_str(PIPELINE).unwrap();
    x["call"]["improve"]["search"] = json!({"attempts":1});
    assert!(matches!(rank(&x), Err(Error::Invalid(_))));
    let mut x = pipeline(0, 15, 1);
    x["call"]["improve"]["search"]["tile_sizes"] = json!([0]);
    assert!(matches!(rank(&x), Err(Error::Invalid(_))));
    x = pipeline(0, 15, 1);
    for format in [json!(0), json!(2), json!("1")] {
        x["format"] = format;
        assert!(matches!(rank(&x), Err(Error::Invalid(_))));
    }
}

#[test]
fn an_uncapped_peak_still_identifies_live_allocations() -> Result<()> {
    let mut x = pipeline(1, 15, 1);
    x["storage"]["pools"][0]["capacity"] = Value::Null;
    x["tiers"] = json!([{"worst":{"peak":"hbm"}}]);
    let report = rank(&x)?;
    assert_eq!(report["focus"]["0"]["allocations"][0]["bytes"], "8");
    assert_eq!(report["initial"]["scores"], json!(["15"]));
    assert_eq!(report["best"]["scores"], json!(["9"]));
    verify(&x, &report)
}

#[test]
fn unsolved_seeds_preserve_the_solver_error_or_a_proven_cycle() {
    let mut input = json!({
        "machine":"symbolic","format":1,"storage":null,"icosa":env!("CARGO_PKG_VERSION"),"request_limit":null,"workspace_limit":null,"problem":super::problem(include_str!("../../../../tests/data/affine_retry.poly")),
        "context":"{[]}",
        "tiers":[{"worst":{"gap":"order"}}],
        "call":{"improve":{"search":{"attempts":0},"seed":{"name":"base","source":super::solver("pluto",&["B","A"])}}}
    });
    assert!(matches!(rank(&input), Err(Error::Stalled)));
    input["problem"] = problem("domain={A[];B[]}\norder={A[]->B[];B[]->A[]}");
    input["call"]["improve"]["seed"]["source"] = super::solver("shared", &["B", "A"]);
    assert!(matches!(rank(&input), Err(Error::Exhausted)));
    input["machine"] = json!({});
    input["machine"]["timed"] = json!({"limit":1000,"resources":{"capacities":{},"tasks":{
        "A":{"duration":1,"demands":{}},"B":{"duration":1,"demands":{}}
    }}});
    assert!(matches!(rank(&input), Err(Error::Cycle(_))));
}

#[test]
fn solver_seeds_share_the_same_check_and_tie_order() -> Result<()> {
    for solver in ["shared", "pluto", "feautrier", "auto"] {
        let x = json!({"machine":"symbolic","format":1,"storage":null,"icosa":env!("CARGO_PKG_VERSION"),"request_limit":null,"workspace_limit":null,"problem":super::problem("domain={A[i]:0<=i<4; B[i]:0<=i<4}\nread={A[i]->B[i]}"),
            "context":"{[]}",
            "tiers":[{"worst":{"gap":"read"}}],"call":{"improve":{"search":{"attempts":6,"tile_sizes":[2]},"seed":{"name":"base","source":super::solver(solver,&["B","A"])}}}});
        let report = rank(&x)?;
        assert_eq!(report["focus"]["0"]["kind"], "rule");
        verify(&x, &report)?;
    }
    Ok(())
}

fn improve_gap(problem: &str, map: &str, edit: &str) -> Result<()> {
    let x = json!({"machine":"symbolic","format":1,"storage":null,"icosa":env!("CARGO_PKG_VERSION"),"request_limit":null,"workspace_limit":null,"problem":super::problem(problem),"context":"{[]}",
        "tiers":[{"worst":{"gap":"flow"}}],
        "call":{"improve":{"search":{"attempts":24,"tile_sizes":[4]},"seed":{"name":"base","source":{"schedule_map":map}}}}});
    let r = rank(&x)?;
    let improved = r["trials"]
        .as_array()
        .unwrap()
        .iter()
        .find(|t| t["verdict"]["kind"] == "improved")
        .unwrap();
    assert_eq!(improved["change"]["kind"], edit);
    assert_eq!(r["best"]["scores"], json!(["0"]));
    verify(&x, &r)?;
    let map: Relation =
        r["best"]["candidate"]["source"]["schedule_map"].as_str().unwrap().parse()?;
    let expected = map.lex_less_than(&map)?;
    let schedule = Schedule::from_map(problem.parse()?, &map)?;
    assert!(schedule.order(None)?.is_equal(&expected)?);
    Ok(())
}

#[test]
fn band_changes_can_improve_a_named_rule_and_preserve_its_order() -> Result<()> {
    improve_gap(
        "domain={S[i,j]:0<=i,j<4}\nflow={S[i,j]->S[i+1,j]}",
        "{S[i,j]->[i,j]:0<=i,j<4}",
        "interchange",
    )?;
    improve_gap("domain={S[i]:0<=i<4}\nflow={S[i]->S[i+1]}", "{S[i]->[i]:0<=i<4}", "tile")?;
    improve_gap(
        "domain={A[i]:0<=i<4; B[i]:0<=i<4}\nflow={A[i]->A[i+1]}",
        "{A[i]->[i,0]:0<=i<4; B[i]->[i,1]:0<=i<4}",
        "distribute",
    )?;
    improve_gap(
        "domain={A[i]:0<=i<4; B[i]:0<=i<4}\nflow={A[i]->B[i]}",
        "{A[i]->[i,0]:0<=i<4; B[i]->[i+1,1]:0<=i<4}",
        "shift",
    )
}

#[test]
fn wait_guidance_identifies_an_attaining_pair() -> Result<()> {
    let mut x = pipeline(0, 15, 12);
    x["tiers"] = json!([{"worst":{"wait":"send"}}]);
    let report = rank(&x)?;
    let focus = &report["focus"]["0"];
    assert_eq!(focus["kind"], "wait");
    assert_eq!(focus["before"], "PrepareB[]");
    assert_eq!(focus["after"], "SendB[]");
    assert_eq!(focus["producer_end"], "4");
    assert_eq!(focus["consumer_start"], "6");
    assert_eq!(report["best"]["scores"], json!(["0"]));
    verify(&x, &report)
}

#[test]
fn lookahead_can_cross_a_tie_without_committing_it() -> Result<()> {
    let mut x: Value =
        serde_json::from_str(include_str!("../../data/objectives/chains.json")).unwrap();
    x["call"]["improve"]["search"]["lookahead"] = json!(false);
    let greedy = rank(&x)?;
    assert_eq!(greedy["stop"], "neighborhood_exhausted");
    assert_eq!(greedy["best"]["scores"], json!(["14"]));
    assert_eq!(greedy["best_trial"], 0);

    x["call"]["improve"]["search"]["lookahead"] = json!(true);
    let report = rank(&x)?;
    verify(&x, &report)?;
    assert_eq!(report["best"]["scores"], json!(["12"]));
    let trial = usize::try_from(report["best_trial"].as_u64().unwrap()).unwrap();
    let parent = usize::try_from(report["trials"][trial - 1]["parent"].as_u64().unwrap()).unwrap();
    assert!(parent > 0 && parent < trial);
    let tied = &report["trials"][parent - 1];
    assert_eq!(tied["verdict"]["kind"], "tied");
    assert_eq!(tied["verdict"]["result"], report["initial"]);
    assert_eq!(tied["parent"], 0);

    check_lookahead_limits(x, trial, &report, &greedy)
}

fn check_lookahead_limits(
    mut x: Value,
    trial: usize,
    report: &Value,
    greedy: &Value,
) -> Result<()> {
    x["call"]["improve"]["search"]["attempts"] = json!(trial - 1);
    let prefix = rank(&x)?;
    assert_eq!(prefix["best"], greedy["best"]);
    assert_eq!(
        prefix["trials"].as_array().unwrap().as_slice(),
        &report["trials"].as_array().unwrap()[..trial - 1]
    );
    x["call"]["improve"]["search"]["attempts"] = json!(trial);
    let exact = rank(&x)?;
    assert_eq!(exact["best"], report["best"]);
    x["call"]["improve"]["search"]["attempts"] = json!(0);
    let base = rank(&x)?;
    let needed = exact["work"].as_u64().unwrap() - base["work"].as_u64().unwrap();
    for (budget, expected) in [(needed - 1, &base), (needed, &exact)] {
        x["call"]["improve"]["search"] = json!({"attempts":trial+1,"work_budget":budget});
        let limited = rank(&x)?;
        assert_eq!(limited["stop"], "work_budget");
        assert_eq!(limited["best"], expected["best"]);
        assert_eq!(limited["best_trial"], expected["best_trial"]);
    }
    Ok(())
}

#[test]
fn distance_measures_dispatch_including_simultaneous_starts() -> Result<()> {
    // A, C and D launch at zero. B has higher priority but must wait for A.
    let task = json!({"duration":1,"demands":{}});
    let mut x = json!({
        "format":1,"storage":null,"icosa":env!("CARGO_PKG_VERSION"),"request_limit":null,"workspace_limit":null,"context":"{[]}",
        "problem":super::problem("domain={A[];B[];C[];D[]}\nflow={A[]->B[]}\nnear={C[]~D[]}"),
        "machine":{"timed":{"limit":1000,"resources":{"capacities":{},"tasks":{"A":task,"B":task,"C":task,"D":task}}}},
        "tiers":[{"worst":{"distance":"flow"}},{"worst":{"distance":"near"}},{"worst":{"gap":"flow"}}],
        "call":{"rank":{"candidates":[{"name":"base","source":{"schedule_map":"{A[]->[0];B[]->[1];C[]->[2];D[]->[3]}"}}]}}
    });
    let r = rank(&x)?;
    assert_eq!(r["candidates"][0]["scores"], json!(["3", "1", "1"]));
    x["machine"] = json!("symbolic");
    assert!(matches!(rank(&x), Err(Error::Invalid(_))));
    Ok(())
}

#[test]
fn changing_coordinates_alone_cannot_shorten_launch_distance() -> Result<()> {
    let x = json!({
        "format":1,"storage":null,"icosa":env!("CARGO_PKG_VERSION"),"request_limit":null,"workspace_limit":null,"problem":super::problem("domain={S[i]:0<=i<4}\nflow={S[i]->S[i+1]}"),
        "context":"{[]}",
        "machine":{"timed":{"limit":1000,"resources":{"capacities":{},"tasks":{"S":{"duration":1,"demands":{}}}}}},
        "tiers":[{"worst":{"distance":"flow"}},{"worst":{"gap":"flow"}},{"worst":"makespan"}],

        "call":{"improve":{"search":{"attempts":1,"tile_sizes":[4]},"seed":{"name":"base","source":{"schedule_map":"{S[i]->[i]:0<=i<4}"}}}}
    });
    let r = rank(&x)?;
    assert_eq!(r["initial"]["scores"], json!(["1", "1", "4"]));
    assert_eq!(r["best"]["scores"], json!(["1", "0", "4"]));
    verify(&x, &r)
}

#[test]
fn a_selected_map_can_seed_another_search_across_loop_sizes() -> Result<()> {
    let mut x: Value =
        serde_json::from_str(include_str!("../../data/objectives/nest.json")).unwrap();
    let both = rank(&x)?;
    assert_eq!(both["initial"]["scores"], json!(["25"]));
    assert_eq!(both["best"]["scores"], json!(["1"]));
    x["call"]["improve"]["search"]["attempts"] = json!(1);
    let first = rank(&x)?;
    assert_eq!(first["best"]["scores"], json!(["5"]));
    x["call"]["improve"]["seed"] = first["best"]["candidate"].clone();
    let second = rank(&x)?;
    assert_eq!(second["initial"]["scores"], json!(["5"]));
    assert_eq!(both["best"]["observations"], second["best"]["observations"]);
    verify(&x, &second)?;
    x["problem"] = problem("domain=[N]->{W[i,j]:0<=i,j<N;R[i,j]:0<=i,j<N}\nflow={R[i,j]->W[i,j]}");
    assert!(matches!(rank(&x), Err(Error::Violation(_))));
    Ok(())
}
