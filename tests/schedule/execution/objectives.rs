use super::{PIPELINE, problem, rank};
use crate::shared;
use icosa::schedule::objectives::{
    Candidate, Cost, Metric, Objectives, Rejection, Source, Tier, rank_json,
};
use icosa::{Context, Error, Int, Problem, Request, Result, SharedOptions, Solver};
use serde_json::{Value, json};

#[test]
fn pipeline_explains_speed_and_capacity_decisions() -> Result<()> {
    let mut input: Value = serde_json::from_str(PIPELINE).unwrap();
    let result = rank(&input)?;
    assert_eq!(result["winner"], "overlap");
    assert_eq!(result["first_difference"], 0);
    assert_eq!(result["candidates"][0]["scores"], json!(["13", "87", "2"]));
    assert_eq!(result["candidates"][1]["scores"], json!(["10", "85", "0"]));
    let execution = &result["candidates"][1]["observations"][0]["execution"];
    assert_ne!(execution["critical_path"], json!([]));
    input["layout"]["pools"]["pools"][0]["capacity"] = json!("14");
    let capped = rank(&input)?;
    assert_eq!(capped["winner"], "baseline");
    let violation = &capped["candidates"][1]["violations"][0];
    assert_eq!(violation["bytes"], "15");
    assert_eq!(violation["cut"][0], execution["peak_times"]["hbm"]);
    input["layout"]["pools"]["pools"][0]["capacity"] = json!("8");
    assert!(rank(&input)?["winner"].is_null());
    Ok(())
}

#[test]
fn exact_costs_separate_joint_and_independent_maxima() -> Result<()> {
    let square = json!({"positive":{"sum":["makespan",{"constant":-1}]}});
    let sum = json!({"sum":[{"gap":"left"},{"gap":"right"}]});
    let mut input = json!({
        "layout":"none","icosa":env!("CARGO_PKG_VERSION"),"request_limit":null,"workspace_limit":null,"costs":{},"problem":super::problem("domain=[N]->{A[]:0<=N<=2;B[]:0<=N<=2;C[]:0<=N<=2}\nleft={A[]->B[]}\nright={B[]->C[]}"),
        "context":"[N]->{[]:0<=N<=2}","limit":1000,
        "machine":{"timed":{"capacities":{},"tasks":{"A":{"duration":1,"demands":{}},"B":{"duration":1,"demands":{}},"C":{"duration":1,"demands":{}}}}},
        "call":{"rank":{"candidates":[{"name":"base","source":{"schedule_map":"[N]->{A[]->[0]:0<=N<=2;B[]->[N+1]:0<=N<=2;C[]->[4]:0<=N<=2}"}}]}},
        "tiers":[{"worst":sum},{"independent":sum},{"worst":{"maximum":[{"product":[square,square]},{"constant":1}]}}]
    });
    let result = rank(&input)?;
    assert_eq!(result["candidates"][0]["scores"], json!(["4", "6", "4"]));
    assert_eq!(result["candidates"][0]["terms"][1], json!(["3", "3"]));
    input["machine"] = json!("symbolic");
    assert!(matches!(rank(&input), Err(Error::Unsupported(_))));
    input["tiers"] = json!([{"independent":sum}]);
    assert_eq!(rank(&input)?["candidates"][0]["scores"], json!(["6"]));
    let huge = Cost::Product(vec![Cost::Constant(i64::MAX); 4]);
    assert!(huge.evaluate(&std::collections::BTreeMap::new())? > Int::from(u128::MAX));
    Ok(())
}

#[test]
fn invalid_inputs_and_limited_search_cannot_select_an_incumbent() {
    let mut x = json!({
        "machine":"symbolic","layout":"none","icosa":env!("CARGO_PKG_VERSION"),"request_limit":null,"workspace_limit":null,"costs":{},"problem":super::problem("domain={A[];B[]}\nread={A[]->B[]}"),
        "context":"{[]}","limit":1000,"tiers":[{"worst":{"gap":"read"}}],
        "call":{"rank":{"candidates":[{"name":"external","source":{"schedule_map":"{A[]->[1];B[]->[2]}"}}]}}
    });
    for bad in
        ["{A[]->[0]}", "{A[]->[0];B[]->[0]}", "{A[]->[2];B[]->[1]}", "{A[]->[1];A[]->[2];B[]->[3]}"]
    {
        x["call"]["rank"]["candidates"][0]["source"]["schedule_map"] = json!(bad);
        assert!(rank(&x).is_err());
    }
    x["call"]["rank"]["candidates"] = json!([{"name":"baseline","source":super::solver("pluto",&[])},{"name":"search","source":{"family":SharedOptions{budget:1,max_offset:1,..Default::default()}}}]);
    assert!(matches!(rank(&x), Err(Error::Limit(_))));
    x["call"]["rank"]["candidates"][1]["source"]["family"]["budget"] = json!(1000);
    x["tiers"] = json!([{"worst":{"gap":"typo"}}]);
    assert_eq!(rank(&x).unwrap_err().name(), "invalid_input");
    x["tiers"] = json!([{"worst":"makespan"}]);
    x["machine"] = json!({});
    x["machine"]["timed"] = json!({"capacities":{},"tasks":{"A":{"duration":1,"demands":{}}}});
    assert_eq!(rank(&x).unwrap_err().name(), "invalid_input");
    x["machine"]["timed"]["tasks"]["B"] = json!({"duration":1,"demands":{}});
    x["problem"] = problem("domain={A[];B[]}\nread={A[]->B[];B[]->A[]}");
    assert!(matches!(rank(&x), Err(Error::Cycle(_))));
}

#[test]
fn baseline_and_family_share_limits_and_deterministic_ties() -> Result<()> {
    let problem: Problem = "domain={A[];B[]}\nread={A[]->B[]}".parse()?;
    let spec = Objectives {
        context: "{[]}".parse()?,
        limit: 1000,
        layout: icosa::schedule::objectives::Layout::None,
        machine: icosa::schedule::objectives::Machine::Symbolic,
        costs: [].into(),
        tiers: vec![Tier::Worst(Cost::Metric(Metric::Gap("read".to_owned())))],
    };
    let candidates = [
        Candidate {
            name: "base".into(),
            source: Source::ScheduleMap("{A[]->[0];B[]->[9]}".parse()?),
        },
        Candidate {
            name: "family".into(),
            source: Source::Family(SharedOptions { max_offset: 1, ..SharedOptions::default() }),
        },
    ];
    let run = |request: &Request| request.run(|| spec.rank(&problem, &candidates));
    let r = Request::default();
    let ranked = run(&r)?;
    assert_eq!(ranked.winner.as_deref(), Some("family#1"));
    assert_eq!(ranked.candidates.len(), 4);
    let exact = Request::new(Some(r.total()), None);
    assert_eq!(run(&exact)?.winner, ranked.winner);
    assert!(matches!(run(&Request::new(Some(r.total() - 1), None)), Err(Error::Limit(_))));
    let cancelled = Request::default();
    cancelled.cancel();
    assert!(matches!(run(&cancelled), Err(Error::Cancelled)));
    for workers in [1, 3].into_iter().filter(|&w| w == 1 || cfg!(feature = "parallel")) {
        assert_eq!(Context::new(workers)?.run(|| run(&Request::default()))?.winner, ranked.winner);
    }
    Ok(())
}

#[test]
fn a_repeated_resource_or_task_name_is_rejected() {
    for (once, twice) in [
        (r#""gpu": 1, "link": 1, "host": 1"#, r#""gpu": 1, "gpu": 9, "link": 1, "host": 1"#),
        (r#""demands": {"host": 1}"#, r#""demands": {"host": 1, "host": 0}"#),
        (r#""WaitA": {"#, r#""WaitA": {"duration": 9, "demands": {}}, "WaitA": {"#),
    ] {
        let repeated = PIPELINE.replacen(once, twice, 1);
        assert_ne!(repeated, PIPELINE);
        assert!(matches!(rank_json(&repeated), Err(Error::Invalid(_))));
    }
}

#[test]
fn duplicates_refer_to_the_first_matching_map_across_sources() -> Result<()> {
    let problem: Problem = "domain={A[];B[]}\nread={A[]->B[]}".parse()?;
    let spec = Objectives {
        context: "{[]}".parse()?,
        limit: 1000,
        layout: icosa::schedule::objectives::Layout::None,
        machine: icosa::schedule::objectives::Machine::Symbolic,
        costs: [].into(),
        tiers: vec![Tier::Worst(Cost::Constant(1))],
    };
    let strategy = SharedOptions::default();
    let solved = shared(&problem, &strategy)?.map()?;
    let external = "{A[]->[0];B[]->[9]}".parse::<icosa::Relation>()?;
    let candidate = |name: &str, source| Candidate { name: name.into(), source };
    let ranked = spec.rank(
        &problem,
        &[
            candidate("base", Source::Solve(Solver::Shared(strategy.clone()))),
            candidate("second", Source::ScheduleMap(external.clone())),
            candidate("copy", Source::ScheduleMap(solved)),
            candidate("another", Source::ScheduleMap(external)),
            candidate("retry", Source::Solve(Solver::Shared(strategy))),
        ],
    )?;
    assert_eq!(ranked.baseline, "base");
    assert_eq!(ranked.winner.as_deref(), Some("base"));
    assert_eq!(ranked.first_difference, None);
    let names: Vec<_> = ranked.candidates.iter().map(|c| c.name.as_str()).collect();
    assert_eq!(names, ["base", "second"]);
    let duplicates: Vec<_> = ranked
        .rejected
        .iter()
        .map(|(name, reason)| {
            let Rejection::Duplicate(first) = reason else { panic!("unexpected rejection") };
            (name.as_str(), first.as_str())
        })
        .collect();
    assert_eq!(duplicates, [("copy", "base"), ("another", "second"), ("retry", "base")]);
    Ok(())
}

#[test]
fn affine_stall_is_distinct_from_no_fit() -> Result<()> {
    let x = json!({"machine":"symbolic","layout":"none","icosa":env!("CARGO_PKG_VERSION"),"request_limit":null,"workspace_limit":null,"costs":{},"problem":super::problem(include_str!("../../data/affine_retry.poly")),"context":"{[]}","limit":1000,
        "tiers":[{"worst":{"gap":"order"}}],"call":{"rank":{"candidates":[
            {"name":"base","source":super::solver("pluto",&["B","A"])},
            {"name":"retry","source":super::solver("feautrier",&["B","A"])}]}}});
    let r = rank(&x)?;
    assert_eq!(r["rejected"][0]["reason"], "stalled");
    assert_eq!(r["winner"], "retry");
    Ok(())
}

#[test]
fn closer_clock_coordinates_can_hide_a_slower_execution() -> Result<()> {
    let mut x: Value = serde_json::from_str(PIPELINE).unwrap();
    x["tiers"] = json!([{"worst":{"gap":"complete"}},{"worst":"makespan"}]);
    let r = rank(&x)?;
    assert_eq!(r["winner"], "baseline");
    assert_eq!(r["candidates"][0]["scores"], json!(["1", "13"]));
    assert_eq!(r["candidates"][1]["scores"], json!(["3", "10"]));
    Ok(())
}

#[test]
fn a_storage_hold_cannot_supply_a_missing_timing_edge() -> Result<()> {
    let mut x = json!({"icosa":env!("CARGO_PKG_VERSION"),"request_limit":null,"workspace_limit":null,"costs":{},"problem":super::problem("domain={A[];B[]}"),"context":"{[]}","limit":1000,
        "machine":{"timed":{"capacities":{},"tasks":{"A":{"duration":2,"demands":{}},"B":{"duration":1,"demands":{}}}}},
        "layout":{"pools":{"values":"{X[]}","acquires":"{A[]->X[]}","holds":"{B[]->X[]}","backing":"{X[]->X[]}","bytes":"{X[]->[4]}",
                    "pools":[{"name":"ram","allocations":"{X[]}","capacity":"3"}]}},
        "tiers":[{"worst":{"peak":"ram"}}],"call":{"rank":{"candidates":[{"name":"base","source":{"schedule_map":"{A[]->[0];B[]->[1]}"}}]}}});
    assert_eq!(rank(&x).unwrap_err().name(), "invalid_input");
    x["problem"] = problem("domain={A[];B[]}\nready={A[]->B[]}");
    let timed = rank(&x)?;
    x["machine"] = json!("symbolic");
    let symbolic = rank(&x)?;
    for r in [timed, symbolic] {
        assert_eq!(r["candidates"][0]["scores"], json!(["4"]));
        assert_eq!(r["candidates"][0]["violations"][0]["bytes"], "4");
        assert_eq!(r["candidates"][0]["excess"], "1");
        assert!(r["winner"].is_null());
    }
    Ok(())
}

#[test]
fn sparse_validation_and_original_tie_order() -> Result<()> {
    let domain = (0..257).map(|i| format!("S{i}[]")).collect::<Vec<_>>().join(";");
    let times = (0..257).map(|i| format!("S{i}[]->[{i}]")).collect::<Vec<_>>().join(";");
    let mut x = json!({"machine":"symbolic","layout":"none","icosa":env!("CARGO_PKG_VERSION"),"request_limit":null,"workspace_limit":null,"costs":{},"problem":super::problem(&format!("domain={{{domain}}}\nread={{S0[]->S256[]}}")),"context":"{[]}","limit":1000,
        "tiers":[{"worst":{"gap":"read"}}],"call":{"rank":{"candidates":[{"name":"base","source":{"schedule_map":format!("{{{times}}}")}}]}}});
    assert_eq!(rank(&x)?["candidates"][0]["scores"], json!(["256"]));
    x["problem"] = problem("# tie_break = B A\ndomain={A[];B[]}\nread={A[]~B[]}");
    x["call"]["rank"]["candidates"] = json!([{"name":"base","source":super::solver("shared",&["B","A"])},{"name":"other","source":super::solver("shared",&["A","B"])}]);
    let r = rank(&x)?;
    assert_eq!(r["candidates"].as_array().unwrap().len(), 2);
    Ok(())
}

#[test]
fn ranking_files_require_one_complete_call() -> Result<()> {
    let mut x: Value = serde_json::from_str(PIPELINE).unwrap();
    for key in ["request_limit", "workspace_limit", "costs", "machine", "layout", "call", "icosa"] {
        let mut copy = x.clone();
        copy.as_object_mut().unwrap().remove(key);
        assert!(rank(&copy).is_err(), "{key}");
    }
    x["call"]["rank"]["candidates"] = json!([{"name":"base","source":super::solver("shared",&[])},{"name":"all","source":{"family":SharedOptions::default()}}]);
    x["problem"] = problem("domain={A[];B[]}\nread={A[]->B[]}");
    x["layout"] = json!("none");
    x["machine"] = json!("symbolic");
    x["tiers"] = json!([{"worst":{"gap":"read"}}]);
    let report = rank(&x)?;
    assert_eq!(report["exhaustive_families"], json!(["all"]));
    assert!(report["candidates"][0]["schedule_map"].is_string());
    for source in [
        json!({"solve":{"unknown":{}}}),
        json!({"family":{"fusion":"joint"}}),
        json!({"schedule_map":"{A[]->[0];B[]->[1]}","budget":1}),
    ] {
        x["call"]["rank"]["candidates"][1]["source"] = source;
        assert!(rank(&x).is_err());
    }
    x["call"]["rank"]["candidates"][1]["source"] = super::solver("pluto", &[]);
    x["call"]["improve"] = json!({});
    assert!(rank(&x).is_err());
    Ok(())
}

#[test]
fn a_map_without_a_floor_form_can_win() -> Result<()> {
    let r = rank(
        &json!({"machine":"symbolic","layout":"none","icosa":env!("CARGO_PKG_VERSION"),"request_limit":null,"workspace_limit":null,"costs":{},"problem":super::problem("domain={A[i]:0<=i<8}\nstep={A[i]->A[i+2]}"),
        "context":"{[]}","limit":1000,"tiers":[{"worst":{"gap":"step"}}],"call":{"rank":{"candidates":[
            {"name":"base","source":{"schedule_map":"{A[i]->[i]:0<=i<8}"}},
            {"name":"parity","source":{"schedule_map":"{A[i]->[i%2,i]:0<=i<8}"}}]}}}),
    )?;
    assert_eq!(r["winner"], "parity");
    assert_eq!(r["candidates"][0]["scores"], json!(["2"]));
    assert_eq!(r["candidates"][1]["scores"], json!(["0"]));
    Ok(())
}

#[test]
fn serial_orders_use_every_coordinate_and_charge_intervening_work() -> Result<()> {
    let mut file = json!({
        "icosa":env!("CARGO_PKG_VERSION"),"request_limit":null,"workspace_limit":null,
        "problem":problem("domain={A[];B[];C[]}\nread={A[]->C[]}"),
        "context":"{[]}","limit":3,"machine":"serial","layout":"none","costs":{"B":7},
        "tiers":[{"worst":{"work":"read"}}],
        "call":{"rank":{"candidates":[
            {"name":"far","source":{"schedule_map":"{A[]->[0,0];B[]->[0,1];C[]->[0,2]}"}},
            {"name":"near","source":{"schedule_map":"{A[]->[0,0];C[]->[0,1];B[]->[0,2]}"}}
        ]}}
    });
    let replay = rank(&file)?;
    assert_eq!(replay["winner"], "near");
    assert_eq!(replay["candidates"][0]["scores"], json!(["7"]));
    assert_eq!(replay["candidates"][1]["serial"]["gaps"]["read"]["cost"], "0");
    assert_eq!(replay["candidates"][0]["observations"][0]["parameters"], json!({}));
    let work = replay["work"].as_u64().unwrap();
    file["request_limit"] = json!(work);
    assert_eq!(rank(&file)?, replay);
    file["request_limit"] = json!(work - 1);
    assert!(matches!(rank(&file), Err(Error::Limit(_))));
    file["request_limit"] = Value::Null;
    file["workspace_limit"] = json!(0);
    assert!(matches!(rank(&file), Err(Error::Limit(_))));
    Ok(())
}

#[test]
fn replay_best_and_reprice_a_symbolic_family() -> Result<()> {
    let family = SharedOptions { max_offset: 1, ..Default::default() };
    let mut file: Value =
        serde_json::from_str(include_str!("../../data/objectives/fusion.json")).unwrap();
    file["tiers"] = json!([]);
    file["machine"] = json!("serial");
    file["call"] = json!({"best":{"family":family,"memory_time":[0,1]}});
    let measured = replay_limits(&file)?;
    assert!(measured["schedule_map"].is_string());
    assert_eq!(measured["summary"]["peaks"][0]["physical"], "16");
    assert_eq!(measured["excess"], "0");
    file["call"]["best"].as_object_mut().unwrap().remove("memory_time");
    assert!(rank(&file).is_err());
    file["call"] = json!({"frontier":{"family":family}});
    assert!(rank(&file).is_err());
    file["machine"] = json!("symbolic");
    let front = replay_limits(&file)?;
    assert_eq!(front["choices"][0]["peaks"]["ram"], "16");
    file["tiers"] = json!([{"worst":{"peak":"ram"}}]);
    for map in [&measured["schedule_map"], &front["choices"][0]["schedule_map"]] {
        file["call"] =
            json!({"rank":{"candidates":[{"name":"again","source":{"schedule_map":map}}]}});
        let report = rank(&file)?;
        let checked = &report["candidates"][0];
        let clock: icosa::Relation = checked["schedule_map"].as_str().unwrap().parse()?;
        assert!(clock.is_equal(&map.as_str().unwrap().parse()?)?);
        assert_eq!(checked["scores"], json!(["16"]));
    }
    Ok(())
}

#[test]
fn duplicate_override_and_duplicate_price_are_rejected() -> Result<()> {
    let mut file: Value = serde_json::from_str(PIPELINE).unwrap();
    let task =
        json!({"statement":"WaitA","coordinates":[],"task":{"duration":1,"demands":{"host":1}}});
    file["machine"]["timed"]["overrides"] = json!([task]);
    rank(&file)?;
    file["machine"]["timed"]["overrides"] = json!([task, task]);
    assert!(rank(&file).is_err());
    file["machine"] = json!("serial");
    file["tiers"] = json!([{"worst":{"work":"send"}}]);
    file["costs"] = json!({"WaitA":1});
    let input = file.to_string();
    rank_json(&input)?;
    let repeated = input.replace(r#""WaitA":1"#, r#""WaitA":1,"WaitA":2"#);
    assert_ne!(repeated, input);
    assert!(rank_json(&repeated).is_err());
    Ok(())
}

fn replay_limits(input: &Value) -> Result<Value> {
    let mut file = input.clone();
    let report = rank(&file)?;
    let work = report["work"].as_u64().unwrap();
    file["request_limit"] = json!(work);
    assert_eq!(rank(&file)?, report);
    file["request_limit"] = json!(work - 1);
    assert!(matches!(rank(&file), Err(Error::Limit(icosa::LimitReason::RequestWork))));
    file["request_limit"] = Value::Null;
    file["workspace_limit"] = json!(0);
    assert!(matches!(rank(&file), Err(Error::Limit(icosa::LimitReason::Workspace { .. }))));
    Ok(report)
}

#[test]
fn file_limits_also_cover_guided_search_and_timed_ranking() -> Result<()> {
    for text in [PIPELINE, include_str!("../../data/objectives/fusion.json")] {
        let file: Value = serde_json::from_str(text).unwrap();
        replay_limits(&file)?;
        assert!(matches!(Request::default().run(|| rank(&file)), Err(Error::Invalid(_))));
    }
    Ok(())
}

#[test]
fn serial_replay_validates_slot_sizes_and_budget() -> Result<()> {
    let mut file: Value =
        serde_json::from_str(include_str!("../../data/objectives/fusion.json")).unwrap();
    file["machine"] = json!("serial");
    file["layout"] =
        json!({"slots":{"budget":"7","outputs":[["W",icosa::Expr::constant(8),["flow"]]]}});
    file["tiers"] = json!([]);
    file["call"] = json!({"best":{"family":SharedOptions::default(),"memory_time":null}});
    assert!(matches!(rank(&file), Err(Error::MemoryBudget { reserved: 8, .. })));
    file["layout"]["slots"]["budget"] = json!("8");
    let result = replay_limits(&file)?;
    assert_eq!(result["summary"]["slots"]["reserved_bytes"], "8");
    file["layout"]["slots"]["outputs"][0][1] = json!({"floor":[icosa::Expr::constant(8),"0"]});
    assert!(rank(&file).is_err());
    Ok(())
}
