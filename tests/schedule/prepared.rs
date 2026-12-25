use crate::{controlled, nm, shared};
use icosa::algebra::Index;
use icosa::schedule::Entry;
use icosa::schedule::OrderFailure::{self, MissingClock, Reversed, Unordered};
use icosa::{
    Affine, Error, Int, Point, Problem, Relation, Request, Result, Set, Values,
    runtime::Limit,
    schedule::{Fork, Level, OrderWitness, SharedOptions, Times},
};
use std::cmp::Ordering;

type Witness = Result<Option<OrderWitness>>;

/// A comma joins statements in one child. A bar separates children.
fn fork(depth: usize, children: &str) -> Fork {
    let group = |g: &str| g.split(',').filter(|s| !s.is_empty()).map(nm).collect();
    Fork { depth, unordered: true, children: children.split('|').map(group).collect() }
}

fn times(clock: &str) -> Result<Times> {
    Times::from_maps([&clock.parse::<Relation>()?])
}

fn forked(clock: &str, depth: usize, children: &str) -> Result<Times> {
    times(clock)?.forked(&[fork(depth, children)])
}

/// Check both answers. A witness must be a requested pair that fails alone.
fn expect(order: &Times, required: &str, reason: Option<OrderFailure>) -> Witness {
    let relation: Relation = required.parse()?;
    assert_eq!(order.guarantees(&relation)?, reason.is_none(), "{required}");
    let witness = order.counterexample(&relation)?;
    assert_eq!(witness.as_ref().map(|w| w.reason), reason, "{required}");
    if let Some(w) = &witness {
        let names = w.parameters.keys().map(ToString::to_string).collect::<Vec<_>>().join(",");
        let bound: Vec<_> = w.parameters.iter().map(|(k, v)| format!(" and {k} = {v}")).collect();
        let pair = format!("{{ {} -> {} : true{} }}", w.before, w.after, bound.concat());
        let pair: Relation = format!("[{names}] -> {pair}").parse()?;
        assert!(pair.is_subset(&relation)?, "{required} {w:?}");
        assert_eq!(order.counterexample(&pair)?.map(|v| v.reason), reason);
    }
    Ok(witness)
}

#[test]
fn order_fixtures() -> Result<()> {
    let rows: Vec<&str> = include_str!("../../docs/proofs/order.tsv").lines().collect();
    assert_eq!((rows[0], rows.len()), ("case\tclock\tchildren\tprefix\trequired\tguaranteed", 12));
    for row in &rows[1..] {
        let fields: Vec<&str> = row.split('\t').collect();
        let [case, clock, children, prefix, required, guaranteed] = fields[..] else {
            panic!("{row}")
        };
        let reason = match case {
            "reverse" => Some(Reversed),
            "missing_target" | "parameter_hole" => Some(MissingClock),
            "full_tie" | "prefix_tie" | "root_unordered" => Some(Unordered),
            _ => None,
        };
        assert_eq!(guaranteed == "true", reason.is_none(), "{case}");
        let order = if children == "-" {
            times(clock)?
        } else {
            // The prefix holds the leading clock coordinates that the children share.
            let prefix = prefix.parse::<Relation>()?.range()?;
            forked(clock, prefix.spaces().next().unwrap().arity(), children)?
        };
        expect(&order, required, reason)?;
    }
    Ok(())
}

#[test]
fn constant_decisions_apply_only_to_tied_prefixes_inside_the_domain() -> Result<()> {
    let clock = "[N] -> { A[i] -> [N,i,4,100+i] : i>=0; B[j] -> [N,j,5,-j] : j>=0 }";
    let order = times(clock)?;
    expect(&order, "{ A[i] -> B[j] : 0<=i<=j }", None)?;
    expect(&order, "{ A[i] -> B[i-1] : i>0 }", Some(Reversed))?;
    expect(&order, "{ B[i] -> A[i+1] : i>=0 }", None)?;
    expect(&order, "{ B[i] -> A[i] : i>=0 }", Some(Reversed))?;
    expect(&order, "{ A[-1] -> B[0] }", Some(MissingClock))?;
    let tied = times("[N] -> { A[i] -> [N]; B[i] -> [N] }")?;
    expect(&tied, "{ A[1] -> B[2] }", Some(Unordered))?;
    Ok(())
}

#[test]
fn prepared_domains_keep_implicit_outputs_and_guarded_branches() -> Result<()> {
    let order = times("{ A[i] -> [t] : 2t=i; B[j] -> [j] : j>0; B[j] -> [-j] : j<0 }")?;
    expect(&order, "{ A[3] -> B[2] }", Some(MissingClock))?;
    expect(&order, "{ A[-2] -> B[0] }", Some(MissingClock))?;
    expect(&order, "{ A[2] -> B[-2]; A[2] -> B[2] }", None)?;
    expect(&order, "{ B[-1] -> A[2] }", Some(Unordered))?;
    Ok(())
}

#[test]
fn a_conflict_can_be_sampled_without_expanding_the_clock_product() -> Result<()> {
    let branches = (0..257).map(|i| format!("B[{i}] -> [{i}]")).collect::<Vec<_>>().join("; ");
    let order = times(&format!("{{ A[i] -> [i]; {branches} }}"))?;
    let edges = (0..257).map(|i| format!("A[{i}] -> B[{i}]")).collect::<Vec<_>>().join("; ");
    expect(&order, &format!("{{ {edges} }}"), Some(Unordered))?;
    Ok(())
}

#[test]
fn concurrent_queries_share_targets_and_keep_request_state_separate() -> Result<()> {
    let clock = "[N] -> { A[i] -> [i,0]; B[j] -> [j,1] : 0<=j<N; C[k] -> [k,2] }";
    let order = forked(clock, 1, "A,C|B")?;
    let tied = "[N] -> { A[i] -> B[i] : 0<=i<N }".parse()?;
    let early = "[N] -> { C[i-1] -> B[i] : 0<=i<N }".parse()?;
    let start = std::sync::Barrier::new(2);
    std::thread::scope(|scope| {
        let other = scope.spawn(|| {
            start.wait();
            Request::default().run(|| order.guarantees(&early))
        });
        start.wait();
        let witness = Request::default().run(|| order.counterexample(&tied))?;
        assert_eq!(witness.unwrap().reason, Unordered);
        assert!(other.join().unwrap()?);
        Ok::<_, Error>(())
    })?;
    expect(&order, "[N] -> { A[0] -> B[N] }", Some(MissingClock))?;
    Ok(())
}

#[test]
fn malformed_clocks_and_forks_are_invalid() -> Result<()> {
    for clock in [
        "{ A[i] -> [i]; B[i] -> [i,0] }",
        "{ A[i] -> [j] : i <= j <= i+1 }",
        "[N] -> { A[i] -> [j] : j = i or j = N }",
    ] {
        assert!(matches!(times(clock), Err(Error::Invalid(_))), "{clock}");
    }
    let clock = "{ A[i] -> [i,0] : i >= 0; B[i] -> [i,1] : i >= 0 }";
    forked(clock, 2, "A|B")?;
    let two_spaces = "{ A[i] -> [i,0]; A[i,j] -> [i,1]; B[i] -> [i,2] }";
    let tied = "{ A[i] -> [i,0]; B[i] -> [i,1]; C[i] -> [i,2] }";
    for (clock, depth, children) in [
        (clock, 1, "A,B"),
        (clock, 1, "A|"),
        (clock, 1, "A|A,B"),
        (clock, 1, "A|C"),
        (clock, 3, "A|B"),
        (two_spaces, 1, "A|B"),
        (tied, 1, "A|B"),
    ] {
        let order = forked(clock, depth, children);
        assert!(matches!(order, Err(Error::Invalid(_))), "{clock} {depth} {children}");
    }
    // C starts at another first coordinate, so no fork has to name it.
    forked("{ A[i] -> [0,i,0]; B[i] -> [0,i,1]; C[i] -> [1,i,0] }", 2, "A|B")?;
    Ok(())
}

#[test]
fn nested_forks_apply_only_where_children_separate() -> Result<()> {
    let clock = "{ A[i] -> [i,0]; B[i] -> [i,1]; C[i] -> [i,2] }";
    for forks in [[fork(0, "A,B|C"), fork(1, "A|B")], [fork(1, "A|B"), fork(0, "C|B,A")]] {
        let order = times(clock)?.forked(&forks)?;
        expect(&order, "{ A[i] -> B[i] }", Some(Unordered))?;
        expect(&order, "{ B[0] -> C[7] }", Some(Unordered))?;
        expect(&order, "{ A[i] -> B[i+1]; B[i] -> A[i+1]; A[i] -> A[i+1] }", None)?;
    }
    Ok(())
}

#[test]
fn forks_at_one_depth_nest_in_list_order() -> Result<()> {
    let clock = "{ A[i] -> [i,2]; B[i] -> [i,1]; C[i] -> [i,0] }";
    let outer = Fork { unordered: false, ..fork(1, "A|B,C") };
    let order = times(clock)?.forked(&[outer.clone(), fork(1, "B|C")])?;
    expect(&order, "{ A[i] -> B[i]; A[i] -> C[i]; B[i] -> A[i+1]; C[i] -> B[i+1] }", None)?;
    expect(&order, "{ B[i] -> A[i] }", Some(Reversed))?;
    expect(&order, "{ C[i] -> B[i] }", Some(Unordered))?;
    // A is not in the outermost fork here, but ties with both of its children.
    let swapped = times(clock)?.forked(&[fork(1, "B|C"), outer]);
    assert!(matches!(swapped, Err(Error::Invalid(_))));
    Ok(())
}

#[test]
fn empty_unbounded_and_parametric_requests() -> Result<()> {
    let empty = Times::from_maps([&Relation::default()])?;
    assert!(empty.guarantees(&Relation::default())?);
    expect(&empty, "{ A[0] -> B[0] }", Some(MissingClock))?;
    let order = times("{ A[i] -> [i]; B[i] -> [i+1] }")?;
    assert_eq!(order.counterexample(&Relation::default())?, None);
    expect(&order, "{ A[i] -> B[j] : j >= i }", None)?;
    let w = expect(&order, "{ A[i] -> B[j] : j >= i - 1 }", Some(Unordered))?.unwrap();
    assert_eq!(&w.before.coordinates[0] - 1, w.after.coordinates[0]);
    let order = times("[N] -> { A[i] -> [i] : 0<=i<N; B[i] -> [N-i] : 0<=i<N }")?;
    expect(&order, "[N] -> { A[i] -> B[i] : 0 <= i and 2i < N }", None)?;
    let required = "[M,N] -> { A[i] -> B[i] : 0 <= i < N and 2i <= N and M = 7 }";
    let w = expect(&order, required, Some(Unordered))?.unwrap();
    assert_eq!(w.parameters[&nm("M")], Int::from(7));
    assert_eq!(&w.before.coordinates[0] * 2, w.parameters[&nm("N")]);
    Ok(())
}

#[test]
fn agrees_with_a_checked_schedule_inside_its_domain() -> Result<()> {
    let problem: Problem =
        "domain=[N]->{ A[i]:0<=i<N; B[i]:0<=i<N }\nr=[N]->{ A[i]->B[i]; B[i]->A[i+1] }".parse()?;
    let schedule = shared(&problem, &SharedOptions::default())?;
    let order = Times::from_maps([&schedule.map()?])?;
    for query in ["A[i]->B[i] : 0<=i<N", "B[i]->A[i] : 0<=i<N", "A[i]->A[j] : 0<=i<j<N"] {
        let query: Relation = format!("[N]->{{ {query} }}").parse()?;
        assert_eq!(order.guarantees(&query)?, schedule.guarantees(&query)?, "{query:?}");
    }
    let outside = "[N]->{ A[i]->B[i] : 0<=i<=N }";
    assert!(schedule.guarantees(&outside.parse()?).is_err());
    expect(&order, outside, Some(MissingClock))?;
    Ok(())
}

#[test]
fn work_limits_and_cancellation_are_inconclusive() -> Result<()> {
    let order = || forked("{ A[i] -> [i,0]; B[i] -> [i,1] }", 1, "A|B");
    let (before, _) = controlled(|| order()?.guarantees(&"{ A[i] -> B[j] : i < j }".parse()?))?;
    assert!(before);
    let (w, _) = controlled(|| order()?.counterexample(&"{ A[i] -> B[j] : i <= j }".parse()?))?;
    assert_eq!(w.map(|w| w.reason), Some(Unordered));
    Ok(())
}

/// Floor clock with a guarded hole. Children A,C and B split on the first time.
fn oracle(a: &str, i: i64, b: &str, j: i64) -> Option<OrderFailure> {
    let time = |name: &str, at: i64| match name {
        "A" if (0..6).contains(&at) => Some([at / 2, 0, at]),
        "B" if (0..6).contains(&at) => Some([at / 3, 1, at]),
        "C" if (0..6).contains(&at) && at / 2 != 1 => Some([at / 2, at % 2, 0]),
        _ => None,
    };
    let (Some(early), Some(late)) = (time(a, i), time(b, j)) else { return Some(MissingClock) };
    if (a == "B") != (b == "B") && early[0] == late[0] {
        return Some(Unordered);
    }
    match early.cmp(&late) {
        Ordering::Less => None,
        Ordering::Equal if (a, i) != (b, j) => Some(Unordered),
        _ => Some(Reversed),
    }
}

#[test]
fn single_pairs_match_a_finite_oracle_for_either_child_order() -> Result<()> {
    let clock =
        "{ A[i] -> [floor(i/2), 0, i] : 0 <= i < 6; B[i] -> [floor(i/3), 1, i] : 0 <= i < 6;
        C[i] -> [floor(i/2), i % 2, 0] : 0 <= i < 6 and floor(i/2) != 1 }";
    let orders = [forked(clock, 1, "A,C|B")?, forked(clock, 1, "B|C,A")?];
    for (a, b) in ["A", "B", "C"].into_iter().flat_map(|a| ["A", "B", "C"].map(|b| (a, b))) {
        for (i, j) in (-1..6).flat_map(|i| (-1..6).map(move |j| (i, j))) {
            let reason = oracle(a, i, b, j);
            let required: Relation = format!("{{ {a}[{i}] -> {b}[{j}] }}").parse()?;
            assert_eq!(orders[1].guarantees(&required)?, reason.is_none(), "{a}{i} {b}{j}");
            let (before, after) = (Point::new(a, [i]), Point::new(b, [j]));
            let parameters = Values::new();
            let witness =
                reason.map(|reason| OrderWitness { rule: None, before, after, parameters, reason });
            assert_eq!(orders[0].counterexample(&required)?, witness);
        }
    }
    let edge = |e: &str| format!("{{ {e} and 0 <= i < 6 and 0 <= j < 6 }}");
    expect(&orders[0], &edge("A[i] -> B[j] : floor(i/2) < floor(j/3)"), None)?;
    expect(&orders[1], &edge("B[j] -> A[i] : floor(j/3) < floor(i/2)"), None)?;
    expect(&orders[1], &edge("A[i] -> B[j] : floor(i/2) <= floor(j/3)"), Some(Unordered))?;
    Ok(())
}

#[test]
fn borrowed_clock_maps_match_their_union_after_inputs_are_dropped() -> Result<()> {
    let (borrowed, merged) = {
        let clocks: [Relation; 4] = [
            "[N,M] -> { A[i] -> [i,0] : 0 <= i < N }".parse()?,
            "[M,N] -> { A[i] -> [i,0] : N <= i < M }".parse()?,
            "{ B[i] -> [i,1] }".parse()?,
            "[Unused] -> { }".parse()?,
        ];
        let forks = [fork(1, "B|A")];
        (
            Times::from_maps(&clocks)?.forked(&forks)?,
            Times::from_maps([&Relation::union_all(&clocks)])?.forked(&forks)?,
        )
    };
    for (pair, reason) in [
        ("A[0] -> B[0]", Some(Unordered)),
        ("A[2] -> B[2]", Some(Unordered)),
        ("A[3] -> B[4]", Some(MissingClock)),
        ("A[2] -> B[3]", None),
    ] {
        let required = format!("[N,M]->{{ {pair} : N=1 and M=3 }}");
        let witness = expect(&borrowed, &required, reason)?;
        assert_eq!(witness, merged.counterexample(&required.parse()?)?);
        if let Some(w) = witness {
            assert!(w.parameters.contains_key(&nm("Unused")));
        }
    }
    Ok(())
}

#[test]
fn borrowed_maps_check_cross_map_conflicts_and_limits() -> Result<()> {
    let a = "{ A[i] -> [i] }".parse()?;
    let b = "{ B[i] -> [i] }".parse()?;
    let clash = "{ A[1] -> [2] }".parse()?;
    let named = "{ C[i] -> Time[i] }".parse()?;
    for other in [&clash, &named] {
        assert!(matches!(Times::from_maps([&a, other]), Err(Error::Invalid(_))));
    }
    let empty = Relation::default();
    let required = "{ A[1] -> B[2] }".parse()?;
    assert!(!Times::from_maps([])?.guarantees(&required)?);
    let (ordered, _) = controlled(|| {
        let maps = std::iter::repeat_n(&empty, 80).chain([&a, &b]);
        Times::from_maps(maps)?.guarantees(&required)
    })?;
    assert!(ordered);
    Ok(())
}

#[test]
fn shared_clock_outputs_preserve_the_union_of_guards() -> Result<()> {
    let maps = (0..12)
        .map(|k| {
            let lo = 4 * k;
            format!("{{ A[i] -> [i,0,i+1,2,i,3] : {lo}<=i<{} }}", lo + 3).parse()
        })
        .collect::<Result<Vec<Relation>>>()?;
    let order = Times::from_maps(&maps)?;
    let edges = "{ A[1] -> A[45]; A[42] -> A[44] }".parse()?;
    assert!(Request::new(Some(64), None).run(|| order.guarantees(&edges))?);
    expect(&order, "{ A[45] -> A[1] }", Some(Reversed))?;
    expect(&order, "{ A[1] -> A[3] }", Some(MissingClock))?;
    expect(&order, "{ A[43] -> A[44] }", Some(MissingClock))?;
    Ok(())
}

#[test]
fn wide_guarded_clocks_reuse_the_domain_of_each_branch() -> Result<()> {
    let clocks: [Relation; 2] = [
        "[N] -> { A[i] -> [u,0,1,2,3,4,5,6,7,8] : u=i and 0<=u<N }".parse()?,
        "[N] -> { A[i] -> [v,1,2,3,4,5,6,7,8,9] : v=i+1 and N+1<=v<=7 }".parse()?,
    ];
    let order = Request::new(Some(4), None).run(|| Times::from_maps(&clocks))?;
    expect(&order, "[N] -> { A[N-1] -> A[N] : 1<=N<=6 }", None)?;
    expect(&order, "[N] -> { A[N] -> A[N-1] : 1<=N<=6 }", Some(Reversed))?;
    expect(&order, "[N] -> { A[6] -> A[7] : N=3 }", Some(MissingClock))?;
    assert!(matches!(
        Request::new(Some(0), None).run(|| Times::from_maps(&clocks)),
        Err(Error::Limit(Limit::Work))
    ));
    Ok(())
}

#[test]
fn coincident_domains_must_agree_even_with_independent_locals() -> Result<()> {
    let a: Relation = "{ A[i] -> [i] : i >= 0 }".parse()?;
    let same = "{ A[i] -> [0] : i <= 0 }".parse()?;
    let order = Times::from_maps([&a, &same])?;
    expect(&order, "{ A[-1] -> A[0] }", Some(Unordered))?;
    expect(&order, "{ A[-1] -> A[1] }", None)?;
    for (one, two) in [
        ("{ A[i] -> [i] : i>=0 }", "{ A[i] -> [1] : i<=0 }"),
        (
            "{ A[i] -> [0] : exists t : 2t <= i < 2t+2 and t >= 2 }",
            "{ A[i] -> [1] : exists t : 3t <= i < 3t+3 and t <= 1 }",
        ),
        ("{ A[i] -> [i] }", "{ A[i] -> [j] : i <= j <= i+1 }"),
    ] {
        let maps: [Relation; 2] = [one.parse()?, two.parse()?];
        assert!(matches!(Times::from_maps(&maps), Err(Error::Invalid(_))));
    }
    Ok(())
}

#[test]
fn implicit_and_floor_clocks_keep_their_temporaries_apart() -> Result<()> {
    let plain = "{ A[i] -> [i%2, i]; B[j] -> [floor(j/3), j] }";
    let guarded = "{ A[i] -> [i%2, i] : exists e : i = 5e;
        B[j] -> [floor(j/3), j] : exists e : j = 2e }";
    for clock in [plain, guarded] {
        let order = times(clock)?;
        expect(&order, "{ A[5] -> B[6] }", None)?;
        expect(&order, "{ A[5] -> B[4] }", Some(Reversed))?;
        let even = |least| format!("{{ A[5] -> B[j] : exists e : j = 2e and e >= {least} }}");
        expect(&order, &even(3), None)?;
        expect(&order, &even(2), Some(Reversed))?;
    }
    expect(&times(guarded)?, "{ A[3] -> B[6] }", Some(MissingClock))?;
    Ok(())
}

#[test]
fn an_instance_has_one_list_of_levels() -> Result<()> {
    let entry = |instance: &str, value: i32| {
        let active: Set = instance.parse()?;
        let space = active.spaces().next().unwrap().clone();
        let level =
            Level { value: Affine::constant(value), divisor: Int::from(1), unordered: false };
        Entry::new(space, &active, vec![level], vec![], 1)
    };
    // A[0] would run both before and after B[0].
    let twice = [entry("{ A[0] }", 0)?, entry("{ A[0] }", 2)?, entry("{ B[0] }", 1)?];
    assert!(matches!(Times::new(twice), Err(Error::Invalid(_))));
    let agreeing = [entry("{ A[0] }", 0)?, entry("{ A[0] }", 0)?];
    assert!(matches!(Times::new(agreeing), Err(Error::Invalid(_))));
    let order = Times::new([entry("{ A[0] }", 0)?, entry("{ A[1] }", 2)?, entry("{ B[0] }", 1)?])?;
    expect(&order, "{ A[0] -> B[0]; B[0] -> A[1]; A[0] -> A[1] }", None)?;
    Ok(())
}

#[test]
fn a_level_reads_only_coordinates_and_parameters() -> Result<()> {
    let active: Set = "[N] -> { A[i] : 0 <= i < N }".parse()?;
    let space = active.spaces().next().unwrap().clone();
    for (index, valid) in [
        (Index::Coordinate(0), true),
        (Index::Parameter(nm("N")), true),
        (Index::Coordinate(1), false),
        (Index::Floor(0), false),
        (Index::Outer(0), false),
    ] {
        let level = Level { value: index.affine(), divisor: Int::from(1), unordered: false };
        let entry = Entry::new(space.clone(), &active, vec![level], vec![], 1);
        if valid {
            entry?;
        } else {
            assert!(matches!(entry, Err(Error::Invalid(_))), "{index:?}");
        }
    }
    Ok(())
}

/// With 1 = A[0], 2 = B[0], 3 = A[1] and 4 = B[1], two crossing prefixes leave only
/// 1<3, 1<4 and 2<4. Every choice of forks differs from this order in a known pair.
#[test]
fn crossing_prefixes_are_an_explicit_order_but_no_fork() -> Result<()> {
    let clock = "{ A[i] -> [i,0] : 0<=i<=1; B[i] -> [i,1] : 0<=i<=1 }";
    let problem: Problem = "domain={ A[i] : 0<=i<=1; B[i] : 0<=i<=1 }".parse()?;
    let crossing: Relation = "{ A[0]->A[1]; A[0]->B[1]; B[0]->B[1] }".parse()?;
    problem.check_order(&crossing)?;
    let all = problem.domain().product(problem.domain())?;
    for (depths, pair, ordered) in [
        (vec![], "{ A[0] -> B[0] }", true),
        (vec![1], "{ B[0] -> A[1] }", true),
        (vec![0], "{ A[0] -> B[1] }", false),
        (vec![0, 1], "{ A[0] -> B[1] }", false),
    ] {
        let forks: Vec<_> = depths.iter().map(|&depth| fork(depth, "A|B")).collect();
        let order = times(clock)?.forked(&forks)?.ordered(&all, None)?;
        let pair: Relation = pair.parse()?;
        assert_eq!(pair.is_subset(&order)?, ordered, "{depths:?}");
        assert_eq!(pair.is_subset(&crossing)?, !ordered, "{depths:?}");
    }
    Ok(())
}

#[test]
fn a_monotone_prefix_can_lead_its_clock() -> Result<()> {
    let clock = "{ A[i] -> [i,0]; B[i] -> [i,1] }";
    let led = "{ A[i] -> [floor(i/2),i,0]; B[i] -> [floor(i/2),i,1] }";
    let all = "{ A[i]->A[j]; A[i]->B[j]; B[i]->A[j]; B[i]->B[j] }".parse()?;
    let serial = times(clock)?.ordered(&all, None)?;
    assert!(times(led)?.ordered(&all, None)?.is_equal(&serial)?);
    // Statements are unordered exactly where the prefix ties.
    let expected = "{ A[i]->A[j] : i<j; B[i]->B[j] : i<j;
        A[i]->B[j] : floor(i/2)<floor(j/2); B[i]->A[j] : floor(i/2)<floor(j/2) }";
    let order = forked(led, 1, "A|B")?.ordered(&all, None)?;
    assert!(order.is_equal(&expected.parse()?)?);
    Ok(())
}
