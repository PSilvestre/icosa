//! Questions about dynamic execution, stated with set and relation operations.
//! `docs/dynamic-execution.md` explains the formulations.
use super::{same, stops};
use icosa::{
    Affine, Error, Name, Point, Relation, Result, Set,
    algebra::{Closure, Flow},
};

/// The first matching step of each required key, the keys without a match and
/// the last of the first steps where every key has one.
fn first_matches(required: &Set, matches: &Relation) -> Result<(Relation, Set, Relation)> {
    let first = matches.restrict_domain(required)?.lex_min()?.into_graph();
    let missing = required.difference(&first.domain()?)?;
    let all: Set = "{ [] }".parse()?;
    let complete = all.difference(&all.product(&missing)?.domain()?)?;
    let latest = complete.product(&first.range()?)?.last()?;
    Ok((first, missing, latest))
}

#[test]
fn a_common_stop_exists_only_where_every_key_matches() -> Result<()> {
    for (required, matches, missing, latest) in [
        // One-step pulses and matches of other keys do not extend the batch.
        (
            "[N] -> { Lane[b] : 0 <= b < N; Flush[] : N > 0 }",
            "{ Lane[b] -> Tick[2*b+1]; Lane[b] -> Tick[2*b+9]; Flush[] -> Tick[2];
               Outside[] -> Other[t] }",
            "{ Lane[b] : false }",
            "[N] -> { [] -> Tick[2] : N = 1; [] -> Tick[2*N-1] : N >= 2 }",
        ),
        // A missing key invalidates only its own parameter values.
        (
            "[N] -> { Row[i] : 0 <= i < N }",
            "[M] -> { Row[i] -> T[t] : i < M and t >= 2*i and t % 2 = 1 }",
            "[M,N] -> { Row[i] : 0 <= i < N and i >= M }",
            "[N,M] -> { [] -> T[2*N-1] : 0 < N <= M }",
        ),
        // Every key can stop without a common bound.
        (
            "[N] -> { K[i] : i >= 0 and (i <= N or N < 0) }",
            "{ K[i] -> T[i] }",
            "{ K[i] : false }",
            "[N] -> { [] -> T[N] : N >= 0 }",
        ),
    ] {
        let (_, lacking, last) = first_matches(&required.parse()?, &matches.parse()?)?;
        assert!(lacking.is_equal(&missing.parse()?)?, "{required}");
        assert!(last.is_equal(&latest.parse()?)?, "{required}");
    }
    let descending = "{ K[i] -> T[t] : t <= i }".parse()?;
    let required = "{ K[i] : 0 <= i <= 5 }".parse()?;
    assert!(matches!(first_matches(&required, &descending), Err(Error::Unbounded)));
    Ok(())
}

/// The members that a later bound `U >= T` loses and adds under `context`.
fn delayed(domain: &Set, context: &Set) -> Result<(Set, Set)> {
    let scope = "[T,U] -> { [] : U >= T }".parse::<Set>()?.assuming(context)?;
    let later = domain.substitute("T".into(), &Affine::parameter("U".into()))?;
    let lost = domain.assuming(&scope)?.difference(&later)?;
    Ok((lost, later.assuming(&scope)?.difference(domain)?))
}

#[test]
fn a_delayed_bound_can_lose_work_or_add_it_inside_the_prefix() -> Result<()> {
    for (domain, context, prefix, lost, early) in [
        (
            "[T,b] -> { A[t,b] : 0 <= t < T }",
            "[T] -> { [] : T >= 1 }",
            "[T] -> { A[t,i] : t < T }",
            "{ A[t,b] : false }",
            "{ A[t,b] : false }",
        ),
        (
            "[T] -> { Last[T-1] }",
            "[T] -> { [] : T >= 1 }",
            "[T] -> { Last[t] : t < T }",
            "[T,U] -> { Last[T-1] : 1 <= T < U }",
            "[T,U] -> { Last[T-1] : 1 <= T < U }",
        ),
        (
            "[T] -> { A[t] : 0 <= t < T and T >= 3 }",
            "[T,U] -> { [] : T = 1 and U <= 4 }",
            "[T] -> { A[t] : t < T }",
            "{ A[t] : false }",
            "[T,U] -> { A[0] : T = 1 and 3 <= U <= 4 }",
        ),
        // Only the stride relative to the end moves.
        (
            "[T] -> { Start[t] : 0 <= t < T and t % 4 = 0; End[t] : 0 <= t < T and (T-t) % 4 = 0 }",
            "[T,U] -> { [] : T = 4 and U = 5 }",
            "[T] -> { Start[t] : t < T; End[t] : t < T }",
            "[T,U] -> { End[0] : T = 4 and U = 5 }",
            "[T,U] -> { End[t] : T = 4 and U = 5 and 0 <= t <= 1 }",
        ),
    ] {
        let (gone, added) = delayed(&domain.parse()?, &context.parse()?)?;
        assert!(gone.is_equal(&lost.parse()?)?, "{domain}");
        let changed = gone.union(&added).intersection(&prefix.parse()?)?;
        assert!(changed.is_equal(&early.parse()?)?, "{domain}");
    }
    Ok(())
}

#[test]
fn a_stable_reader_can_move_to_a_different_address() -> Result<()> {
    let reads: Relation = "[T] -> { Last[] -> Cell[T-1]; Head[] -> Cell[0] }".parse()?;
    let context = "[T,U] -> { [] : 1 <= T < U }".parse()?;
    let (lost, added) = delayed(&reads.domain()?, &context)?;
    assert!(lost.is_empty()? && added.is_empty()?);
    let (lost, added) = delayed(&reads.wrap()?, &context)?;
    same(&lost, "[T,U] -> { [Last[] -> Cell[T-1]] : 1 <= T < U }")?;
    same(&added, "[T,U] -> { [Last[] -> Cell[U-1]] : 1 <= T < U }")
}

/// The observations that each speculative node can influence, itself included.
/// `None` if the closure budget ran out.
fn leaks(extra: &Set, flow: &Relation, seen: &Set, budget: usize) -> Result<Option<Relation>> {
    let Some(paths) = Closure::try_exact(flow, budget)? else { return Ok(None) };
    let reached = extra.identity()?.union(&paths.restrict_domain(extra)?);
    reached.restrict_range(seen).map(Some)
}

#[test]
fn cleanup_uses_the_first_stop_pulse_in_each_lane() -> Result<()> {
    let lanes = "{ Lane[0]; Lane[1] }".parse()?;
    let pulses = "{ Lane[0] -> Tick[1]; Lane[1] -> Tick[3] }".parse()?;
    let (last, _, _) = first_matches(&lanes, &pulses)?;
    let body = last.then(&"{ Tick[s] -> Tick[t] : 0 <= t <= s }".parse()?)?;
    let update: Relation = "{ [Lane[b] -> Tick[t]] -> State[b,t+1] }".parse()?;
    let live = update.image(&body.wrap()?)?;
    let final_states = update.image(&last.wrap()?)?;
    same(&final_states, "{ State[0,2]; State[1,4] }")?;

    // Both lanes run to the longer length. Only lane zero overshoots.
    let executed: Set = "{ State[b,t] : 0 <= b <= 1 and 1 <= t <= 4 }".parse()?;
    let extra = executed.difference(&live)?;
    same(&extra, "{ State[0,3]; State[0,4] }")?;
    let reads = "{ Cleanup[0]; Cleanup[1] }".parse()?;
    let cleanup: Relation = "{ State[b,t] -> Cleanup[b] }".parse()?;
    let exact = leaks(&extra, &cleanup.restrict_domain(&final_states)?, &reads, 64)?;
    assert!(exact.unwrap().is_empty()?);
    let late = leaks(&extra, &cleanup.restrict_domain(&executed.fix(1, 4)?)?, &reads, 64)?;
    same(&late.unwrap(), "{ State[0,4] -> Cleanup[0] }")
}

#[test]
fn speculative_values_reach_effects_directly_and_across_lanes() -> Result<()> {
    let extra = "{ Lane[0]; Write[0] }".parse()?;
    let flow = "[N] -> { Lane[0] -> Sum[] : N > 0; Sum[] -> Lane[1] : N <= 1;
                         Lane[1] -> Write[1] }"
        .parse()?;
    let read = leaks(&extra, &flow, &"{ Lane[1] }".parse()?, 64)?.unwrap();
    let (source, target, values) = read.sample()?.unwrap();
    assert_eq!((source, target), (Point::new("Lane", [0]), Point::new("Lane", [1])));
    assert_eq!(values[&Name::text("N")], 1.into());
    let effects = "{ Write[0]; Write[1] }".parse()?;
    let reached = leaks(&extra, &flow, &effects, 64)?.unwrap();
    same(&reached, "[N] -> { Write[0] -> Write[0]; Lane[0] -> Write[1] : N = 1 }")?;
    // An exhausted search is no proof of isolation, and a request limit is an error.
    assert!(leaks(&extra, &flow, &effects, 0)?.is_none());
    stops(0, || leaks(&extra, &flow, &effects, 64));
    Ok(())
}

/// Drop the pairs that need `required_true` and its negation at once.
fn compatible(
    edges: &Relation,
    required_true: &Relation,
    when_false: &Relation,
) -> Result<Relation> {
    let opposite = required_true.then(&when_false.reverse())?;
    edges.difference(&opposite.union(&opposite.reverse()))
}

#[test]
fn opposite_branches_exclude_only_matching_predicate_instances() -> Result<()> {
    let when_true = "[N] -> { A[i,j] -> P[i]; E[i] -> P[i] : i < N }".parse()?;
    let when_false =
        "{ B[k] -> P[k+1]; C[k] -> Q[k]; D[k] -> P[k,0]; F[i] -> P[i] : i % 2 = 0 }".parse()?;
    let edges = "{ A[i,j] -> B[k]; B[k] -> A[i,j]; A[i,j] -> C[i]; A[i,j] -> D[i];
                   A[i,j] -> A[i,j+1]; P[i] -> A[i,j]; B[k] -> Outside[k]; E[i] -> F[i] }"
        .parse()?;
    let expected = "[N] -> { A[i,j] -> B[k] : i != k+1; B[k] -> A[i,j] : i != k+1;
                      A[i,j] -> C[i]; A[i,j] -> D[i]; A[i,j] -> A[i,j+1];
                      P[i] -> A[i,j]; B[k] -> Outside[k]; E[i] -> F[i] : i >= N or i % 2 = 1 }";
    same(&compatible(&edges, &when_true, &when_false)?, expected)
}

#[test]
fn implications_exclude_both_directions_inside_their_scope() -> Result<()> {
    let when_true: Relation = "{ A[i] -> P[i] }".parse()?;
    let when_false = "{ B[i] -> R[i] }".parse()?;
    let implied = |facts: &Relation| Ok::<_, Error>(when_true.union(&when_true.then(facts)?));
    let edges = "{ A[i] -> B[j]; B[j] -> A[i]; Outside[i] -> B[i] }".parse()?;
    let direct = "[N] -> { P[i] -> R[i+1] : 0 <= i < N }".parse()?;
    let expected = "[N] -> { A[i] -> B[j] : i < 0 or i >= N or j != i+1;
                             B[j] -> A[i] : i < 0 or i >= N or j != i+1; Outside[i] -> B[i] }";
    same(&compatible(&edges, &implied(&direct)?, &when_false)?, expected)?;

    // Indirect facts count only once a closure proves them.
    let chain = "{ P[i] -> Q[i+1] : i >= 0; Q[j] -> R[j-1] : j <= 4 }".parse()?;
    assert!(compatible(&edges, &implied(&chain)?, &when_false)?.is_equal(&edges)?);
    let proved = Closure::try_exact(&chain, 64)?.unwrap();
    let expected = "{ A[i] -> B[j] : i < 0 or i >= 4 or j != i;
                      B[j] -> A[i] : i < 0 or i >= 4 or j != i; Outside[i] -> B[i] }";
    same(&compatible(&edges, &implied(&proved)?, &when_false)?, expected)
}

#[test]
fn predicate_publication_distinguishes_missing_unordered_and_optional_sources() -> Result<()> {
    let reads = "{ Yes[i] -> P[i] : 0 <= i < 4; No[i] -> P[i] : 0 <= i < 4 }".parse()?;
    let definite = "{ Publish[i] -> P[i] : 0 <= i < 3 }".parse()?;
    let optional = "{ Publish[3] -> P[3] }".parse()?;
    // 0 is ready, 1 is unordered, 2 arrives too late, 3 may never arrive.
    let order = "{ Publish[i] -> Yes[i] : i = 0 or i = 3;
                   Publish[i] -> No[i] : i = 0 or i = 3;
                   Yes[2] -> Publish[2]; No[2] -> Publish[2] }"
        .parse()?;
    let flow = Flow::partial(&reads, &definite, &optional, &Relation::default(), &order)?;
    let unsafe_reads = "{ Yes[i] -> P[i] : 1 <= i <= 3; No[i] -> P[i] : 1 <= i <= 3 }";
    same(&flow.may_no_source, unsafe_reads)?;
    same(&flow.no_source, "{ Yes[2] -> P[2]; No[2] -> P[2] }")?;
    same(&flow.projected()?.0, "{ Publish[0] -> Yes[0]; Publish[0] -> No[0] }")
}
