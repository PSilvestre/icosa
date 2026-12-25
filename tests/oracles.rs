//! Compare symbolic results with executions on a single cell.
use icosa::{Accesses, Error, Problem, Relation, Result, Solver, algebra::Flow};
use std::collections::BTreeSet;

const ORDERS: [[usize; 3]; 6] = [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]];

fn union(pieces: impl IntoIterator<Item = String>) -> Result<Relation> {
    let pieces = pieces.into_iter().collect::<Vec<_>>();
    format!("{{ {} }}", pieces.join("; ")).parse()
}

fn pairs([a, b, c]: [usize; 3]) -> BTreeSet<(usize, usize)> {
    BTreeSet::from([(a, b), (a, c), (b, c)])
}

// Every finite order is the intersection of its linear extensions.
fn partial_orders() -> BTreeSet<BTreeSet<(usize, usize)>> {
    let mut orders = BTreeSet::new();
    for perm in ORDERS {
        let edges = pairs(perm);
        let intersections = orders
            .iter()
            .map(|other| edges.intersection(other).copied().collect::<BTreeSet<_>>())
            .collect::<Vec<_>>();
        orders.extend(intersections);
        orders.insert(edges);
    }
    orders
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Effect {
    Write,
    Optional,
    Kill,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Value {
    Entry,
    Erased,
    Written(usize),
}

fn observe(effects: [Effect; 3], perm: [usize; 3], enabled: usize) -> [Value; 4] {
    let mut seen = [Value::Entry; 4];
    let mut cell = Value::Entry;
    for event in perm {
        seen[event] = cell;
        cell = match effects[event] {
            Effect::Optional if enabled & (1 << event) == 0 => cell,
            Effect::Write | Effect::Optional => Value::Written(event),
            Effect::Kill => Value::Erased,
        };
    }
    seen[3] = cell;
    seen
}

fn executions(edges: &BTreeSet<(usize, usize)>, effects: [Effect; 3]) -> [BTreeSet<Value>; 4] {
    let mut outcomes: [BTreeSet<Value>; 4] = std::array::from_fn(|_| BTreeSet::new());
    for perm in ORDERS.into_iter().filter(|&p| edges.is_subset(&pairs(p))) {
        for mask in 0..8 {
            for (bucket, value) in outcomes.iter_mut().zip(observe(effects, perm, mask)) {
                bucket.insert(value);
            }
        }
    }

    outcomes
}

fn verify(edges: &BTreeSet<(usize, usize)>, effects: [Effect; 3]) -> Result<()> {
    let before = union(
        edges
            .iter()
            .map(|&(i, j)| format!("E{i}[] -> E{j}[]"))
            .chain((0..3).map(|i| format!("E{i}[] -> E3[]"))),
    )?;
    let accesses =
        |wanted| union((0..3).filter(|&i| effects[i] == wanted).map(|i| format!("E{i}[] -> M[]")));
    let flow = Flow::partial(
        &union((0..4).map(|i| format!("E{i}[] -> M[]")))?,
        &accesses(Effect::Write)?,
        &accesses(Effect::Optional)?,
        &accesses(Effect::Kill)?,
        &before,
    )?;

    let mut may = Vec::new();
    let mut must = Vec::new();
    let mut incoming = Vec::new();
    let mut killed = Vec::new();
    let mut no_source = Vec::new();
    let mut may_no_source = Vec::new();
    for (reader, values) in executions(edges, effects).iter().enumerate() {
        let read = format!("E{reader}[] -> M[]");
        let mut writers = 0;
        for value in values {
            match value {
                Value::Entry => incoming.push(read.clone()),
                Value::Erased => killed.push(read.clone()),
                Value::Written(writer) => {
                    let source = format!("E{writer}[] -> [{read}]");
                    if values.len() == 1 {
                        must.push(source.clone());
                    }
                    may.push(source);
                    writers += 1;
                }
            }
        }
        if writers == 0 {
            no_source.push(read.clone());
        }
        if writers < values.len() {
            may_no_source.push(read);
        }
    }
    for (kind, actual, expected) in [
        ("must", flow.must, must),
        ("may", flow.may, may),
        ("incoming", flow.incoming, incoming),
        ("killed", flow.killed, killed),
        ("no source", flow.no_source, no_source),
        ("may have no source", flow.may_no_source, may_no_source),
    ] {
        let expected = union(expected)?;
        assert!(
            actual.is_equal(&expected)?,
            "{edges:?} {effects:?} {kind}: expected {expected}, got {actual}"
        );
    }
    Ok(())
}

#[test]
fn all_three_event_histories_and_exit_reads() -> Result<()> {
    let orders = partial_orders();
    assert_eq!(orders.len(), 19);
    let effects = [Effect::Write, Effect::Optional, Effect::Kill];
    for edges in &orders {
        for a in effects {
            for b in effects {
                for c in effects {
                    verify(edges, [a, b, c])?;
                }
            }
        }
    }
    Ok(())
}

// Event 0 writes, event 1 reads, event 2 may write.
fn values(perm: [usize; 3], enabled: bool) -> (Option<usize>, usize) {
    let mut cell = None;
    let mut read = None;
    for i in perm {
        if i == 1 {
            read = cell;
        } else if i == 0 || enabled {
            cell = Some(i);
        }
    }
    (read, cell.unwrap())
}

fn order(perm: [usize; 3]) -> Result<Relation> {
    union(pairs(perm).iter().map(|(i, j)| format!("E[{i}] -> E[{j}]")))
}

#[test]
fn frozen_rules_preserve_values_and_exits_across_serializations() -> Result<()> {
    let domain = "{ E[i] : 0 <= i < 3 }".parse()?;
    let accesses = Accesses {
        reads: "{ E[1] -> M[] }".parse()?,
        must_writes: "{ E[0] -> M[] }".parse()?,
        may_writes: "{ E[2] -> M[] }".parse()?,
        entry: "{ M[] }".parse()?,
        exit: "{ M[] }".parse()?,
        ..Accesses::default()
    };
    for original in ORDERS {
        let deps = accesses.analyze_order(&domain, &order(original)?)?;
        let problem = deps.problem()?;
        let exits = union([false, true].map(|enabled| {
            let (_, exit) = values(original, enabled);
            format!("E[{exit}] -> M[]")
        }))?;
        assert!(deps.live_out().is_equal(&exits)?);
        problem.check_order(&order(original)?)?;
        for candidate in ORDERS {
            match problem.check_order(&order(candidate)?) {
                Ok(()) => {
                    for enabled in [false, true] {
                        assert_eq!(values(original, enabled), values(candidate, enabled));
                    }
                }
                Err(Error::Violation { .. }) => {}
                Err(error) => return Err(error),
            }
        }
    }
    Ok(())
}

#[test]
fn signed_rows_order_every_concrete_edge() -> Result<()> {
    let reverse = union((-2..=3).map(|i| format!("S[{i}] -> S[{}]", i - 1)))?;
    let mut skew = Vec::new();
    for t in 0..3 {
        for i in -3..=3 {
            for (u, j) in [(t, i - 1), (t + 1, i + 1), (t - 1, i - 2)] {
                if (0..3).contains(&u) && (-3..=3).contains(&j) {
                    skew.push(format!("S[{t},{i}] -> S[{u},{j}]"));
                }
            }
        }
    }
    for (source, edges) in [
        (include_str!("data/schedules/reverse.poly"), reverse),
        (include_str!("data/schedules/skew.poly"), union(skew)?),
    ] {
        let problem: Problem = source.parse()?;
        let map = problem.solve(&Solver::default())?.map()?;
        assert!(edges.is_subset(&map.lex_less_than(&map)?)?);
    }
    Ok(())
}
