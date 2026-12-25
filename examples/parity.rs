//! Persistent worker for tools/bench/parity.py. Timings include parsing and printing.
use icosa::{Closure, Error, LimitReason, RationalSet, Relation, Result, Set};
use std::{io::BufRead, time::Instant};

fn evaluate(request: &str) -> Result<String> {
    let (op, text) = request.split_once(' ').unwrap_or_default();
    if matches!(op, "set" | "simplify")
        && let Ok(set) = text.parse::<RationalSet>()
    {
        return Ok(if op == "set" { set } else { set.simplify()? }.to_string());
    }
    let set = || text.parse::<Set>();
    match op {
        "set" => return Ok(set()?.to_string()),
        "simplify" => return Ok(set()?.simplify()?.to_string()),
        "project" => return Ok(set()?.project(0)?.to_string()),
        "then" => {
            let (a, b) =
                text.split_once('\t').ok_or_else(|| Error::Invalid("missing second map".into()))?;
            return Ok(a.parse::<Relation>()?.then(&b.parse()?)?.to_string());
        }
        _ => {}
    }
    let map: Relation = text.parse()?;
    Ok(match op {
        "map" => map.to_string(),
        "typed" => Relation::from_basic_spaces(map.parameters(), map.basic_spaces())?.to_string(),
        "closure" => Closure::try_exact(&map, 4096)?
            .ok_or(Error::Limit(LimitReason::ReachabilityFrontier))?
            .to_string(),
        "domain" => map.domain()?.to_string(),
        "range" => map.range()?.to_string(),
        "compose" => map.then(&map.reverse())?.to_string(),
        "lexmin" => map.lex_min()?.graph().to_string(),
        "lexmax" => map.lex_max()?.graph().to_string(),
        _ => return Err(Error::Invalid(format!("unknown request {op}"))),
    })
}

fn main() -> std::io::Result<()> {
    for line in std::io::stdin().lock().lines() {
        let line = line?;
        let start = Instant::now();
        let answer = evaluate(&line);
        let ns = start.elapsed().as_nanos();
        match answer {
            Ok(text) => println!("ok\t{ns}\t{text}"),
            Err(error) => {
                let kind = match error {
                    Error::Invalid(_) => "invalid",
                    Error::Unsupported(_) => "unsupported",
                    Error::Limit(_) => "limit",
                    Error::Unbounded => "unbounded",
                    _ => "error",
                };
                println!("{kind}\t{ns}\t{error}");
            }
        }
    }
    Ok(())
}
