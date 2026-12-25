//! Ordered lookup on shifted accesses. Run with
//! `cargo run --release --locked --example compare_queries -- 256`.
//! The budget applies once per operand. The median run includes preparation
//! and the ordered scan. Parsing, composition and input copies precede timing.
use icosa::{
    Relation, Request, Result, Set,
    algebra::{Key, PreparedComparison, Union},
};
use std::time::{Duration, Instant};

#[derive(Clone)]
struct Trace<T> {
    known: Vec<T>,
    queries: Vec<(T, Option<usize>)>,
}

fn traces(n: usize) -> Result<(Trace<Relation>, Trace<Set>)> {
    let read: Relation =
        format!("[N] -> {{ Loop[t] -> Slot[t] : 0<=t<N and 2<=N<={n} }}").parse()?;
    // Both decoys have the same endpoints as the unshifted range.
    let reversed = format!("[N] -> {{ Loop[t] -> State[N-1-t] : 0<=t<N and 2<=N<={n} }}");
    let endpoints = format!("[N] -> {{ State[t] : (t=0 or t=N-1) and 2<=N<={n} }}");
    let mut maps = Trace {
        known: vec!["{ A[i] -> B[j] : false }".parse()?, reversed.parse()?],
        queries: vec![("{ C[i] -> D[j] : false }".parse()?, Some(0))],
    };
    let mut sets = Trace {
        known: vec!["{ A[i] : false }".parse()?, endpoints.parse()?],
        queries: vec![("{ B[i] : false }".parse()?, Some(0))],
    };
    for k in 0..=n {
        let shift = format!("[unused] -> {{ Slot[t] -> State[t+{k}] }}").parse()?;
        let composed = read.then(&shift)?;
        // The last shift misses. Earlier ranges end too soon to cover this suffix.
        let expected = (k < n).then_some(maps.known.len());
        maps.queries.push((composed, expected));
        let suffix = format!("[N] -> {{ State[t] : {k}<t<N+{k} and 2<=N<={n} }}").parse()?;
        sets.queries.push((suffix, expected));
        if k < n {
            let direct: Relation =
                format!("[N] -> {{ Loop[t] -> State[t+{k}] : 0<=t<N and 2<=N<={n} }}").parse()?;
            sets.known.push(direct.range()?);
            maps.known.push(direct);
        }
    }
    // A structural match registered later must not displace the first semantic hit.
    maps.known.push(maps.queries[1].0.clone());
    sets.known.push(sets.known[2].clone());
    Ok((maps, sets))
}

impl<T> Trace<T> {
    fn check(&self, matches: fn(&T, &T) -> Result<bool>) -> Result<usize> {
        let mut comparisons = 0;
        for (query, expected) in &self.queries {
            let mut found = None;
            for (i, candidate) in self.known.iter().enumerate() {
                comparisons += 1;
                if matches(query, candidate)? {
                    found = Some(i);
                    break;
                }
            }
            assert_eq!(found, *expected);
        }
        Ok(comparisons)
    }

    fn prepare<U>(self, prepare: impl Fn(T) -> Result<U>) -> Result<Trace<U>> {
        let known = self.known.into_iter().map(&prepare).collect::<Result<_>>()?;
        let queries =
            self.queries.into_iter().map(|(x, id)| Ok((prepare(x)?, id))).collect::<Result<_>>()?;
        Ok(Trace { known, queries })
    }
}

#[derive(Default)]
struct Cost {
    elapsed: Duration,
    work: usize,
}

fn measure<T>(operation: impl FnOnce() -> Result<T>) -> Result<(T, Cost)> {
    let request = Request::default();
    let start = Instant::now();
    let result = request.run(operation)?;
    Ok((result, Cost { elapsed: start.elapsed(), work: request.total() }))
}

type Prepared<K> = PreparedComparison<Union<K>>;

fn compare<K: Key>(
    label: &str,
    trace: &Trace<Union<K>>,
    plain: fn(&Union<K>, &Union<K>) -> Result<bool>,
    prepared: fn(&Prepared<K>, &Prepared<K>) -> Result<bool>,
    budget: usize,
) -> Result<()> {
    let mut samples = [Vec::new(), Vec::new()];
    for round in 0..=5 {
        for i in [round % 2, 1 - round % 2] {
            let owned = trace.clone();
            let (setup, (count, scan)) = if i == 0 {
                (Cost::default(), measure(|| owned.check(plain))?)
            } else {
                let (ready, setup) = measure(|| owned.prepare(|x| x.prepare_comparison(budget)))?;
                (setup, measure(|| ready.check(prepared))?)
            };
            if round > 0 {
                samples[i].push((setup.elapsed + scan.elapsed, count, setup, scan));
            }
        }
    }
    for (mode, mut rows) in ["plain", "prepared"].into_iter().zip(samples) {
        rows.sort_by_key(|row| row.0);
        let (total, count, setup, scan) = &rows[rows.len() / 2];
        println!(
            "{label} {mode} comparisons={count} total_us={} prepare_us={} scan_us={} prepare_work={} scan_work={}",
            total.as_micros(),
            setup.elapsed.as_micros(),
            scan.elapsed.as_micros(),
            setup.work,
            scan.work
        );
    }
    Ok(())
}

fn main() -> std::result::Result<(), Box<dyn std::error::Error>> {
    let budget = std::env::args().nth(1).map(|s| s.parse()).transpose()?.unwrap_or(256);
    for horizon in [32, 128] {
        let (maps, sets) = traces(horizon)?;
        println!("horizon={horizon} budget={budget} median_of=5");
        compare("relation_equal", &maps, Relation::is_equal, PreparedComparison::is_equal, budget)?;
        compare("set_subset", &sets, Set::is_subset, PreparedComparison::is_subset, budget)?;
    }
    Ok(())
}
