//! Run with cargo run --locked --release --example batches
use icosa::{Relation, Result, runtime::Context};
use std::time::Instant;

const MAX_WORKERS: usize = if cfg!(feature = "parallel") { 2 } else { 1 };

fn input(n: usize, uneven: bool) -> Result<Relation> {
    // Every map gets one piece. Concentrate the second pass on the first eighth
    // of the keys for uneven work, keeping the same total number of pieces.
    let width = if uneven { n.div_ceil(8) } else { n };
    let mut pieces = Vec::with_capacity(2 * n);
    for i in 0..n {
        pieces.push(format!("A{i:03}[x] -> B[x] : 0 <= x < 8"));
        let key = i % width;
        let shift = 2 * (1 + i / width);
        pieces.push(format!("A{key:03}[x] -> B[x+{shift}] : 0 <= x < 8"));
    }
    let maps: Relation = format!("{{ {} }}", pieces.join(";")).parse()?;
    assert_eq!(maps.piece_count(), 2 * n);
    Ok(maps)
}

fn guard(n: usize, early: bool) -> Result<Relation> {
    let pieces = (0..n)
        .map(|i| {
            let lower = usize::from(early && i == 0);
            format!("A{i:03}[x] -> B[y] : x >= {lower}")
        })
        .collect::<Vec<_>>();
    format!("{{ {} }}", pieces.join(";")).parse()
}

fn measure(pool: &Context, n: usize) -> Result<()> {
    let workers = pool.workers();
    let uniform = input(n, false)?;
    let uneven = input(n, true)?;
    let all = guard(n, false)?;
    let early = guard(n, true)?;
    for batch in 1..=3 {
        for (case, maps, bounds, expected) in [
            ("early", &uniform, &early, false),
            ("uniform", &uniform, &all, true),
            ("uneven", &uneven, &all, true),
        ] {
            let start = Instant::now();
            let subset = pool.run(|| maps.is_subset(bounds))?;
            let ns = start.elapsed().as_nanos();
            assert_eq!(subset, expected);
            println!("{workers}\t{n}\t{case}\tsubset\t{batch}\t{ns}");

            if expected {
                let start = Instant::now();
                let intersection = pool.run(|| maps.intersection(bounds))?;
                let ns = start.elapsed().as_nanos();
                assert!(pool.run(|| intersection.is_equal(maps))?);
                println!("{workers}\t{n}\t{case}\tintersection\t{batch}\t{ns}");
            }
        }
    }
    Ok(())
}

fn main() -> Result<()> {
    println!("workers\tmaps\tcase\toperation\tbatch\tns");
    for workers in 1..=MAX_WORKERS {
        let start = Instant::now();
        let pool = Context::new(workers)?;
        let ns = start.elapsed().as_nanos();
        assert_eq!(pool.workers(), workers);
        println!("{workers}\t0\tsetup\tpool\t0\t{ns}");
        for n in [127, 128, 129, 512] {
            measure(&pool, n)?;
        }
    }
    Ok(())
}

#[test]
fn subset_finds_a_violation_in_the_last_map() -> Result<()> {
    let maps = input(129, true)?;
    let bounds = guard(129, false)?;
    let extra = "{ A128[-1] -> B[0] }".parse()?;
    let outside = maps.union(&extra);
    for workers in 1..=MAX_WORKERS {
        let pool = Context::new(workers)?;
        assert!(pool.run(|| maps.is_subset(&bounds))?);
        assert!(!pool.run(|| outside.is_subset(&bounds))?);
    }
    Ok(())
}
