//! One isolated warmed sample for `tools/bench/schedule_scale.py`.
use icosa::schedule::Entry;
use icosa::{
    Accesses, Affine, Edit, Problem, Relation, Request, Result, Schedule, Space,
    schedule::{Level, LoopIndex, Notes, Times},
};
use serde_json::json;
use std::time::Instant;

fn sample<T>(
    run: impl Fn() -> Result<T>,
    check: impl Fn(&T) -> Result<Option<usize>>,
) -> Result<()> {
    check(&run()?)?;
    let request = Request::new(None, None);
    let start = Instant::now();
    let result = request.run(run)?;
    let elapsed = start.elapsed().as_nanos();
    let visited = check(&result)?;
    let peak = std::fs::read_to_string("/proc/self/status").ok().and_then(|status| {
        let line = status.lines().find(|line| line.starts_with("VmHWM:"))?;
        line.split_whitespace().nth(1)?.parse::<usize>().ok()
    });
    println!(
        "{}",
        json!({
            "ns": elapsed,
            "work": request.total(),
            "workspace_bytes": request.peak_workspace_bytes(),
            "peak_rss_kib": peak,
            "visited_pairs": visited,
        })
    );
    Ok(())
}

fn pieces(range: std::ops::Range<usize>, element: impl Fn(usize) -> String) -> Result<Relation> {
    let parts = range.map(element).collect::<Vec<_>>();
    format!("{{ {} }}", parts.join("; ")).parse()
}

fn flow(n: usize, dense: bool) -> Result<()> {
    let split = n / 2;
    let writes = pieces(0..split, |i| {
        if dense { format!("S{i}[] -> M[{i}]") } else { format!("S{i}[] -> M{i}[0]") }
    })?;
    let reads = pieces(split..n, |i| {
        if dense { format!("S{i}[] -> M[j] : 0<=j<{split}") } else { format!("S{i}[] -> M{i}[0]") }
    })?;
    let accesses = Accesses {
        entry: reads.range()?,
        exit: writes.range()?,
        reads,
        must_writes: writes,
        ..Accesses::default()
    };
    let clock = pieces(0..n, |i| format!("S{i}[] -> [{i}]"))?;
    let (domain, times) = (clock.domain()?, Times::from_maps([&clock])?);
    let pairs = if dense { 2 * split * (n - split) } else { 0 };
    sample(
        || accesses.analyze(&domain, &times),
        |deps| {
            assert_eq!(deps.visited_pairs(), pairs);
            assert_eq!(deps.live_in().is_empty()?, dense);
            assert_eq!(deps.raw().is_empty()?, !dense);
            Ok(Some(pairs))
        },
    )
}

fn level(value: Affine, unordered: bool) -> Level {
    Level { value, divisor: 1.into(), unordered }
}

/// `depth - 1` common levels, an unordered branch for each value of `k`, then `i` and `j`.
fn edits(filters: usize, depth: usize, batch: bool) -> Result<()> {
    let problem = Problem::new(
        format!("{{ A[k,i,j] : 0<=k<{filters} and 0<=i<8 and 0<=j<8 }}").parse()?,
        [],
    )?;
    let axis = |k| level(LoopIndex::Coordinate(k).affine(), false);
    let mut entries = Vec::new();
    let mut changes = Vec::new();
    for k in 0..filters {
        let active = format!("{{ A[{k},i,j] : 0<=i<8 and 0<=j<8 }}").parse()?;
        let mut levels = vec![axis(0); depth - 1];
        levels.push(level(Affine::constant(k), true));
        levels.extend([axis(1), axis(2)]);
        let tail = levels.len();
        entries.push(Entry::new(Space::tuple("A", 3)?, &active, levels, vec![depth - 1], tail)?);
        changes.push(Edit::Interchange { path: vec![k], a: 0, b: 1 });
    }
    let schedule = Schedule::new(problem, Times::new(entries)?, Notes::default())?;
    let reversed = format!("{{ A[k,1,0] -> A[k,0,1] : 0<=k<{filters} }}").parse()?;
    assert!(!schedule.guarantees(&reversed)?);
    sample(
        || {
            if batch {
                return schedule.edit(&changes);
            }
            let mut current = schedule.clone();
            for edit in &changes {
                current = current.edit(std::slice::from_ref(edit))?;
            }
            Ok(current)
        },
        |changed| {
            assert!(changed.guarantees(&reversed)?);
            Ok(None)
        },
    )
}

fn main() -> std::result::Result<(), Box<dyn std::error::Error>> {
    let mut args = std::env::args().skip(1);
    let mode = args.next().ok_or("expected sparse, dense, batch or individual")?;
    let size = args.next().ok_or("expected statement or filter count")?.parse()?;
    match mode.as_str() {
        "sparse" | "dense" => flow(size, mode == "dense")?,
        "batch" | "individual" => {
            edits(size, args.next().ok_or("expected depth")?.parse()?, mode == "batch")?;
        }
        _ => return Err("unknown mode".into()),
    }
    Ok(())
}
