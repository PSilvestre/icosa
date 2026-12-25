//! Measure each boundary operation on the same prepared maps.
use super::{Result, measure};
use icosa::{MatrixLimits, Relation};

fn batch<'a, T>(
    maps: &'a [Relation],
    timing: (usize, usize),
    name: &str,
    operation: impl Fn(&'a Relation) -> icosa::Result<T>,
) -> Result<Vec<T>> {
    eprintln!("{name}");
    measure(timing, || {
        let mut output = Vec::with_capacity(maps.len());
        for map in maps {
            output.push(operation(map)?);
        }
        Ok(output)
    })
}

pub(super) fn run(input: &str, timing: (usize, usize)) -> Result<()> {
    eprintln!("parse");
    let maps =
        measure(timing, || input.lines().map(str::parse).collect::<icosa::Result<Vec<_>>>())?;
    if maps.is_empty() || maps.iter().any(|m: &Relation| m.basic_views().len() != 1) {
        return Err("expected one map space per line".into());
    }
    let reversed = batch(&maps, timing, "reverse", |m| Ok(m.reverse()))?;
    let ranges = batch(&maps, timing, "range", Relation::range)?;
    let rebound = batch(&maps, timing, "rebind", |m| {
        let (key, _) = m.basic_views().next().unwrap();
        m.clone().rebind(key.clone(), m.parameters())
    })?;
    let limits = MatrixLimits { max_pieces: 4096, max_cells: 4_000_000 };
    batch(&maps, timing, "sparse", |m| m.sparse_constraint_matrices(limits))?;
    let text = batch(&maps, timing, "text", |m| Ok(m.to_string()))?;
    for (i, map) in maps.iter().enumerate() {
        assert!(reversed[i].reverse().is_equal(map)?);
        assert!(ranges[i].is_equal(&reversed[i].domain()?)?);
        assert!(rebound[i].is_equal(map)?);
        assert!(map.is_equal(&text[i].parse()?)?);
    }
    Ok(())
}
