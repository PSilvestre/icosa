//! Place terminal consumers in a loop already solved for their last inputs.
use super::{Hyperplane, Kind, Row, groups::Incidence, links::Link, route::Solver};
use crate::{Int, Result};

pub(super) struct Sink {
    statement: usize,
    source: usize,
    inputs: Vec<Link>,
}

// Earlier groups remain strictly earlier in the scalar row. Keep the links
// that would tie on moving the sink to the last group of predecessors.
pub(super) fn collect(dims: &[usize], links: &[Link], times: &[i64]) -> Vec<Sink> {
    if !links.iter().any(|e| e.kind == Kind::Near) {
        return Vec::new();
    }
    let graph = Incidence::new(dims.len(), links);
    let candidate = |s: usize| {
        let incident = || graph.incident(s);
        let blocks = |e: &Link| e.kind == Kind::Align || (e.kind == Kind::Before && e.a == s);
        if dims[s] == 0 || incident().any(blocks) {
            return None;
        }
        let incoming = || incident().filter(|e| e.kind == Kind::Before);
        let last = incoming().map(|e| times[e.a]).max()?;
        if last >= times[s] {
            return None;
        }
        let near = incident().filter(|e| e.kind == Kind::Near);
        let neighbors = near.map(|e| times[if e.a == s { e.b } else { e.a }]);
        if neighbors.max()? != last {
            return None;
        }
        let inputs: Vec<_> = incoming().filter(|e| times[e.a] == last).cloned().collect();
        let source = inputs.iter().map(|e| e.a).find(|&a| dims[a] == dims[s])?;
        Some(Sink { statement: s, source, inputs })
    };
    (0..dims.len()).filter_map(candidate).collect()
}

impl Sink {
    fn offset(&self, row: &Row) -> Result<Option<i64>> {
        let target = &row[self.source].coefficients;
        let mut offset = Int::ZERO;
        let mut varies = false;
        for e in &self.inputs {
            let h = &row[e.a];
            if !h.parameters.is_empty() {
                return Ok(None);
            }
            let Some(b) = e.pairs.range(&h.coefficients, target)? else { return Ok(None) };
            let Some(min) = b.min.filter(|v| Some(v) == b.max.as_ref()) else { return Ok(None) };
            offset = offset.max(Int::from(h.offset) - min);
            // A fixed coordinate can introduce a serial phase without fusing any iterations.
            if !varies && let Some(span) = e.pairs.range(&[], target)? {
                varies = span.min.is_none() || span.min != span.max;
            }
        }
        Ok(i64::try_from(offset).ok().filter(|_| varies))
    }

    // Match the common scalar prefix, then every consecutive loop. The
    // next scalar separates ties, or the statement ranks do so at the end.
    fn fit(
        &self,
        rows: &[Row],
        max_offset: u32,
        mut trial: impl FnMut() -> Result<()>,
    ) -> Result<Option<Vec<i64>>> {
        let mut offsets = Vec::new();
        let mut moving = false;
        for row in rows {
            let inputs = || self.inputs.iter().map(|e| &row[e.a]);
            let scalar_row = inputs().all(Hyperplane::is_constant);
            let offset = if !scalar_row {
                trial()?;
                let Some(offset) = self.offset(row)? else { return Ok(None) };
                moving = true;
                offset
            } else if moving {
                inputs().map(|h| h.offset).max().unwrap() + 1
            } else {
                let common = row[self.source].offset;
                if inputs().any(|h| h.offset != common) {
                    return Ok(None);
                }
                common
            };
            if offset > i64::from(max_offset) {
                return Ok(None);
            }
            offsets.push(offset);
            if moving && scalar_row {
                break;
            }
        }
        Ok(moving.then_some(offsets))
    }
}

impl Solver<'_> {
    pub(super) fn place_sinks(&mut self, rows: &mut [Row], sinks: &[Sink]) -> Result<()> {
        for sink in sinks {
            let limit = self.opts.max_offset;
            let Some(offsets) = sink.fit(rows, limit, || self.trial())? else { continue };
            for (row, offset) in rows.iter_mut().zip(offsets) {
                row[sink.statement] = Hyperplane { offset, ..row[sink.source].clone() };
            }
        }
        Ok(())
    }
}
