mod dependences;
mod diagnostics;

pub use dependences::dependences;

use crate::draw::{BLUE, Panel, RED, SLATE, TEAL, px, short_point};
use crate::{Error, Figure, Result, check_limit};
use icosa::schedule::{CheckedPlan, Step};
use icosa_planning::memory::{LiveRange, MemoryPlan};

pub use diagnostics::{conflict, diagnostic, problem};

fn panel(title: &str, rows: usize, limit: usize) -> Result<Panel> {
    if rows > limit {
        return Err(Error::Invalid(format!("{rows} rows exceed plot limit {limit}")));
    }
    let height = 100 + 44 * u32::try_from(rows.max(1)).expect("bounded rows");
    Ok(Panel::new(title, height))
}

fn groups(step: &Step) -> usize {
    match step {
        Step::Sequence(points) => points.len(),
        Step::Unordered(_) => 1,
    }
}

fn check_events(checked: &CheckedPlan, limit: usize) -> Result<&[Step]> {
    check_limit(limit)?;
    let steps = &checked.plan().0;
    let count: usize = steps.iter().map(|s| s.points().len()).sum();
    if count > limit {
        return Err(Error::Invalid(format!("{count} events exceed plot limit {limit}")));
    }
    Ok(steps)
}

/// Checked steps in execution order. Arrows order events within a step.
/// Parallel events share one execution group, including in the storage view.
pub fn plan(checked: &CheckedPlan, limit: usize) -> Result<Figure> {
    const COLUMNS: usize = 5;
    let steps = check_events(checked, limit)?;
    let rows = steps.iter().map(|s| s.points().len().div_ceil(COLUMNS)).sum();
    let mut p = panel("Checked execution", rows, limit)?;
    p.text(30.0, 68.0, "Step", 13.0, "start");
    p.text(90.0, 68.0, "Order", 13.0, "start");
    p.text(190.0, 68.0, "Execution group and instance", 13.0, "start");
    let mut y = 101.0;
    let mut group = 0;
    if steps.is_empty() {
        p.text(30.0, y, "No events", 14.0, "start");
    }
    for (i, step) in steps.iter().enumerate() {
        let parallel = matches!(step, Step::Unordered(_));
        let (order, fill, outline) =
            if parallel { ("Parallel", "#d9f3ed", TEAL) } else { ("Sequence", "#f2f5f8", SLATE) };
        p.line(30.0, y - 22.0, 870.0, y - 22.0, "#ccc");
        p.text(30.0, y + 5.0, i, 14.0, "start");
        p.text(90.0, y + 5.0, order, 14.0, "start");
        for (j, point) in step.points().iter().enumerate() {
            let column = j % COLUMNS;
            let x = 190.0 + px(column) * 140.0;
            if j > 0 && column == 0 {
                y += 44.0;
            }
            if column > 0 && !parallel {
                p.arrow((x - 21.0, y), (x - 5.0, y), SLATE, "none");
            }
            p.point(point);
            p.rect(x, y - 14.0, 114.0, 28.0, fill, outline);
            p.text(x + 16.0, y + 4.0, if parallel { group } else { group + j }, 11.0, "middle");
            p.line(x + 32.0, y - 14.0, x + 32.0, y + 14.0, "#aaa");
            p.text(x + 73.0, y + 4.0, short_point(point, 9), 12.0, "middle");
            p.end();
        }
        group += groups(step);
        y += 44.0;
    }
    p.finish()
}

fn size(bytes: u128) -> String {
    for (shift, unit) in [(30, "GiB"), (20, "MiB"), (10, "KiB")] {
        let scale = 1u128 << shift;
        if bytes >= scale && bytes.is_multiple_of(scale) {
            return format!("{} {unit}", bytes / scale);
        }
    }
    format!("{bytes} B")
}

/// Inclusive live intervals by physical pool slot. A dot marks the first
/// group at peak logical occupancy. Idle capacity remains reserved.
pub fn memory(plan: &MemoryPlan, limit: usize) -> Result<Figure> {
    let steps = check_events(plan.checked(), limit)?;
    let count: usize = steps.iter().map(groups).sum();
    let slots = plan.capacities();
    let mut p = panel("Buffer reuse", slots.len(), limit)?;
    let summary = format!(
        "Peak live {}    /    Reserved {}",
        size(plan.peak_bytes()),
        size(plan.reserved_bytes())
    );
    p.text(870.0, 35.0, summary, 14.0, "end");
    if slots.is_empty() {
        p.text(30.0, 79.0, "No buffers", 14.0, "start");
        return p.finish();
    }
    p.text(30.0, 68.0, "Slot", 13.0, "start");
    p.text(94.0, 68.0, "Capacity", 13.0, "start");
    let left = 255.0;
    let width = 615.0 / px(count);
    let mut live = vec![0_u128; count];
    for (_, range) in plan.live_ranges() {
        for bytes in &mut live[range.start..=range.end] {
            *bytes += u128::from(range.bytes);
        }
    }
    let peak = live
        .iter()
        .position(|&n| n == plan.peak_bytes())
        .ok_or_else(|| Error::Invalid("inconsistent live ranges".into()))?;
    let peak_x = left + (px(peak) + 0.5) * width;
    let bottom = 79.0 + px(slots.len()) * 44.0;
    p.line(peak_x, 74.0, peak_x, bottom, RED);
    p.circle(peak_x, 74.0, 4.0, RED, "none");
    for i in (0..count).step_by(count.div_ceil(16)) {
        let x = left + (px(i) + 0.5) * width;
        p.text(x, 65.0, i, 12.0, "middle");
    }
    for (i, capacity) in slots.iter().enumerate() {
        let y = 101.0 + px(i) * 44.0;
        p.text(30.0, y + 5.0, i, 14.0, "start");
        p.text(94.0, y + 5.0, size(u128::from(*capacity)), 12.0, "start");
        p.line(left, y, 870.0, y, "#bbb");
    }
    for (point, LiveRange { start, end, bytes }) in plan.live_ranges() {
        let y = 101.0 + px(plan.assignments()[point]) * 44.0;
        let x = left + px(start) * width;
        let span = px(end + 1 - start) * width;
        let inset = 2.0_f64.min(width * 0.15);
        p.point(point);
        p.titled(&format!("{point} · {bytes} B · groups {start}–{end}"));
        p.rect(x + inset, y - 13.0, span - inset * 2.0, 26.0, "#d9edfb", BLUE);
        if span >= 52.0 {
            let room = if span >= 100.0 { 11 } else { 6 };
            p.text(x + span / 2.0, y + 4.0, short_point(point, room), 12.0, "middle");
        }
        p.end();
        p.end();
    }
    p.text(30.0, bottom + 12.0, format!("First peak at execution group {peak}"), 12.0, "start");
    p.finish()
}
