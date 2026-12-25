//! Keep exact comparisons and scales even when the integers have a large offset.
use crate::draw::{BLUE, Panel, SLATE, short};
use crate::{Error, Figure, Result, check_limit};
use icosa::Int;
use std::fmt::Write;

type Sample = (Int, Int);

/// Connect samples in increasing parameter order. Each parameter must be unique.
pub fn curve(label: &str, parameter: &str, values: &[Sample]) -> Result<Figure> {
    let points = sorted(values)?;
    if points.windows(2).any(|p| p[0].0 == p[1].0) {
        return Err(Error::Invalid("duplicate curve parameter".into()));
    }
    chart(parameter, label, &points, &points, "Sampled values")
}

/// Show the lower Pareto frontier, minimizing both coordinates.
pub fn tradeoffs(x_label: &str, y_label: &str, values: &[Sample]) -> Result<Figure> {
    let mut points = sorted(values)?;
    points.dedup();
    let mut frontier: Vec<Sample> = Vec::new();
    for point in &points {
        if frontier.last().is_none_or(|last| point.1 < last.1) {
            frontier.push(point.clone());
        }
    }
    let caption = format!(
        "{} nondominated of {} distinct costs   ·   minimize both",
        frontier.len(),
        points.len()
    );
    chart(x_label, y_label, &points, &frontier, &caption)
}

fn sorted(values: &[Sample]) -> Result<Vec<Sample>> {
    if values.is_empty() {
        return Err(Error::Invalid("a chart needs at least one sample".into()));
    }
    check_limit(values.len())?;
    let mut points = values.to_vec();
    points.sort_unstable();
    Ok(points)
}

struct Axis<'a> {
    low: &'a Int,
    high: &'a Int,
    start: i32,
    end: i32,
}

impl Axis<'_> {
    fn at(&self, n: &Int) -> i32 {
        if self.low == self.high {
            return self.start.midpoint(self.end);
        }
        let offset = (n - self.low) * (self.end - self.start) / (self.high - self.low);
        self.start + i32::try_from(offset).expect("within pixel range")
    }

    fn offset(&self) -> Result<Int> {
        if self.low.to_string().len().max(self.high.to_string().len()) <= 14 {
            return Ok(0.into());
        }
        if (self.high - self.low).to_string().len() > 14 || self.low.to_string().len() > 64 {
            return Err(Error::Invalid(
                "chart range too wide for precise labels, rescale the samples".into(),
            ));
        }
        Ok(self.low.clone())
    }

    /// Up to five integers from the low end, at equal distances.
    fn ticks(&self) -> Vec<Int> {
        let step = ((self.high - self.low + 3) / 4).max(Int::from(1));
        (0..=4).map(|i| self.low + &step * i).take_while(|tick| tick <= self.high).collect()
    }
}

fn chart(
    x_label: &str,
    y_label: &str,
    points: &[Sample],
    line: &[Sample],
    caption: &str,
) -> Result<Figure> {
    let x = Axis { low: &points[0].0, high: &points.last().unwrap().0, start: 150, end: 810 };
    let ys = points.iter().map(|p| &p.1);
    let y = Axis { low: ys.clone().min().unwrap(), high: ys.max().unwrap(), start: 338, end: 91 };
    let dx = x.offset()?;
    let dy = y.offset()?;
    let mut panel = Panel::new(&short(format!("{y_label} by {x_label}"), 54), 460);
    for (axis, offset, baseline) in [("x", &dx, 417.0), ("y", &dy, 440.0)] {
        if *offset != Int::from(0) {
            let label = format!("{axis} origin = {offset}   (ticks are offsets)");
            panel.text(30.0, baseline, label, 13.0, "start");
        }
    }
    panel.text(30.0, 63.0, caption, 14.0, "start");
    for tick in y.ticks() {
        let row = f64::from(y.at(&tick));
        panel.line(150.0, row, 810.0, row, "#ccc");
        panel.text(136.0, row + 4.0, tick - &dy, 13.0, "end");
    }
    for tick in x.ticks() {
        let col = f64::from(x.at(&tick));
        panel.line(col, 338.0, col, 344.0, "#333");
        panel.text(col, 362.0, tick - &dx, 13.0, "middle");
    }
    panel.text(480.0, 392.0, short(x_label, 68), 14.0, "middle");
    let position = |(a, b): &Sample| (x.at(a), y.at(b));
    if line.len() > 1 {
        write!(panel, r#"<polyline fill="none" stroke="{BLUE}" stroke-width="2" points=""#)
            .unwrap();
        for (col, row) in line.iter().map(position) {
            write!(panel, "{col},{row} ").unwrap();
        }
        panel.write_str(r#""/>"#).unwrap();
    }
    for point in points {
        let (col, row) = position(point);
        let (fill, stroke) =
            if line.binary_search(point).is_ok() { (BLUE, "none") } else { ("none", SLATE) };
        panel.circle(f64::from(col), f64::from(row), 5.0, fill, stroke);
    }
    panel.finish()
}
