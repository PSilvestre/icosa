use std::collections::BTreeMap;

use icosa::Point;

use super::Mark;
use crate::draw::Panel;

/// One cell for each integer coordinate. Leave wider coordinates, wrapped
/// tuples and higher dimensions to the exact tuple listing.
pub(super) struct Lattice<'a> {
    cells: BTreeMap<(i32, i32), (&'a Point, Mark)>,
    left: i32,
    bottom: i32,
    cols: i32,
    rows: i32,
    plane: bool,
}

impl<'a> Lattice<'a> {
    pub(super) fn new(points: impl IntoIterator<Item = (&'a Point, Mark)>) -> Option<Self> {
        let mut points = points.into_iter().peekable();
        let &(first, _) = points.peek()?;
        let first = &first.space;
        let cells = points
            .map(|(point, mark)| {
                if point.space != *first || first.parts().is_some() {
                    return None;
                }
                let (x, y) = match point.coordinates.as_slice() {
                    [i] => (i32::try_from(i).ok()?, 0),
                    [i, j] => (i32::try_from(i).ok()?, i32::try_from(j).ok()?),
                    _ => return None,
                };
                (x.unsigned_abs() <= 999 && y.unsigned_abs() <= 999)
                    .then_some(((x, y), (point, mark)))
            })
            .collect::<Option<BTreeMap<_, _>>>()?;
        let left = cells.keys().map(|k| k.0).min()?;
        let bottom = cells.keys().map(|k| k.1).min()?;
        let cols = cells.keys().map(|k| k.0).max()? - left + 1;
        let rows = cells.keys().map(|k| k.1).max()? - bottom + 1;
        Some(Self { cells, left, bottom, cols, rows, plane: first.arity() == 2 })
    }

    pub(super) fn step(&self, width: i32) -> Option<i32> {
        let step = (width / self.cols).min(510 / self.rows).min(56);
        (step >= 16).then_some(step)
    }

    pub(super) fn height(&self, step: i32) -> i32 {
        self.rows * step
    }

    fn boundary(&self, p: &mut Panel, (i, j): (i32, i32), (cx, cy): (f64, f64), half: f64) {
        for d in [-1, 1] {
            let offset = f64::from(d) * half;
            if !self.cells.contains_key(&(i + d, j)) {
                p.line(cx + offset, cy - half, cx + offset, cy + half, "#666");
            }
            if !self.cells.contains_key(&(i, j + d)) {
                p.line(cx - half, cy - offset, cx + half, cy - offset, "#666");
            }
        }
    }

    /// The left and right edge of a grid drawn around `center`.
    pub(super) fn sides(&self, center: i32, step: i32) -> (i32, i32) {
        let left = center - self.cols * step / 2;
        (left, left + self.cols * step)
    }

    /// The place of each member in a grid drawn at `center` and `top`.
    pub(super) fn places(
        &self,
        center: i32,
        top: f64,
        step: i32,
    ) -> BTreeMap<&'a Point, (f64, f64)> {
        let (side, half) = (f64::from(step), f64::from(step) / 2.0);
        let x0 = f64::from(self.sides(center, step).0);
        let bottom = top + f64::from(self.height(step));
        let place = |(&(i, j), &(point, _)): (&(i32, i32), &(&'a Point, Mark))| {
            let x = x0 + half + f64::from(i - self.left) * side;
            (point, (x, bottom - half - f64::from(j - self.bottom) * side))
        };
        self.cells.iter().map(place).collect()
    }

    pub(super) fn draw(&self, p: &mut Panel, center: i32, top: f64, step: i32) {
        let side = f64::from(step);
        let half = side / 2.0;
        let (left, right) = self.sides(center, step);
        let (x0, x1) = (f64::from(left), f64::from(right));
        let bottom = top + f64::from(self.height(step));
        let x = |i| x0 + half + f64::from(i - self.left) * side;
        let y = |j| bottom - half - f64::from(j - self.bottom) * side;
        let stride = (37 + step) / step;
        for i in self.left..self.left + self.cols {
            if self.plane {
                p.line(x(i), top, x(i), bottom, "#ddd");
            }
            if (i - self.left) % stride == 0 {
                p.text(x(i), bottom + 19.0, i, 12.0, "middle");
            }
        }
        p.text(x1 + 18.0, bottom + 19.0, "i", 14.0, "middle");
        for j in self.bottom..self.bottom + self.rows {
            p.line(x0, y(j), x1, y(j), "#ddd");
            if self.plane {
                p.text(x0 - 10.0, y(j) + 4.0, j, 12.0, "end");
            }
            for i in self.left..self.left + self.cols {
                if !self.cells.contains_key(&(i, j)) {
                    p.circle(x(i), y(j), 1.6, "#aaa", "none");
                }
            }
        }
        if self.plane {
            p.text(x0 - 10.0, top - 8.0, "j", 14.0, "end");
        }
        let places = self.places(center, top, step);
        for (&cell, &(point, mark)) in &self.cells {
            let (cx, cy) = places[point];
            self.boundary(p, cell, (cx, cy), half);
            p.point(point);
            mark.draw(p, cx, cy);
            p.end();
        }
    }
}
