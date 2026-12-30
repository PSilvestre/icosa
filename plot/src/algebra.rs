mod lattice;

use std::collections::{BTreeMap, BTreeSet};

use icosa::{
    Point, Relation, Set, Space, Values,
    algebra::{DemandResult, DemandStatus},
};

use self::lattice::Lattice;
use crate::draw::{BLUE, INK, Link, ORANGE, PURPLE, Panel, SLATE, TEAL, px, short, short_point};
use crate::{Error, Figure, Result, check_limit};

#[derive(Clone, Copy)]
enum Mark {
    Solid,
    Node,
    Image,
    Open,
    Uncertain,
}

impl Mark {
    fn draw(self, p: &mut Panel, x: f64, y: f64) {
        let (fill, stroke) = match self {
            Self::Solid => (BLUE, BLUE),
            Self::Node => (INK, INK),
            Self::Image => (TEAL, TEAL),
            Self::Open => ("white", SLATE),
            Self::Uncertain => ("#ffd492", ORANGE),
        };
        p.circle(x, y, 5.0, fill, stroke);
    }
}

/// Draw integer cells by space, listing whole tuples when the grid would
/// be illegible. Cell boundaries follow the enumerated points.
pub fn domain(set: &Set, params: &Values, limit: usize) -> Result<Figure> {
    check_limit(limit)?;
    let points = set.points(params, limit)?;
    spaces(&points, None)
}

/// Compare logical demand with an optional original domain. A conservative
/// answer distinguishes retained candidates from proved requirements.
pub fn demand(
    result: &DemandResult,
    domain: Option<&Set>,
    params: &Values,
    limit: usize,
) -> Result<Figure> {
    check_limit(limit)?;
    let retained = result.points().points(params, limit)?;
    let original = domain.map(|set| set.points(params, limit)).transpose()?;
    let points = original.as_deref().unwrap_or(&retained);
    let members = BTreeSet::from_iter(retained.iter());
    if !members.is_subset(&BTreeSet::from_iter(points.iter())) {
        return Err(Error::Invalid("comparison domain omits retained demand points".into()));
    }
    spaces(points, Some((result, &members)))
}

fn spaces(points: &[Point], demand: Option<(&DemandResult, &BTreeSet<&Point>)>) -> Result<Figure> {
    let title = if demand.is_some() { "Demand" } else { "Domain" };
    if points.is_empty() {
        let mut p = Panel::new(title, 100);
        p.text(30.0, 74.0, "Empty set", 14.0, "start");
        return p.finish();
    }
    let mut views = Vec::new();
    for group in points.chunk_by(|a, b| a.space == b.space) {
        let space = &group[0].space;
        let heading = heading(title, space);
        let (mark, label) = match demand {
            None => (Mark::Solid, if group.len() == 1 { "member" } else { "members" }),
            Some((result, _)) => match result.status(space)? {
                DemandStatus::Exact | DemandStatus::Empty => (Mark::Solid, "required"),
                DemandStatus::Cover => (Mark::Uncertain, "retained   ·   conservative cover"),
                DemandStatus::Unknown => {
                    (Mark::Uncertain, "retained   ·   unknown (budget exhausted)")
                }
            },
        };
        let marks: Vec<_> = group
            .iter()
            .map(|point| {
                let removed = demand.is_some_and(|(_, set)| !set.contains(point));
                (point, if removed { Mark::Open } else { mark })
            })
            .collect();
        let count = marks.iter().filter(|(_, m)| !matches!(m, Mark::Open)).count();
        let grid = Lattice::new(marks.iter().copied());
        let layout = grid.as_ref().and_then(|g| g.step(748).map(|step| (g, step)));
        let height = layout.map_or_else(
            || 106 + u32::try_from(group.len()).expect("bounded layout") * 24,
            |(g, step)| 146 + u32::try_from(g.height(step)).expect("bounded layout"),
        );
        let mut p = Panel::new(&heading, height);
        mark.draw(&mut p, 36.0, 68.0);
        p.text(51.0, 73.0, format!("{count} {label}"), 14.0, "start");
        if count < group.len() {
            Mark::Open.draw(&mut p, 525.0, 68.0);
            p.text(540.0, 73.0, format!("{} eliminated", group.len() - count), 14.0, "start");
        }
        if let Some((g, step)) = layout {
            g.draw(&mut p, 450, 104.0, step);
            if demand.is_none() {
                let (left, right) = g.sides(450, step);
                p.alone(left - 34, 78, right + 34, 134 + g.height(step));
            }
        } else {
            for (row, (point, style)) in marks.into_iter().enumerate() {
                let y = 100.0 + px(row) * 24.0;
                p.point(point);
                style.draw(&mut p, 36.0, y);
                p.text(51.0, y + 5.0, short_point(point, 76), 14.0, "start");
                p.end();
            }
        }
        views.push(p.finish()?);
    }
    Figure::stack(views)
}

fn heading(title: &str, space: &Space) -> String {
    let name = space.name().to_string();
    let name = if name.is_empty() { "anonymous" } else { &name };
    format!("{title}   /   {}", short(name, 36))
}

/// Draw relations as arrows between the points of one space with one or two coordinates.
/// The limit applies to the points and to the pairs of each relation. Long arrows are
/// bent, so that they do not cover shorter ones.
pub fn arrows(
    points: &Set,
    relations: &[(&str, &Relation)],
    params: &Values,
    limit: usize,
) -> Result<Figure> {
    const STYLES: [(&str, &str); 4] =
        [(BLUE, "none"), (ORANGE, "8 4"), (PURPLE, "2 4"), (TEAL, "12 3 2 3")];
    const CENTER: i32 = 450;
    let invalid = |message: &str| Err(Error::Invalid(message.into()));
    check_limit(limit)?;
    if relations.len() > STYLES.len() {
        return invalid("a plot shows arrows of at most four relations");
    }
    let members = points.points(params, limit)?;
    let Some(first) = members.first() else { return spaces(&[], None) };
    if members.iter().any(|point| point.space != first.space) {
        return invalid("arrows need the points of one space");
    }
    let grid = Lattice::new(members.iter().map(|point| (point, Mark::Node)));
    let Some((grid, step)) = grid.and_then(|g| g.step(748).map(|step| (g, step))) else {
        return invalid("arrows need a grid of one or two coordinates that fits the figure");
    };

    let mut outside = false;
    let mut groups = Vec::new();
    for (name, relation) in relations {
        let inside = relation.restrict(points, points)?;
        outside |= !relation.difference(&inside)?.bind(params)?.is_empty()?;
        let pairs = inside.pairs(params, limit)?;
        if let Some((point, _)) = pairs.iter().find(|(from, to)| from == to) {
            return invalid(&format!("{name} relates {point} to itself"));
        }
        groups.push(pairs);
    }

    let rows = relations.len() + usize::from(outside);
    let top = 84.0 + 20.0 * px(rows);
    let height = grid.height(step);
    let (left, right) = grid.sides(CENTER, step);
    let bottom = 114 + 20 * i32::try_from(rows).expect("bounded layout") + height;
    let mut p = Panel::new(
        &heading("Arrows", &first.space),
        u32::try_from(bottom).expect("bounded layout"),
    );
    grid.draw(&mut p, CENTER, top, step);
    let places = grid.places(CENTER, top, step);
    let mut wide = right + 34;
    let edge = f64::from(left);
    for (row, ((name, _), pairs)) in relations.iter().zip(&groups).enumerate() {
        let (color, dash) = STYLES[row];
        let y = 66.0 + 20.0 * px(row);
        let label = short(name, 36);
        p.arrow((edge - 20.0, y), (edge + 14.0, y), color, dash);
        p.text(edge + 22.0, y + 5.0, &label, 14.0, "start");
        wide =
            wide.max(left + 32 + 9 * i32::try_from(label.chars().count()).expect("a short label"));
        for (from, to) in pairs {
            let (start, end) = (places[from], places[to]);
            let cells = (end.0 - start.0).abs().max((end.1 - start.1).abs()) / f64::from(step);
            let bend = 0.12 * (cells - 1.0).min(4.0) + 0.14 * px(row);
            p.edge(from, to, start, end, Link::Curve(color, dash, bend));
            p.end();
        }
    }
    if outside {
        let y = 71.0 + 20.0 * px(relations.len());
        p.text(edge - 20.0, y, "Pairs that leave these points are not shown.", 12.0, "start");
        wide = wide.max(left + 290);
    }
    p.alone(left - 34, 48, wide, bottom);
    p.finish()
}

/// Restrict the source of a map and show every pair. The limit applies
/// separately to the supplied source set and to the restricted pairs.
pub fn relation(
    reads: &Relation,
    domain: Option<&Set>,
    params: &Values,
    limit: usize,
) -> Result<Figure> {
    check_limit(limit)?;
    let mut source = Degrees::new();
    let points;
    let pairs = if let Some(set) = domain {
        let inputs: BTreeSet<_> = reads.basic_views().map(|((space, _), _)| space).collect();
        points = set.points(params, limit)?;
        for point in &points {
            if inputs.contains(&point.space) {
                source.insert(point, 0);
            }
        }
        reads.restrict_domain(set)?.pairs(params, limit)?
    } else {
        reads.pairs(params, limit)?
    };
    let mut image = Degrees::new();
    for (from, to) in &pairs {
        *source.entry(from).or_default() += 1;
        *image.entry(to).or_default() += 1;
    }

    let mut views: Vec<_> = transformation(&source, &image).transpose()?.into_iter().collect();
    let unit = if pairs.len() == 1 { "pair" } else { "pairs" };
    let title = format!("Relation   /   {} {unit}", pairs.len());
    let rows = u32::try_from(source.len().max(image.len())).expect("bounded layout");
    let mut p = Panel::new(&title, 110 + rows * 24);
    p.text(30.0, 70.0, "Source", 14.0, "start");
    p.text(285.0, 70.0, "Image size", 12.0, "end");
    p.text(615.0, 70.0, "Preimage size", 12.0, "start");
    p.text(870.0, 70.0, "Target", 14.0, "end");
    let left = column(&mut p, &source, rows, true);
    let right = column(&mut p, &image, rows, false);
    for (from, to) in &pairs {
        p.edge(from, to, (307.0, left[from]), (593.0, right[to]), Link::Arrow(SLATE, "none"));
        p.end();
    }
    views.push(p.finish()?);
    Figure::stack(views)
}

type Degrees<'a> = BTreeMap<&'a Point, usize>;

fn transformation(source: &Degrees<'_>, image: &Degrees<'_>) -> Option<Result<Figure>> {
    let before = Lattice::new(source.keys().map(|&point| (point, Mark::Solid)))?;
    let after = Lattice::new(image.keys().map(|&point| (point, Mark::Image)))?;
    let step = before.step(310)?.min(after.step(310)?);
    let h = before.height(step).max(after.height(step));
    let middle = 104.0 + f64::from(h) / 2.0;
    let mut p = Panel::new("Transformation", 146 + u32::try_from(h).ok()?);
    let views = [(before, 226, "Source", source), (after, 674, "Image", image)];
    for (grid, center, side, points) in views {
        let (point, _) = points.first_key_value()?;
        p.text(f64::from(center), 70.0, heading(side, &point.space), 14.0, "middle");
        grid.draw(&mut p, center, middle - f64::from(grid.height(step)) / 2.0, step);
    }
    p.arrow((418.0, middle), (482.0, middle), SLATE, "none");
    Some(p.finish())
}

fn column<'a>(
    p: &mut Panel,
    points: &Degrees<'a>,
    rows: u32,
    left: bool,
) -> BTreeMap<&'a Point, f64> {
    let (dot, label, count, anchor) =
        if left { (300.0, 30.0, 277.0, "start") } else { (600.0, 870.0, 623.0, "end") };
    let mut positions = BTreeMap::new();
    for (row, (&point, &degree)) in points.iter().enumerate() {
        let y = 84.0 + 24.0 * f64::from(rows) * (px(row) + 0.5) / px(points.len());
        p.point(point);
        p.text(label, y + 5.0, short_point(point, 26), 14.0, anchor);
        p.text(count, y + 5.0, degree, 14.0, "middle");
        let mark = if left { Mark::Solid } else { Mark::Image };
        mark.draw(p, dot, y);
        p.end();
        positions.insert(point, y);
    }
    positions
}
