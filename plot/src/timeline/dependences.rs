use super::panel;
use crate::draw::{BLUE, Link, ORANGE, PURPLE, RED, px, short_point};
use crate::{Figure, Result, check_limit};
use icosa::{Point, Values, schedule::Dependences};

/// Draw one row per dependence kind and instance pair. Each unordered
/// conflict appears once, without an arrow. All rows share one limit.
pub fn dependences(facts: &Dependences, params: &Values, limit: usize) -> Result<Figure> {
    check_limit(limit)?;
    let mut rows = Vec::new();
    for (relation, label, link) in [
        (facts.raw(), "Flow (RAW)", Link::Arrow(BLUE, "none")),
        (facts.war(), "Anti (WAR)", Link::Arrow(ORANGE, "9 5")),
        (facts.waw(), "Output (WAW)", Link::Arrow(PURPLE, "1 5")),
    ] {
        for (from, to) in relation.pairs(params, limit - rows.len())? {
            rows.push((from, to, label, link));
        }
    }
    let mut conflicts = Vec::new();
    // The checker reports unordered conflicts in both directions.
    for (a, b) in facts.ambiguous().pairs(params, 2 * (limit - rows.len()))? {
        if a <= b {
            conflicts.push((a, b, "No guaranteed order", Link::Line(RED)));
        }
    }

    if conflicts.is_empty() {
        return diagram("Dependences", &rows, limit);
    }
    let warning = diagram("Unordered accesses", &conflicts, limit - rows.len())?;
    if rows.is_empty() {
        return Ok(warning);
    }
    Figure::stack(vec![warning, diagram("Possible dependences", &rows, limit)?])
}

fn diagram(title: &str, rows: &[(Point, Point, &str, Link)], limit: usize) -> Result<Figure> {
    let mut p = panel(title, rows.len(), limit)?;
    if rows.is_empty() {
        p.text(30.0, 76.0, "No dependences or unordered conflicts", 14.0, "start");
    }
    for (i, (from, to, label, link)) in rows.iter().enumerate() {
        let y = 81.0 + px(i) * 44.0;
        p.line(30.0, y - 25.0, 870.0, y - 25.0, "#ddd");
        p.edge(from, to, (335.0, y + 6.0), (565.0, y + 6.0), *link);
        p.text(450.0, y - 3.0, label, 14.0, "middle");
        p.end();
        for (x, point, anchor) in [(320.0, from, "end"), (580.0, to, "start")] {
            p.point(point);
            p.text(x, y + 5.0, short_point(point, 29), 16.0, anchor);
            p.end();
        }
    }
    p.finish()
}
