use super::{panel, plan};
use crate::draw::{Link, PURPLE, Panel, SLATE, TEAL, px, short, short_point};
use crate::{Error, Figure, Result, check_limit};
use icosa::schedule::{Conflict, ConflictKind};
use icosa::{
    Error as Failure, Name, Point, Problem, Values,
    schedule::{Kind, OrderFailure, OrderWitness},
};

struct Pair<'a> {
    rule: Name,
    kind: Kind,
    from: &'a Point,
    to: &'a Point,
    params: &'a Values,
}

impl<'a> Pair<'a> {
    fn required(rule: Name, from: &'a Point, to: &'a Point, params: &'a Values) -> Self {
        Self { rule, kind: Kind::Before, from, to, params }
    }

    fn draw(&self, p: &mut Panel, row: usize) {
        let y = 101.0 + px(row) * 44.0;
        p.line(30.0, y - 22.0, 870.0, y - 22.0, "#ccc");
        let (kind, link) = match self.kind {
            Kind::Before => ("before", Link::Arrow(SLATE, "none")),
            Kind::Align => ("align", Link::Line(TEAL)),
            Kind::Near => ("near", Link::Line(PURPLE)),
        };
        p.edge(self.from, self.to, (402.0, y + 5.0), (486.0, y + 5.0), link);
        p.text(30.0, y + 5.0, short(self.rule, 17), 14.0, "start");
        p.text(444.0, y - 4.0, kind, 12.0, "middle");
        let params = self.params.iter().map(|(k, v)| format!("{k} = {v}")).collect::<Vec<_>>();
        let params = params.join(", ");
        p.titled(&format!("{}   {params}", self.rule));
        p.text(672.0, y + 4.0, short(params, 24), 12.0, "start");
        p.end();
        p.end();
        for (x, point, anchor) in [(390.0, self.from, "end"), (498.0, self.to, "start")] {
            p.point(point);
            p.text(x, y + 5.0, short_point(point, 19), 13.0, anchor);
            p.end();
        }
    }
}

fn pairs<'a>(
    title: &str,
    rows: impl ExactSizeIterator<Item = Pair<'a>>,
    limit: usize,
    independent: bool,
) -> Result<Figure> {
    let mut p = panel(title, rows.len(), limit)?;
    if rows.len() == 0 {
        p.text(30.0, 68.0, "No scoped pairs", 14.0, "start");
    } else {
        p.text(30.0, 68.0, "Rule", 13.0, "start");
        p.text(444.0, 68.0, "Instance pair", 13.0, "middle");
        p.text(672.0, 68.0, "Parameters", 13.0, "start");
    }
    for (i, pair) in rows.enumerate() {
        if independent {
            p.isolate(i);
        }
        pair.draw(&mut p, i);
    }
    p.finish()
}

/// Show named scoped pairs. With `conflicts`, show a concrete cycle at
/// this binding or a checked serialization if the input is acyclic.
pub fn problem(
    problem: &Problem,
    params: &Values,
    conflicts: bool,
    limit: usize,
) -> Result<Figure> {
    check_limit(limit)?;
    if conflicts {
        return match problem.linearize(params, limit) {
            Ok(checked) => plan(&checked, limit),
            Err(error @ Failure::Cycle(_)) => {
                let cycle = problem.diagnose_cycle(params, limit)?.ok_or(error)?;
                conflict(&cycle, limit)
            }
            Err(error) => Err(error.into()),
        };
    }
    let mut rows = Vec::new();
    for rule in problem.rules() {
        for (from, to) in rule.pairs().pairs(params, limit - rows.len())? {
            rows.push((rule, from, to));
        }
    }
    let pairs_iter = rows.iter().map(|(rule, from, to)| Pair {
        rule: rule.name(),
        kind: rule.kind(),
        from,
        to,
        params,
    });
    pairs("Scoped rules", pairs_iter, limit, false)
}

/// Show a closed walk or independent counterexamples to a clock family.
pub fn conflict(conflict: &Conflict, limit: usize) -> Result<Figure> {
    check_limit(limit)?;
    let title = match conflict.kind() {
        ConflictKind::Cycle => "Concrete cycle",
        ConflictKind::Exhausted => "Clock family exhausted · independent witnesses",
    };
    let rows = conflict
        .witnesses()
        .iter()
        .map(|w| Pair::required(w.rule, &w.before, &w.after, &w.parameters));
    pairs(title, rows, limit, conflict.kind() == ConflictKind::Exhausted)
}

/// Display a failed check or an interrupted search without inferring a cycle.
pub fn diagnostic(error: &Failure, limit: usize) -> Result<Figure> {
    check_limit(limit)?;
    let title = match error {
        Failure::Violation(pair) => {
            let OrderWitness { rule, before, after, parameters, reason } = &**pair;
            let rule = rule.unwrap_or(Name::ANONYMOUS);
            let title = match reason {
                OrderFailure::Reversed => "Order violation",
                OrderFailure::Unordered => "Missing order",
                OrderFailure::MissingClock => "Missing time",
            };
            let pair = Pair::required(rule, before, after, parameters);
            return pairs(title, std::iter::once(pair), limit, false);
        }
        Failure::Cycle(edges) => {
            let params = Values::new();
            let rows =
                edges.iter().map(|(from, rule, to)| Pair::required(*rule, from, to, &params));
            return pairs("Concrete cycle", rows, limit, false);
        }
        Failure::Exhausted => "Clock family exhausted",
        Failure::Limit(_) | Failure::Cancelled | Failure::Deadline => "Undecided",
        Failure::MemoryBudget { .. } => "Memory budget exceeded",
        Failure::Stalled => "Affine search stalled",
        _ => return Err(Error::Invalid("expected a scheduling diagnostic".into())),
    };
    let mut p = Panel::new(title, 100);
    p.text(30.0, 72.0, short(error, 92), 14.0, "start");
    p.finish()
}
