//! Pseudocode for the same integer scans that drive source emission.
use engine::{Affine, Condition, Floor, Int, LoopIndex, LoopNode, LoopRange, Test};
use std::fmt::Write;

fn index(axis: LoopIndex) -> String {
    match axis {
        LoopIndex::Outer(i) => format!("t{i}"),
        LoopIndex::Coordinate(i) => format!("x{i}"),
        LoopIndex::Floor(i) => format!("q{i}"),
        LoopIndex::Parameter(name) => format!("${name}"),
    }
}

fn expression(f: &Affine) -> String {
    let mut text = String::new();
    for (axis, k) in LoopIndex::terms(f) {
        if *k < Int::ZERO {
            text.push_str(if text.is_empty() { "-" } else { " - " });
        } else if !text.is_empty() {
            text.push_str(" + ");
        }
        let magnitude = if *k < Int::ZERO { -k } else { k.clone() };
        if magnitude != Int::ONE {
            write!(text, "{magnitude}*").unwrap();
        }
        text.push_str(&index(axis));
    }
    let c = f.intercept();
    if text.is_empty() {
        return c.to_string();
    }
    if *c < Int::ZERO {
        write!(text, " - {}", -c).unwrap();
    } else if *c > Int::ZERO {
        write!(text, " + {c}").unwrap();
    }
    text
}

fn clause(conditions: &[Condition]) -> String {
    let conditions = conditions.iter().map(|condition| {
        let x = expression(&condition.form);
        match &condition.test {
            Test::Nonnegative => format!("{x} >= 0"),
            Test::Equal => format!("{x} == 0"),
            Test::Unequal => format!("{x} != 0"),
            Test::Divisible(d, true) => format!("({x}) % {d} == 0"),
            Test::Divisible(d, false) => format!("({x}) % {d} != 0"),
        }
    });
    conditions.collect::<Vec<_>>().join(" and ")
}

fn quotient(Floor { numerator, divisor }: &Floor, rounding: &str) -> String {
    let x = expression(numerator);
    if *divisor == Int::ONE { x } else { format!("{rounding}(({x}) / {divisor})") }
}

fn bound(terms: &[Floor], op: &str, rounding: &str) -> String {
    if let [term] = terms {
        return quotient(term, rounding);
    }
    let args = terms.iter().map(|t| quotient(t, rounding)).collect::<Vec<_>>().join(", ");
    format!("{op}({args})")
}

fn interval(axis: &str, range: &LoopRange) -> String {
    let lower = bound(&range.lower, "max", "ceil");
    let upper = bound(&range.upper, "min", "floor");
    let mut text = format!("[{lower}, {upper}]");
    if range.step != Int::ONE {
        let phase = expression(&range.phase);
        write!(text, " where {axis} ≡ {phase} (mod {})", range.step).unwrap();
    }
    if !range.guard.is_empty() {
        write!(text, " if {}", clause(&range.guard)).unwrap();
    }
    text
}

fn render(nodes: &[LoopNode], indent: &str, text: &mut String) {
    let inner = format!("{indent}    ");
    for node in nodes {
        match node {
            LoopNode::Let { index: axis, value, body } => {
                writeln!(text, "{indent}{} = {}", index(*axis), quotient(value, "floor")).unwrap();
                render(body, indent, text);
            }
            LoopNode::If { any, body } => {
                let any = any.iter().map(|all| clause(all)).collect::<Vec<_>>().join(" or ");
                writeln!(text, "{indent}if {any}:").unwrap();
                render(body, &inner, text);
            }
            LoopNode::Scan { index: axis, ranges, body } => {
                let axis = index(*axis);
                let ranges = ranges.iter().map(|r| interval(&axis, r)).collect::<Vec<_>>();
                writeln!(text, "{indent}for {axis} in {}:", ranges.join(" ∪ ")).unwrap();
                render(body, &inner, text);
            }
            LoopNode::Call { name, arity } => {
                let axes = (0..*arity).map(|i| format!("x{i}")).collect::<Vec<_>>().join(", ");
                writeln!(text, "{indent}emit {name}[{axes}]").unwrap();
            }
        }
    }
}

pub(super) fn describe(nodes: &[LoopNode]) -> String {
    if nodes.is_empty() {
        return "pass".to_owned();
    }
    let mut text = String::new();
    render(nodes, "", &mut text);
    text.pop();
    text
}

use crate::{
    Int as Integer, big,
    inspection::{Tuple, predicate, tuple},
};
use pyo3::{prelude::*, types::PyTuple};

fn form(py: Python<'_>, f: &Affine) -> PyResult<(Integer, Tuple)> {
    Ok((
        big(f.intercept()),
        PyTuple::new(py, LoopIndex::terms(f).map(|(axis, k)| (index(axis), big(k))))?.unbind(),
    ))
}

fn floor(py: Python<'_>, f: &Floor) -> PyResult<((Integer, Tuple), Integer)> {
    Ok((form(py, &f.numerator)?, big(&f.divisor)))
}

fn conditions(py: Python<'_>, guards: &[Condition]) -> PyResult<Tuple> {
    tuple(
        py,
        guards.iter().map(|c| {
            let (op, d) = predicate(&c.test);
            Ok((op, d, form(py, &c.form)?))
        }),
    )
}

/// An immutable loop instruction. Only fields applicable to its kind are populated.
#[pyclass(frozen, get_all, module = "icosa")]
pub(crate) struct LoopNodeView {
    kind: &'static str,
    index: Option<String>,
    value: Option<Py<PyTuple>>,
    guards: Option<Tuple>,
    ranges: Option<Tuple>,
    name: Option<String>,
    arity: Option<usize>,
    body: Tuple,
}

pub(crate) fn tree(py: Python<'_>, nodes: &[LoopNode]) -> PyResult<Tuple> {
    tuple(
        py,
        nodes.iter().map(|node| {
            let mut view = LoopNodeView {
                kind: "call",
                index: None,
                value: None,
                guards: None,
                ranges: None,
                name: None,
                arity: None,
                body: PyTuple::empty(py).unbind(),
            };
            match node {
                LoopNode::Call { name, arity } => {
                    view.name = Some(name.to_string());
                    view.arity = Some(*arity);
                }
                LoopNode::Let { index: axis, value, body } => {
                    view.kind = "let";
                    view.index = Some(index(*axis));
                    view.value = Some(floor(py, value)?.into_pyobject(py)?.unbind());
                    view.body = tree(py, body)?;
                }
                LoopNode::If { any, body } => {
                    view.kind = "if";
                    view.guards = Some(tuple(py, any.iter().map(|all| conditions(py, all)))?);
                    view.body = tree(py, body)?;
                }
                LoopNode::Scan { index: axis, ranges, body } => {
                    view.kind = "scan";
                    view.index = Some(index(*axis));
                    view.ranges = Some(tuple(
                        py,
                        ranges.iter().map(|r| {
                            let bounds =
                                |terms: &[Floor]| tuple(py, terms.iter().map(|f| floor(py, f)));
                            Ok((
                                bounds(&r.lower)?,
                                bounds(&r.upper)?,
                                form(py, &r.phase)?,
                                big(&r.step),
                                conditions(py, &r.guard)?,
                            ))
                        }),
                    )?);
                    view.body = tree(py, body)?;
                }
            }
            Ok(view)
        }),
    )
}
