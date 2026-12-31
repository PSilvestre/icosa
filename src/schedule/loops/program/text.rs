//! Forms, conditions and loops as text.
use super::{Indices, LoopIndex, LoopNode, LoopRange};
use crate::algebra::{Condition, Floor};
use crate::{Affine, Int, Test};
use num_integer::Integer;
use num_traits::{One, Signed};
use std::fmt::{self, Write};

/// `text`, in parentheses if it is more than one name or number.
pub(in crate::schedule::loops) fn grouped(text: String) -> String {
    if text.contains(' ') || text.starts_with('-') { format!("({text})") } else { text }
}

impl LoopIndex {
    /// The form as a sum with a `name` for each variable and the constant last.
    pub fn sum<T: fmt::Display>(form: &Affine, name: impl Fn(Self) -> T) -> String {
        let mut text = String::new();
        form.write_named(&mut text, |x| name(Self::of(x))).expect("a string accepts all text");
        text
    }
}

impl Condition {
    /// Forms and an operator `==`, `!=`, `<=` or `>=` such that `left operator right` states the
    /// condition. The constant is on the right and each term on the side where its coefficient is
    /// positive, so a bound on one variable needs no arithmetic.
    ///
    /// For [`Test::Divisible`], all terms are on the left, which stands for its remainder in
    /// `0..divisor`.
    pub fn sides(&self) -> (Affine, &'static str, Affine) {
        let flip = self.form.iter().next().is_some_and(|(_, c)| c.is_negative());
        let form = if flip { -self.form.clone() } else { self.form.clone() };
        let (offset, linear) = form.into_linear();
        let operator = match &self.test {
            Test::Divisible(d, yes) => {
                let remainder = Affine::constant((-offset).mod_floor(d));
                return (linear, if *yes { "==" } else { "!=" }, remainder);
            }
            Test::Equal => "==",
            Test::Unequal => "!=",
            Test::Nonnegative if flip => "<=",
            Test::Nonnegative => ">=",
        };
        let side = |constant: Int, negative: bool| {
            let terms = linear.iter().filter(|(_, c)| c.is_negative() == negative);
            Affine::from_coefficients(constant, terms.map(|(x, c)| (x, c.abs())))
        };
        (side(Int::ZERO, false), operator, side(-offset, true))
    }
}

pub(super) fn index(x: LoopIndex) -> String {
    match x {
        LoopIndex::Outer(k) => format!("t{k}"),
        LoopIndex::Coordinate(k) => format!("x{k}"),
        LoopIndex::Floor(k) => format!("q{k}"),
        LoopIndex::Parameter(name) => format!("${name}"),
    }
}

fn clause(tests: &[Condition]) -> String {
    let tests = tests.iter().map(|condition| {
        let (left, operator, right) = condition.sides();
        let (left, right) = (LoopIndex::sum(&left, index), LoopIndex::sum(&right, index));
        match &condition.test {
            Test::Divisible(d, _) => format!("{} % {d} {operator} {right}", grouped(left)),
            _ => format!("{left} {operator} {right}"),
        }
    });
    tests.collect::<Vec<_>>().join(" and ")
}

fn quotient(Floor { numerator, divisor }: &Floor, rounding: &str) -> String {
    let x = LoopIndex::sum(numerator, index);
    if divisor.is_one() { x } else { format!("{rounding}({} / {divisor})", grouped(x)) }
}

fn bound(bounds: &[Floor], choice: &str, rounding: &str) -> String {
    let texts: Vec<_> = bounds.iter().map(|bound| quotient(bound, rounding)).collect();
    if let [text] = texts.as_slice() {
        return text.clone();
    }
    format!("{choice}({})", texts.join(", "))
}

fn interval(x: &str, range: &LoopRange) -> String {
    let lower = bound(&range.lower, "max", "ceil");
    let upper = bound(&range.upper, "min", "floor");
    let mut text = format!("[{lower}, {upper}]");
    if !range.step.is_one() {
        let phase = LoopIndex::sum(&range.phase, index);
        write!(text, " where {x} ≡ {phase} (mod {})", range.step).unwrap();
    }
    if !range.guard.is_empty() {
        write!(text, " if {}", clause(&range.guard)).unwrap();
    }
    text
}

/// The values after a call, a mark or a launch.
fn values(indices: &[Indices]) -> String {
    let mut out = String::new();
    for Indices { name, cases } in indices {
        let cases = cases.iter().map(|(tests, values)| {
            let values: Vec<_> = values.iter().map(|value| LoopIndex::sum(value, index)).collect();
            let test =
                if tests.is_empty() { String::new() } else { format!(" if {}", clause(tests)) };
            format!("[{}]{test}", values.join(", "))
        });
        write!(out, " {name}={}", cases.collect::<Vec<_>>().join(" else ")).unwrap();
    }
    out
}

impl LoopNode {
    fn lines(&self, depth: usize, out: &mut Vec<String>) {
        let (head, body, inner) = match self {
            Self::Let { index: x, value, body } => {
                (format!("{} = {}", index(*x), quotient(value, "floor")), body.as_slice(), depth)
            }
            Self::If { any, body } => {
                let any: Vec<_> = any.iter().map(|all| clause(all)).collect();
                (format!("if {}:", any.join(" or ")), body.as_slice(), depth + 1)
            }
            Self::Assume { any, body } => {
                let any: Vec<_> = any.iter().map(|all| clause(all)).collect();
                (format!("assume {}", any.join(" or ")), body.as_slice(), depth)
            }
            Self::Mark { name, indices, body, .. } => {
                (format!("mark {name}{}:", values(indices)), body.as_slice(), depth + 1)
            }
            Self::Launch { kernel, arguments, indices } => {
                let arguments: Vec<_> = arguments.iter().map(|&x| index(x)).collect();
                let head = format!("launch {kernel}({}){}", arguments.join(", "), values(indices));
                (head, [].as_slice(), depth)
            }
            Self::Scan { index: x, parallel, ranges, body, .. } => {
                let x = index(*x);
                let ranges: Vec<_> = ranges.iter().map(|range| interval(&x, range)).collect();
                let kind = if *parallel { "parallel for" } else { "for" };
                (format!("{kind} {x} in {}:", ranges.join(" ∪ ")), body.as_slice(), depth + 1)
            }
            Self::Call { name, arity, indices } => {
                let coordinates: Vec<_> = (0..*arity).map(|k| format!("x{k}")).collect();
                let head = format!("emit {name}[{}]{}", coordinates.join(", "), values(indices));
                (head, [].as_slice(), depth)
            }
        };
        out.push("    ".repeat(depth) + &head);
        for node in body {
            node.lines(inner, out);
        }
    }
}

/// Pseudocode of the node and its body, without a final line break. A parameter prints as `$N`.
impl fmt::Display for LoopNode {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut lines = Vec::new();
        self.lines(0, &mut lines);
        f.write_str(&lines.join("\n"))
    }
}
