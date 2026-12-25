//! Compact integer notation for interactive display. Keep the ordinary
//! formatter stable for file interchange.
use super::{Affine, Atom, BTreeMap, Int, Test, Var, Write, locals, operator, variable_text};
use num_traits::Signed;

pub(super) fn reserved(name: &str) -> bool {
    matches!(name, "i" | "j" | "k" | "u" | "v" | "w")
        || name.strip_prefix(['a', 'b', 'q', 't']).is_some_and(|s| s.parse::<u32>().is_ok())
}

pub(super) fn variable(x: Var, prefix: &str) -> String {
    let short = match x {
        Var::Input(i) => ["i", "j", "k"].get(usize::from(i)),
        Var::Output(i) => ["u", "v", "w"].get(usize::from(i)),
        _ => None,
    };
    short.map_or_else(|| variable_text(x, prefix, "a"), |name| format!("{prefix}{name}"))
}

pub(super) fn guard(out: &mut String, row: &[Atom], name: impl Fn(Var) -> String + Copy) {
    let affine = |expr: &Affine| {
        let mut text = String::new();
        expr.write_named(&mut text, name).unwrap();
        text
    };
    let locals = locals(row);
    if !locals.is_empty() {
        let names = locals.iter().copied().map(name).collect::<Vec<_>>();
        write!(out, "exists ({} : ", names.join(", ")).unwrap();
    }
    let mut bounds = Bounds::new();
    let mut constraints = Vec::new();
    for Atom(expr, test) in row {
        let op = operator(test);
        if let Test::Divisible(d, _) = test {
            constraints.push(format!("({}) mod {d} {op} 0", affine(expr)));
            continue;
        }
        // Isolate a coordinate with unit coefficient. An integral upper
        // bound b can be written as a half-open range ending at b + 1.
        let unit = expr
            .iter()
            .find(|(x, c)| matches!(x, Var::Input(_) | Var::Output(_)) && c.abs() == Int::ONE);
        let Some((x, c)) = unit else {
            constraints.push(format!("{} {op} 0", affine(expr)));
            continue;
        };
        let rest = expr.split(x).1;
        let rhs = if c.is_positive() { -rest } else { rest };
        if *test != Test::Nonnegative {
            constraints.push(format!("{} {op} {}", name(x), affine(&rhs)));
        } else if c.is_positive() {
            bounds.entry(x).or_default().0.push(affine(&rhs));
        } else {
            bounds.entry(x).or_default().1.push(affine(&(rhs + Affine::constant(1))));
        }
    }
    append_bounds(bounds, name, &mut constraints);
    out.push_str(&constraints.join(" and "));
    if !locals.is_empty() {
        out.push(')');
    }
}

type Bounds = BTreeMap<Var, (Vec<String>, Vec<String>)>;

fn append_bounds(bounds: Bounds, name: impl Fn(Var) -> String, constraints: &mut Vec<String>) {
    for (x, (mut lower, mut upper)) in bounds {
        let x = name(x);
        while !lower.is_empty() || !upper.is_empty() {
            let lo = lower.pop().map_or_else(String::new, |b| format!("{b} <= "));
            let hi = upper.pop().map_or_else(String::new, |b| format!(" < {b}"));
            constraints.push(format!("{lo}{x}{hi}"));
        }
    }
}
