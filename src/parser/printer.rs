//! ISL text of sets and relations. Each printed constraint reads back as the same atom.
use crate::algebra::{Side, Space};
use crate::name::Var;
use crate::name::parameter_word;
use crate::solver::{Atom, Test, locals};
use crate::{Affine, Int, Key, Name, Union};
use num_traits::Signed;
use std::collections::BTreeMap;
use std::fmt::{self, Display, Formatter, Write};

/// ISL text. Parsing it gives an equal set or relation. ISL itself reads every name but a
/// quoted one.
impl<K: Key> Display for Union<K> {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        let names = Names::new(&self.1);
        let mut out = names.header();
        let mut separator = "";
        for (key, formula) in &self.0 {
            let (a, b) = key.sides();
            let mut head = names.tuple(a, Side::Input);
            if let Some(b) = b {
                write!(head, " -> {}", names.tuple(b, Side::Output))?;
            }
            if formula.clauses().is_empty() {
                write!(out, "{separator}{head} : false")?;
                separator = "; ";
            }
            for row in formula.clauses() {
                out.push_str(separator);
                separator = "; ";
                out.push_str(&head);
                if !row.is_empty() {
                    write!(out, " : {}", names.guard(row))?;
                } else if head.is_empty() {
                    out.push_str(": true");
                }
            }
        }
        out.push_str(" }");
        f.write_str(&out)
    }
}

/// The names of variables in one text. Coordinates differ from every declared parameter.
pub(super) struct Names<'a> {
    parameters: &'a [Name],
    prefix: String,
}

impl<'a> Names<'a> {
    pub(super) fn new(parameters: &'a [Name]) -> Self {
        let texts: Vec<_> = parameters.iter().map(Name::to_string).collect();
        let longest = texts.iter().map(|s| s.len() - s.trim_start_matches('_').len()).max();
        let clash = texts.iter().any(|name| reserved(name));
        let prefix = if clash { "_".repeat(longest.unwrap_or(0) + 1) } else { String::new() };
        Self { parameters, prefix }
    }

    pub(super) fn header(&self) -> String {
        if self.parameters.is_empty() {
            return "{ ".to_owned();
        }
        let words: Vec<_> = self.parameters.iter().copied().map(parameter_word).collect();
        format!("[{}] -> {{ ", words.join(", "))
    }

    pub(super) fn tuple(&self, space: &Space, side: Side) -> String {
        let mut out = String::new();
        let mut coordinate = |out: &mut String, i| out.write_str(&self.variable(side.var(i)));
        space.write(&mut out, &mut coordinate).expect("a string accepts all text");
        out
    }

    fn variable(&self, x: Var) -> String {
        let (letters, letter, index) = match x {
            Var::Input(i) => (["i", "j", "k"], "a", u32::from(i)),
            Var::Output(i) => (["u", "v", "w"], "b", u32::from(i)),
            Var::Local(i) => ([""; 3], "q", i),
            Var::Temporary(i) => ([""; 3], "t", i),
            Var::Parameter(name) => return parameter_word(name),
        };
        let prefix = &self.prefix;
        match letters.get(index as usize) {
            Some(short) if !short.is_empty() => format!("{prefix}{short}"),
            _ => format!("{prefix}{letter}{index}"),
        }
    }

    pub(super) fn affine(&self, expr: &Affine) -> String {
        let mut text = String::new();
        expr.write_named(&mut text, |x| self.variable(x)).expect("a string accepts all text");
        text
    }

    fn guard(&self, row: &[Atom]) -> String {
        let mut bounds = Bounds::new();
        let mut constraints = Vec::new();
        for Atom(expr, test) in row {
            let op = match test {
                Test::Nonnegative => ">=",
                Test::Equal | Test::Divisible(_, true) => "=",
                Test::Unequal | Test::Divisible(_, false) => "!=",
            };
            if let Test::Divisible(d, _) = test {
                constraints.push(format!("({}) mod {d} {op} 0", self.affine(expr)));
                continue;
            }
            // Isolate a coordinate with a unit coefficient, preferably a positive one.
            let unit = expr
                .iter()
                .filter(|(x, c)| matches!(x, Var::Input(_) | Var::Output(_)) && c.abs() == Int::ONE)
                .min_by_key(|(_, c)| c.is_negative());
            let Some((x, c)) = unit else {
                constraints.push(format!("{} {op} 0", self.affine(expr)));
                continue;
            };
            let rest = expr.split(x).1;
            match (test, c.is_positive()) {
                (Test::Nonnegative, true) => {
                    bounds.entry(x).or_default().0.push(self.affine(&-rest));
                }
                // An integral upper bound b is also a half-open range that ends at b + 1.
                (Test::Nonnegative, false) => {
                    let end = rest + Affine::constant(1);
                    bounds.entry(x).or_default().1.push(self.affine(&end));
                }
                // The sides keep the sign of the tested form.
                (_, true) => {
                    constraints.push(format!("{} {op} {}", self.variable(x), self.affine(&-rest)));
                }
                (_, false) => {
                    constraints.push(format!("{} {op} {}", self.affine(&rest), self.variable(x)));
                }
            }
        }
        for (x, (mut lower, mut upper)) in bounds {
            let x = self.variable(x);
            while !lower.is_empty() || !upper.is_empty() {
                let lo = lower.pop().map_or_else(String::new, |b| format!("{b} <= "));
                let hi = upper.pop().map_or_else(String::new, |b| format!(" < {b}"));
                constraints.push(format!("{lo}{x}{hi}"));
            }
        }
        let text = constraints.join(" and ");
        let locals: Vec<_> = locals(row).into_iter().map(|x| self.variable(x)).collect();
        if locals.is_empty() { text } else { format!("exists ({} : {text})", locals.join(", ")) }
    }
}

type Bounds = BTreeMap<Var, (Vec<String>, Vec<String>)>;

/// Whether an unprefixed coordinate can have this name.
fn reserved(name: &str) -> bool {
    matches!(name, "i" | "j" | "k" | "u" | "v" | "w")
        || name.strip_prefix(['a', 'b', 'q', 't']).is_some_and(|s| s.parse::<u32>().is_ok())
}
