//! ISL text of sets and relations. Each printed constraint reads back as the same atom.
use crate::algebra::{Side, Space};
use crate::name::Var;
use crate::name::parameter_word;
use crate::solver::{Atom, Test, locals};
use crate::{Affine, Int, Key, Name, Union};
use num_traits::Signed;
use std::borrow::Cow;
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
                    out.push_str(" : ");
                    names.guard(&mut out, row)?;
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
    /// The word of each parameter.
    words: Vec<String>,
    prefix: String,
}

impl<'a> Names<'a> {
    pub(super) fn new(parameters: &'a [Name]) -> Self {
        let texts: Vec<_> = parameters.iter().map(Name::to_string).collect();
        let longest = texts.iter().map(|s| s.len() - s.trim_start_matches('_').len()).max();
        let clash = texts.iter().any(|name| reserved(name));
        let prefix = if clash { "_".repeat(longest.unwrap_or(0) + 1) } else { String::new() };
        let words = parameters.iter().copied().map(parameter_word).collect();
        Self { parameters, words, prefix }
    }

    pub(super) fn header(&self) -> String {
        if self.parameters.is_empty() {
            return "{ ".to_owned();
        }
        format!("[{}] -> {{ ", self.words.join(", "))
    }

    pub(super) fn tuple(&self, space: &Space, side: Side) -> String {
        let mut out = String::new();
        let mut coordinate = |out: &mut String, i| out.write_str(&self.variable(side.var(i)));
        space.write(&mut out, &mut coordinate).expect("a string accepts all text");
        out
    }

    fn variable(&self, x: Var) -> Cow<'_, str> {
        let (letters, letter, index) = match x {
            Var::Input(i) => (["i", "j", "k"], "a", u32::from(i)),
            Var::Output(i) => (["u", "v", "w"], "b", u32::from(i)),
            Var::Local(i) => ([""; 3], "q", i),
            Var::Temporary(i) => ([""; 3], "t", i),
            Var::Parameter(name) => {
                return match self.parameters.binary_search(&name) {
                    Ok(at) => Cow::Borrowed(&self.words[at]),
                    Err(_) => Cow::Owned(parameter_word(name)),
                };
            }
        };
        let prefix = &self.prefix;
        match letters.get(index as usize) {
            Some(&short) if !short.is_empty() && prefix.is_empty() => Cow::Borrowed(short),
            Some(short) if !short.is_empty() => Cow::Owned(format!("{prefix}{short}")),
            _ => Cow::Owned(format!("{prefix}{letter}{index}")),
        }
    }

    pub(super) fn affine(&self, out: &mut impl Write, expr: &Affine) -> fmt::Result {
        expr.write_named(out, |x| self.variable(x))
    }

    fn guard(&self, out: &mut String, row: &[Atom]) -> fmt::Result {
        let locals = locals(row);
        for (i, &x) in locals.iter().enumerate() {
            out.push_str(if i == 0 { "exists (" } else { ", " });
            out.push_str(&self.variable(x));
        }
        if !locals.is_empty() {
            out.push_str(" : ");
        }
        let mut bounds = Bounds::new();
        let mut separator = "";
        for Atom(expr, test) in row {
            let op = match test {
                Test::Nonnegative => ">=",
                Test::Equal | Test::Divisible(_, true) => "=",
                Test::Unequal | Test::Divisible(_, false) => "!=",
            };
            if let Test::Divisible(d, _) = test {
                separate(out, &mut separator);
                out.push('(');
                self.affine(out, expr)?;
                write!(out, ") mod {d} {op} 0")?;
                continue;
            }
            // Isolate a coordinate with a unit coefficient, preferably a positive one.
            let unit = expr
                .iter()
                .filter(|(x, c)| matches!(x, Var::Input(_) | Var::Output(_)) && c.abs() == Int::ONE)
                .min_by_key(|(_, c)| c.is_negative());
            let Some((x, c)) = unit else {
                separate(out, &mut separator);
                self.affine(out, expr)?;
                write!(out, " {op} 0")?;
                continue;
            };
            let rest = expr.split(x).1;
            match (test, c.is_positive()) {
                (Test::Nonnegative, true) => bounds.entry(x).or_default().0.push(-rest),
                // An integral upper bound b is also a half-open range that ends at b + 1.
                (Test::Nonnegative, false) => {
                    bounds.entry(x).or_default().1.push(rest + Affine::constant(1));
                }
                // The sides keep the sign of the tested form.
                (_, true) => {
                    separate(out, &mut separator);
                    write!(out, "{} {op} ", self.variable(x))?;
                    self.affine(out, &-rest)?;
                }
                (_, false) => {
                    separate(out, &mut separator);
                    self.affine(out, &rest)?;
                    write!(out, " {op} {}", self.variable(x))?;
                }
            }
        }
        self.ranges(out, bounds, separator)?;
        if !locals.is_empty() {
            out.push(')');
        }
        Ok(())
    }
    /// One constraint for each pair of a lower bound and an end.
    fn ranges(&self, out: &mut String, bounds: Bounds, mut separator: &str) -> fmt::Result {
        for (x, (mut lower, mut upper)) in bounds {
            while !lower.is_empty() || !upper.is_empty() {
                separate(out, &mut separator);
                if let Some(bound) = lower.pop() {
                    self.affine(out, &bound)?;
                    out.push_str(" <= ");
                }
                out.push_str(&self.variable(x));
                if let Some(bound) = upper.pop() {
                    out.push_str(" < ");
                    self.affine(out, &bound)?;
                }
            }
        }
        Ok(())
    }
}

fn separate(out: &mut String, separator: &mut &str) {
    out.push_str(separator);
    *separator = " and ";
}

/// The lower bounds and the ends of each coordinate.
type Bounds = BTreeMap<Var, (Vec<Affine>, Vec<Affine>)>;

/// Whether an unprefixed coordinate can have this name.
fn reserved(name: &str) -> bool {
    matches!(name, "i" | "j" | "k" | "u" | "v" | "w")
        || name.strip_prefix(['a', 'b', 'q', 't']).is_some_and(|s| s.parse::<u32>().is_ok())
}
