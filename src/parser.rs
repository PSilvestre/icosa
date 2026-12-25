//! Read a small ISL-style grammar. All tuple-local variables are existential
//! until projected out. Parameters keep their names across relation operations.
mod native;
mod pretty;
mod rational;
pub use rational::RationalSet;
mod tuple;
use crate::algebra::{Definitions, Side, Space};
use crate::name::Var;
use crate::solver::{Atom, Formula, Test, locals};
use crate::{Affine, Int, Key, LimitReason, Name, Relation, Result, Set, Union, invalid};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;
use std::str::FromStr;

impl FromStr for Set {
    type Err = crate::Error;
    fn from_str(text: &str) -> Result<Self> {
        let (pieces, names) = Parser::new(lex(text)?)?.pieces(|p, atoms| {
            if p.peek() == ":" {
                return Ok(Space::PARAMETERS);
            }
            p.tuple(Side::Input, atoms)
        })?;
        Ok(Union(pieces, names))
    }
}

impl FromStr for Relation {
    type Err = crate::Error;
    fn from_str(text: &str) -> Result<Self> {
        Self::parse_tokens(lex(text)?)
    }
}

impl Relation {
    fn parse_tokens(tokens: Vec<&str>) -> Result<Self> {
        let (pieces, names) = Parser::new(tokens)?.pieces(|p, atoms| {
            let source = p.tuple(Side::Input, atoms)?;
            p.expect("->")?;
            Ok((source, p.tuple(Side::Output, atoms)?))
        })?;
        Ok(Union(pieces, names))
    }
}

fn lex(mut text: &str) -> Result<Vec<&str>> {
    crate::runtime::charge_many(crate::Work::Parse, text.len().div_ceil(64))?;
    let mut tokens = Vec::new();
    loop {
        text = text.trim_start();
        let Some(first) = text.chars().next() else { return Ok(tokens) };
        let mut n = first.len_utf8();
        if let Some(op) =
            ["<<=", ">>=", "<<", ">>", "->", "<=", ">=", "!=", "==", "//", "&&", "||", "~!"]
                .into_iter()
                .find(|op| text.starts_with(op))
        {
            n = op.len();
        } else if first.is_ascii_digit() {
            n = text.bytes().take_while(u8::is_ascii_digit).count();
        } else if identifier(text) {
            n = text.chars().take_while(|&c| name_character(c)).count();
        }
        tokens.push(&text[..n]);
        text = &text[n..];
        if first.is_ascii_digit() && identifier(text) {
            tokens.push("*");
        }
    }
}

fn name_character(c: char) -> bool {
    c.is_ascii_alphanumeric() || matches!(c, '_' | '\'')
}

fn identifier(token: &str) -> bool {
    token.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_')
}

fn valid_name(token: &str) -> bool {
    identifier(token)
        && token.chars().all(name_character)
        && ![
            "nan", "infty", "infinity", "true", "false", "and", "or", "not", "exists", "implies",
            "floord", "ceild", "mod", "floor", "ceil", "min", "max",
        ]
        .iter()
        .any(|word| token.eq_ignore_ascii_case(word))
}

/// A declared parameter.
fn named(token: &str) -> Affine {
    Affine::parameter(Name::text(token))
}

type Fraction = (Affine, Int);

#[derive(Default)]
struct Parser<'a> {
    tokens: std::vec::IntoIter<&'a str>,
    /// The declared parameters, and their names in name order.
    parameters: BTreeSet<&'a str>,
    names: Vec<Name>,
    definitions: Definitions,
    locals: BTreeMap<&'a str, Affine>,
    in_guard: bool,
    assumptions: Vec<Atom>,
    expression_depth: usize,
}

impl<'a> Parser<'a> {
    fn new(tokens: Vec<&'a str>) -> Result<Self> {
        let mut parser = Self { tokens: tokens.into_iter(), ..Self::default() };
        if parser.peek() == "[" {
            parser.parameter_list()?;
            parser.expect("->")?;
        }
        Ok(parser)
    }

    fn parameter_list(&mut self) -> Result<()> {
        self.expect("[")?;
        if self.eat("]") {
            return Ok(());
        }
        loop {
            let name = self.name()?;
            if !self.parameters.insert(name) {
                return Err(invalid("duplicate parameter"));
            }
            self.names.push(Name::text(name));
            if self.eat("=") {
                self.parameter_value(name)?;
            }
            if !self.eat(",") {
                break;
            }
        }
        self.names.sort_unstable();
        self.expect("]")
    }

    fn peek(&self) -> &'a str {
        self.tokens.as_slice().first().copied().unwrap_or("")
    }
    fn take(&mut self) -> Result<&'a str> {
        self.tokens.next().ok_or_else(|| invalid("unexpected end of input"))
    }
    fn eat(&mut self, s: &str) -> bool {
        self.peek() == s && self.tokens.next().is_some()
    }
    fn expect(&mut self, s: &str) -> Result<()> {
        if !self.eat(s) {
            return Err(invalid(format!("expected {s}, found '{}'", self.peek())));
        }
        Ok(())
    }
    fn name(&mut self) -> Result<&'a str> {
        let name = self.take()?;
        if !valid_name(name) {
            return Err(invalid(format!("expected identifier, found {name}")));
        }
        Ok(name)
    }

    // Guard all recursive grammar edges, including chains without brackets
    // such as "not not ..." and "1 * 1 * ...". Tuple depth is independent.
    fn descend<T>(&mut self, parse: impl FnOnce(&mut Self) -> Result<T>) -> Result<T> {
        if self.expression_depth >= 128 {
            return Err(invalid("expression nesting exceeds 128 levels"));
        }
        self.expression_depth += 1;
        let result = parse(self);
        self.expression_depth -= 1;
        result
    }

    /// Parse the pieces and return the declared parameters in name order.
    fn body(
        mut self,
        mut piece: impl FnMut(&mut Self, Vec<Atom>) -> Result<()>,
    ) -> Result<Vec<Name>> {
        self.expect("{")?;
        if matches!(self.tokens.as_slice(), ["Sym", "=", ..]) {
            self.take()?;
            self.take()?;
            self.parameter_list()?;
        }
        while self.peek() != "}" {
            self.locals.clear();
            self.in_guard = false;
            let atoms = self.assumptions.clone();
            piece(&mut self, atoms)?;
            if !self.eat(";") {
                break;
            }
        }
        self.expect("}")?;
        if !self.peek().is_empty() {
            return Err(invalid("trailing input"));
        }
        Ok(self.names)
    }

    fn has_guard(&mut self) -> bool {
        self.in_guard = true;
        self.eat(":") && !matches!(self.peek(), "}" | ";")
    }

    /// Parse the pieces of a set or a relation. `head` reads what comes before the guard.
    fn pieces<K: Key>(
        self,
        head: impl Fn(&mut Self, &mut Vec<Atom>) -> Result<K>,
    ) -> Result<(BTreeMap<K, Formula>, Vec<Name>)> {
        let mut pieces = BTreeMap::<K, Formula>::new();
        let names = self.body(|p, mut atoms| {
            let key = head(p, &mut atoms)?;
            let guard = if p.has_guard() { p.guard()? } else { Formula::all([]) };
            let piece = p.definitions.finish(&p.names, atoms, guard)?;
            pieces.entry(key).or_default().append(piece);
            Ok(())
        })?;
        Ok((pieces, names))
    }

    fn guard(&mut self) -> Result<Formula> {
        let mut result = Formula::default();
        loop {
            let mut clause = self.condition()?;
            while self.eat("and") || self.eat("&&") || self.eat("&") {
                clause = clause.conjoin(self.condition()?)?;
            }
            result.append(clause);
            if !(self.eat("or") || self.eat("||")) {
                if self.eat("implies") {
                    let mut complement = Formula::all([]).minus(&result)?;
                    complement.append(self.descend(Self::guard)?);
                    return Ok(complement);
                }
                return Ok(result);
            }
        }
    }

    // Arithmetic parentheses and Boolean groups share an opening token.
    fn group(&self) -> bool {
        let mut depth = 0;
        for token in self.tokens.as_slice() {
            match *token {
                "(" => depth += 1,
                ")" if depth == 1 => break,
                ")" => depth -= 1,
                "<" | ">" | "=" | "<=" | ">=" | "==" | "!=" | "true" | "false" | "exists"
                | "not" | "!" => return true,
                _ => (),
            }
        }
        false
    }

    fn condition(&mut self) -> Result<Formula> {
        if self.eat("true") {
            return Ok(Formula::all([]));
        }
        if self.eat("false") {
            return Ok(Formula::default());
        }
        if self.eat("not") || self.eat("!") {
            return Formula::all([]).minus(&self.descend(Self::condition)?);
        }
        if self.peek() == "(" && self.group() {
            self.take()?;
            let f = self.descend(Self::guard)?;
            self.expect(")")?;
            return Ok(f);
        }
        if self.eat("exists") || self.eat("Exists") {
            return self.existential();
        }
        self.comparison()
    }

    fn existential(&mut self) -> Result<Formula> {
        let grouped = self.eat("(");
        let mut bound = Vec::new();
        let start = self.definitions.len();
        loop {
            let name = self.name()?;
            if self.parameters.contains(name) || self.locals.contains_key(name) {
                return Err(invalid("duplicate existential"));
            }
            let value = self.definitions.fresh();
            self.locals.insert(name, value.clone());
            bound.push(name);
            if self.eat("=") {
                let equal = Atom::eq(value - self.expr()?);
                self.definitions.require(Formula::all([equal]));
            }
            if !self.eat(",") {
                break;
            }
        }
        self.expect(":")?;
        let mut f = self.descend(Self::guard)?;
        if grouped {
            self.expect(")")?;
        }
        let end = self.definitions.len();
        f = self.definitions.apply(start, f)?;
        for name in &bound {
            self.locals.remove(name);
        }
        f.project((start..end).map(Definitions::temporary))
    }

    fn comparison(&mut self) -> Result<Formula> {
        const OPERATORS: [&str; 11] =
            ["<", "<=", ">", ">=", "=", "==", "!=", "<<", ">>", "<<=", ">>="];
        let mut result = Formula::all([]);
        let compared = self.chain(&OPERATORS, |left, op, right| {
            let link = if op.starts_with("<<") || op.starts_with(">>") {
                list_order(left, op, right)?
            } else {
                Formula::all(compare_lists(left, op, right)?)
            };
            result = std::mem::take(&mut result).conjoin(link)?;
            Ok(())
        })?;
        if !compared {
            return Err(invalid("expected comparison in guard"));
        }
        Ok(result)
    }

    /// Visit each link of a chain such as `0 <= i, j < N`. False if there is no operator.
    fn chain(
        &mut self,
        operators: &[&str],
        mut link: impl FnMut(&[Fraction], &str, &[Fraction]) -> Result<()>,
    ) -> Result<bool> {
        let mut left = self.list()?;
        let mut compared = false;
        while operators.contains(&self.peek()) {
            let op = self.take()?;
            let right = self.list()?;
            link(&left, op, &right)?;
            left = right;
            compared = true;
        }
        Ok(compared)
    }

    fn list(&mut self) -> Result<Vec<Fraction>> {
        let mut list = vec![self.fraction()?];
        while self.eat(",") {
            list.push(self.fraction()?);
        }
        Ok(list)
    }

    // A slash denotes an exact rational. Delay scaling until the next
    // comparison or explicit rounding operation.
    fn fraction(&mut self) -> Result<Fraction> {
        let mut x = self.factor()?;
        let mut d = self.denominator()?;
        while matches!(self.peek(), "+" | "-") {
            let minus = self.take()? == "-";
            let term = self.factor()?;
            let term = if minus { -term } else { term };
            let scale = self.denominator()?;
            x = x * scale.clone() + term * d.clone();
            d *= scale;
        }
        Ok((x, d))
    }

    fn denominator(&mut self) -> Result<Int> {
        if !self.eat("/") {
            return Ok(Int::from(1));
        }
        let d = self.integer()?;
        if d == Int::ZERO {
            return Err(invalid("zero divisor"));
        }
        Ok(d)
    }

    fn expr(&mut self) -> Result<Affine> {
        let mut x = self.factor()?;
        while matches!(self.peek(), "+" | "-") {
            let op = self.take()?;
            let y = self.factor()?;
            x = if op == "+" { x + y } else { x - y };
        }
        Ok(x)
    }

    fn integer(&mut self) -> Result<Int> {
        self.take()?.parse().map_err(|_| invalid("expected integer constant"))
    }

    fn number(&mut self) -> Result<Int> {
        let n = self.integer()?;
        if !self.eat("^") {
            return Ok(n);
        }
        let power = u32::try_from(self.integer()?).map_err(|_| invalid("invalid exponent"))?;
        if n.bits().saturating_mul(u64::from(power)) > 1_048_576 {
            return Err(crate::Error::Limit(LimitReason::ConstantSize));
        }
        Ok(n.pow(power))
    }

    // A leading coefficient scales the entire following factor, including
    // its remainder. A trailing integer coefficient precedes floor division.
    fn factor(&mut self) -> Result<Affine> {
        let negative = self.eat("-");
        let mut x = if self.peek().starts_with(|c: char| c.is_ascii_digit()) {
            let n = self.number()?;
            let n = if negative { -n } else { n };
            if self.eat("*") || valid_name(self.peek()) {
                self.descend(Self::factor)? * n
            } else {
                Affine::constant(n)
            }
        } else if negative {
            return Ok(-self.descend(Self::factor)?);
        } else {
            self.primary()?
        };
        if self.eat("%") || self.eat("mod") {
            let d = self.integer()?;
            return Ok(self.definitions.divide(x, d)?.1);
        }
        while self.eat("*") {
            let minus = self.eat("-");
            let k = self.integer()?;
            x = x * if minus { -k } else { k };
        }
        if self.eat("//") {
            let d = self.integer()?;
            return Ok(self.definitions.divide(x, d)?.0);
        }
        Ok(x)
    }

    fn rounded(&mut self, op: &str) -> Result<Affine> {
        if op != "[" {
            self.expect("(")?;
        }
        let (value, mut denominator) = self.fraction()?;
        if op.ends_with('d') {
            self.expect(",")?;
            denominator *= self.integer()?;
        }
        self.expect(if op == "[" { "]" } else { ")" })?;
        if op.starts_with('c') {
            Ok(-self.definitions.divide(-value, denominator)?.0)
        } else {
            Ok(self.definitions.divide(value, denominator)?.0)
        }
    }

    fn minmax(&mut self, op: &str) -> Result<Affine> {
        self.expect("(")?;
        let mut value = self.expr()?;
        while self.eat(",") {
            let rhs = self.expr()?;
            value = if op == "min" {
                self.definitions.minimum(value, rhs)
            } else {
                -self.definitions.minimum(-value, -rhs)
            };
        }
        self.expect(")")?;
        Ok(value)
    }

    fn primary(&mut self) -> Result<Affine> {
        match self.take()? {
            "(" => {
                let value = self.descend(Self::expr)?;
                self.expect(")")?;
                Ok(value)
            }
            op @ ("floor" | "ceil" | "floord" | "ceild" | "[") => self.descend(|p| p.rounded(op)),
            op @ ("min" | "max") => self.descend(|p| p.minmax(op)),
            token if valid_name(token) => {
                if let Some(value) = self.locals.get(token) {
                    return Ok(value.clone());
                }
                let value = if self.parameters.contains(token) {
                    named(token)
                } else if self.in_guard {
                    return Err(invalid(format!("unknown variable {token}")));
                } else {
                    self.definitions.fresh()
                };
                self.locals.insert(token, value.clone());
                Ok(value)
            }
            token => Err(invalid(format!("bad expression at {token}"))),
        }
    }
}

/// Every element of `left` compares with every element of `right`.
fn compare_lists(left: &[Fraction], op: &str, right: &[Fraction]) -> Result<Vec<Atom>> {
    crate::runtime::expansion(left.len().saturating_mul(right.len()))?;
    Ok(left.iter().flat_map(|x| right.iter().map(move |y| compare(x, op, y))).collect())
}

fn list_order(left: &[Fraction], op: &str, right: &[Fraction]) -> Result<Formula> {
    if left.len() != right.len() {
        return Err(invalid("unequal list arities"));
    }
    let n = left.len();
    // Strict alternatives have lengths 1 through n. A weak order also
    // accepts a final conjunction of n equalities.
    let inclusive = op.ends_with('=');
    let strict = n.saturating_mul(n + 1) / 2;
    crate::runtime::expansion(strict.saturating_add(if inclusive { n } else { 0 }))?;
    let mut prefix = Vec::new();
    let mut result = Formula::default();
    for (x, y) in left.iter().zip(right) {
        result.append(Formula::all(prefix.iter().cloned().chain([compare(x, &op[..1], y)])));
        prefix.push(compare(x, "=", y));
    }
    if inclusive {
        result.append(Formula::all(prefix));
    }
    Ok(result)
}

fn compare(x: &Fraction, op: &str, y: &Fraction) -> Atom {
    let a = x.0.clone() * y.1.clone();
    let b = y.0.clone() * x.1.clone();
    match op {
        "<" => Atom::ge(b - a - Affine::constant(1)),
        "<=" => Atom::ge(b - a),
        ">" => Atom::ge(a - b - Affine::constant(1)),
        ">=" => Atom::ge(a - b),
        "!=" => Atom::ne(a - b),
        _ => Atom::eq(a - b),
    }
}

fn tuple_text(s: &Space, side: Side, name: impl Fn(Var) -> String) -> String {
    let mut out = String::new();
    s.write(&mut out, &mut |out, i| out.write_str(&name(side.var(i)))).unwrap();
    out
}

fn header(pretty: bool, params: &[String]) -> (String, String) {
    let longest = params.iter().map(|s| s.len() - s.trim_start_matches('_').len()).max();
    let prefix = if pretty && !params.iter().any(|name| pretty::reserved(name)) {
        String::new()
    } else {
        "_".repeat(longest.unwrap_or(0) + 1)
    };
    let out = if pretty && params.is_empty() {
        "{ ".to_owned()
    } else {
        format!("[{}] -> {{ ", params.join(if pretty { ", " } else { "," }))
    };
    (prefix, out)
}

// Choose hygienic coordinate names even when a parameter resembles one.
fn render<K: Key>(pretty: bool, pieces: &BTreeMap<K, Formula>, declared: &[Name]) -> String {
    let params: Vec<_> = declared.iter().map(Name::to_string).collect();
    let (prefix, mut out) = header(pretty, &params);
    let mut separator = "";
    let name = |x| {
        if pretty { pretty::variable(x, &prefix) } else { variable_text(x, &prefix, "a") }
    };
    for (key, f) in pieces {
        let (a, b) = key.sides();
        let mut head = tuple_text(a, Side::Input, name);
        if let Some(b) = b {
            write!(head, " -> {}", tuple_text(b, Side::Output, name)).unwrap();
        }
        if f.clauses().is_empty() {
            write!(out, "{separator}{head} : false").unwrap();
            separator = "; ";
        }
        for row in f.clauses() {
            out.push_str(separator);
            separator = "; ";
            out.push_str(&head);
            if !row.is_empty() {
                out.push_str(" : ");
                if pretty {
                    pretty::guard(&mut out, row, name);
                } else {
                    render_guard(&mut out, row, name);
                }
            } else if head.is_empty() {
                out.push_str(": true");
            }
        }
    }
    out.push_str(" }");
    out
}

/// ISL text. Parsing it gives an equal set or relation.
impl<K: Key> std::fmt::Display for Union<K> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&render(f.alternate(), &self.0, &self.1))
    }
}

fn render_guard(out: &mut String, row: &[Atom], name: impl Fn(Var) -> String + Copy) {
    let locals = locals(row);
    if !locals.is_empty() {
        let names: Vec<_> = locals.iter().copied().map(name).collect();
        write!(out, "exists ({} : ", names.join(",")).unwrap();
    }
    for (i, Atom(expr, test)) in row.iter().enumerate() {
        if i != 0 {
            out.push_str(" and ");
        }
        if let Test::Divisible(d, _) = test {
            out.push('(');
            render_affine(out, expr, name);
            write!(out, ") mod {d}").unwrap();
        } else {
            render_affine(out, expr, name);
        }
        write!(out, " {} 0", operator(test)).unwrap();
    }
    if !locals.is_empty() {
        out.push(')');
    }
}

/// How the tested expression, or its residue, compares with zero.
fn operator(test: &Test) -> &'static str {
    match test {
        Test::Nonnegative => ">=",
        Test::Equal | Test::Divisible(_, true) => "=",
        Test::Unequal | Test::Divisible(_, false) => "!=",
    }
}

fn variable_text(x: Var, prefix: &str, axis: &str) -> String {
    match x {
        Var::Input(i) => format!("{prefix}{axis}{i}"),
        Var::Output(i) => format!("{prefix}b{i}"),
        Var::Local(i) => format!("{prefix}q{i}"),
        Var::Temporary(i) => format!("{prefix}t{i}"),
        Var::Parameter(name) => name.to_string(),
    }
}

fn render_affine(out: &mut String, expr: &Affine, name: impl Fn(Var) -> String) {
    write!(out, "{}", expr.intercept()).unwrap();
    for (x, c) in expr.iter() {
        write!(out, "{c:+}*{}", name(x)).unwrap();
    }
}
