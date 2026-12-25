//! Read a small ISL-style grammar. All tuple-local variables are existential
//! until projected out. Parameters keep their names across relation operations.
mod lexer;
mod printer;
mod rational;
pub use rational::RationalSet;
mod tuple;
use crate::algebra::{Definitions, Side, Space};
use crate::solver::{Atom, Formula};
use crate::{Affine, Cap, Error, Int, Key, Name, Relation, Result, Set, Union, invalid};
use lexer::is_name;
pub(crate) use lexer::{Tokens, definition, spelling, tokens};
use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};
use std::str::FromStr;

impl FromStr for Set {
    type Err = Error;
    fn from_str(text: &str) -> Result<Self> {
        Self::parse_tokens(tokens(text, 0..text.len())?)
    }
}

impl FromStr for Relation {
    type Err = Error;
    fn from_str(text: &str) -> Result<Self> {
        Self::parse_tokens(tokens(text, 0..text.len())?)
    }
}

impl Set {
    pub(crate) fn parse_tokens(tokens: Tokens) -> Result<Self> {
        Parser::union(tokens, |p, atoms| {
            if p.peek() == ":" {
                return Ok(Space::PARAMETERS);
            }
            p.tuple(Side::Input, atoms)
        })
    }
}

impl Relation {
    pub(crate) fn parse_tokens(tokens: Tokens) -> Result<Self> {
        Parser::union(tokens, |p, atoms| {
            let source = p.tuple(Side::Input, atoms)?;
            p.expect("->")?;
            Ok((source, p.tuple(Side::Output, atoms)?))
        })
    }
}

/// Check that the words are one parameter list, such as `[N, M = 3]`.
pub(crate) fn check_parameters(tokens: Tokens) -> Result<()> {
    Parser::run(tokens, |p| {
        p.parameter_list()?;
        p.finish()
    })
}

const COMPARISONS: [&str; 11] = ["<", "<=", ">", ">=", "=", "==", "!=", "<<", ">>", "<<=", ">>="];

/// Whether a word occurs only in conditions, never in arithmetic.
fn conditional(word: &str) -> bool {
    COMPARISONS.contains(&word)
        || matches!(word, "true" | "false" | "exists" | "Exists" | "not" | "!")
}

/// A declared parameter.
fn named(token: &str) -> Affine {
    Affine::parameter(Name::text(token))
}

type Fraction = (Affine, Int);

#[derive(Default)]
struct Parser<'a> {
    tokens: Tokens<'a>,
    /// The next word, and the word that an error refers to.
    next: usize,
    at: usize,
    /// The declared parameters, and their names in name order.
    parameters: BTreeSet<Cow<'a, str>>,
    names: Vec<Name>,
    definitions: Definitions,
    locals: BTreeMap<Cow<'a, str>, Affine>,
    in_guard: bool,
    assumptions: Vec<Atom>,
    expression_depth: usize,
}

impl<'a> Parser<'a> {
    /// Parse `tokens`, and give every syntax error its position.
    fn run<T>(tokens: Tokens<'a>, parse: impl FnOnce(&mut Self) -> Result<T>) -> Result<T> {
        let mut parser = Self { tokens, ..Self::default() };
        parse(&mut parser).map_err(|error| match error {
            Error::Invalid(message) => parser.tokens.error(parser.at, message),
            error => error,
        })
    }

    fn header(&mut self) -> Result<()> {
        if self.peek() == "[" {
            self.parameter_list()?;
            self.expect("->")?;
        }
        Ok(())
    }

    fn parameter_list(&mut self) -> Result<()> {
        self.expect("[")?;
        if self.eat("]") {
            return Ok(());
        }
        loop {
            let name = self.name()?;
            if !self.parameters.insert(name.clone()) {
                return Err(invalid(format!("duplicate parameter {name}")));
            }
            self.names.push(Name::text(&name));
            if self.eat("=") {
                self.parameter_value(&name)?;
            }
            if !self.eat(",") {
                break;
            }
        }
        self.names.sort_unstable();
        self.expect("]")
    }

    /// The words that are left.
    fn rest(&self) -> &[&'a str] {
        &self.tokens.words()[self.next..]
    }
    fn peek(&self) -> &'a str {
        self.rest().first().copied().unwrap_or("")
    }
    fn take(&mut self) -> Result<&'a str> {
        self.at = self.next;
        let word = self.rest().first().copied();
        let word = word.ok_or_else(|| invalid("unexpected end of input"))?;
        self.next += 1;
        Ok(word)
    }
    fn eat(&mut self, s: &str) -> bool {
        self.peek() == s && self.take().is_ok()
    }
    /// An error at the next word.
    fn unexpected(&mut self, wanted: &str) -> Error {
        self.at = self.next;
        match self.peek() {
            "" => invalid(format!("expected {wanted}, found the end of the input")),
            word => invalid(format!("expected {wanted}, found '{word}'")),
        }
    }
    fn expect(&mut self, s: &str) -> Result<()> {
        if !self.eat(s) {
            return Err(self.unexpected(s));
        }
        Ok(())
    }
    fn finish(&mut self) -> Result<()> {
        if self.rest().is_empty() { Ok(()) } else { Err(self.unexpected("the end of the input")) }
    }
    fn name(&mut self) -> Result<Cow<'a, str>> {
        if !is_name(self.peek()) {
            return Err(self.unexpected("a name"));
        }
        spelling(self.take()?)
    }

    // Guard all recursive grammar edges, including chains without brackets
    // such as "not not ..." and "1 * 1 * ...". Tuple depth is independent.
    fn descend<T>(&mut self, parse: impl FnOnce(&mut Self) -> Result<T>) -> Result<T> {
        Definitions::check_nesting(self.expression_depth + 1)?;
        self.expression_depth += 1;
        let result = parse(self);
        self.expression_depth -= 1;
        result
    }

    /// Parse the pieces between braces, and the parameters before them.
    fn body(&mut self, mut piece: impl FnMut(&mut Self, Vec<Atom>) -> Result<()>) -> Result<()> {
        self.header()?;
        self.expect("{")?;
        if matches!(self.rest(), ["Sym", "=", ..]) {
            self.take()?;
            self.take()?;
            self.parameter_list()?;
        }
        while self.peek() != "}" {
            self.locals.clear();
            self.in_guard = false;
            let atoms = self.assumptions.clone();
            piece(self, atoms)?;
            if !self.eat(";") {
                break;
            }
        }
        self.expect("}")?;
        self.finish()
    }

    fn has_guard(&mut self) -> bool {
        self.in_guard = true;
        self.eat(":") && !matches!(self.peek(), "}" | ";")
    }

    /// Parse a set or a relation. `head` reads what comes before the guard.
    fn union<K: Key>(
        tokens: Tokens<'a>,
        head: impl Fn(&mut Self, &mut Vec<Atom>) -> Result<K>,
    ) -> Result<Union<K>> {
        Self::run(tokens, |p| {
            let mut pieces = BTreeMap::<K, Formula>::new();
            p.body(|p, mut atoms| {
                let key = head(p, &mut atoms)?;
                let guard = if p.has_guard() { p.guard()? } else { Formula::all([]) };
                let piece = p.definitions.finish(&p.names, atoms, guard)?;
                pieces.entry(key).or_default().append(piece);
                Ok(())
            })?;
            Ok(Union(pieces, std::mem::take(&mut p.names)))
        })
    }

    /// The alternatives of a guard. `all` joins the terms of one alternative.
    fn alternatives<T>(
        &mut self,
        term: impl Fn(&mut Self) -> Result<T>,
        all: impl Fn(Vec<T>) -> Result<T>,
    ) -> Result<Vec<T>> {
        let mut alternatives = Vec::new();
        loop {
            let mut terms = vec![term(self)?];
            while self.eat("and") || self.eat("&&") || self.eat("&") {
                terms.push(term(self)?);
            }
            alternatives.push(all(terms)?);
            if !(self.eat("or") || self.eat("||")) {
                return Ok(alternatives);
            }
        }
    }

    fn guard(&mut self) -> Result<Formula> {
        let mut result = Formula::default();
        let all = |terms: Vec<_>| Definitions::conjunction(terms.into_iter().map(Ok));
        for clause in self.alternatives(Self::condition, all)? {
            result.append(clause);
        }
        if self.eat("implies") {
            let mut complement = Formula::all([]).minus(&result)?;
            complement.append(self.descend(Self::guard)?);
            return Ok(complement);
        }
        Ok(result)
    }

    // Arithmetic parentheses and Boolean groups share an opening token.
    fn group(&self) -> bool {
        let mut depth = 0;
        for word in self.rest() {
            match *word {
                "(" => depth += 1,
                ")" if depth == 1 => break,
                ")" => depth -= 1,
                word if conditional(word) => return true,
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
            if self.parameters.contains(&name) || self.locals.contains_key(&name) {
                return Err(invalid(format!("duplicate existential {name}")));
            }
            let value = self.definitions.fresh();
            self.locals.insert(name.clone(), value.clone());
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
        let (mut orders, mut atoms) = (Vec::new(), Vec::new());
        let compared = self.chain(&COMPARISONS, |left, op, right| {
            if op.starts_with("<<") || op.starts_with(">>") {
                orders.push(list_order(left, op, right)?);
            } else {
                atoms.extend(compare_lists(left, op, right)?);
            }
            Ok(())
        })?;
        if !compared {
            return Err(self.unexpected("a comparison"));
        }
        let atoms = Formula::all(atoms);
        if orders.is_empty() {
            return Ok(atoms);
        }
        Ok(Definitions::conjunction(orders.into_iter().chain([atoms]).map(Ok))?.ordered())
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
            return Err(Error::cap(Cap::ConstantSize));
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
            if self.eat("*") || is_name(self.peek()) {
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
            token if is_name(token) => {
                let name = spelling(token)?;
                if let Some(value) = self.locals.get(&name) {
                    return Ok(value.clone());
                }
                let value = if self.parameters.contains(&name) {
                    named(&name)
                } else if self.in_guard {
                    return Err(invalid(format!("unknown variable {name}")));
                } else {
                    self.definitions.fresh()
                };
                self.locals.insert(name, value.clone());
                Ok(value)
            }
            token => Err(invalid(format!("expected an expression, found '{token}'"))),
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
