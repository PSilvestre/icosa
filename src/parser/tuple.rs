//! ISL tuple spaces, closed ranges and piecewise coordinate definitions.
use super::{Parser, conditional, is_name, lexer, named, spelling};
use crate::algebra::{Side, Space, check_depth};
use crate::solver::{Atom, Formula};
use crate::{Affine, Name, Result, invalid};

impl Parser<'_> {
    pub(super) fn tuple(&mut self, side: Side, atoms: &mut Vec<Atom>) -> Result<Space> {
        self.tuple_with(side, 0, 0, atoms, Self::integer_coordinate)
    }

    // A fresh tuple name denotes the coordinate itself. Keep equality
    // constraints for parameters, repeated names and earlier expressions.
    fn bind_coordinate(&mut self, value: &Affine, atoms: &mut Vec<Atom>) -> Result<()> {
        let name = self.name()?;
        if self.parameters.contains(&name) {
            atoms.push(Atom::eq(value.clone() - named(&name)));
        } else if let Some(previous) = self.locals.get_mut(&name) {
            // Prefer the first slot in solver order, just like a unit pivot.
            if value < previous {
                let other = std::mem::replace(previous, value.clone());
                atoms.push(Atom::eq(other - value.clone()));
            } else {
                atoms.push(Atom::eq(value.clone() - previous.clone()));
            }
        } else {
            self.locals.insert(name, value.clone());
        }
        Ok(())
    }

    fn integer_coordinate(&mut self, value: &Affine, atoms: &mut Vec<Atom>) -> Result<()> {
        if matches!(self.rest(), [name, "," | "]", ..] if is_name(name)) {
            return self.bind_coordinate(value, atoms);
        }
        let f = self.coordinate(value)?;
        if let [row] = f.clauses() {
            atoms.extend_from_slice(row);
        } else {
            self.definitions.require(f);
        }
        Ok(())
    }

    // The bracket that follows makes any word that looks like a name one, also a keyword.
    fn tuple_name(&mut self) -> Result<Name> {
        match self.peek() {
            "[" => Ok(Name::ANONYMOUS),
            word if is_name(word) || lexer::identifier(word) => {
                Ok(Name::text(&spelling(self.take()?)?))
            }
            _ => Err(self.unexpected("a tuple")),
        }
    }

    pub(super) fn tuple_with(
        &mut self,
        side: Side,
        offset: usize,
        depth: usize,
        atoms: &mut Vec<Atom>,
        coordinate: fn(&mut Self, &Affine, &mut Vec<Atom>) -> Result<()>,
    ) -> Result<Space> {
        check_depth(depth)?;
        let name = self.tuple_name()?;
        self.expect("[")?;
        if self.ahead(0, |word| word == "->") {
            let a = self.tuple_with(side, offset, depth + 1, atoms, coordinate)?;
            self.expect("->")?;
            let b = self.tuple_with(side, offset + a.arity(), depth + 1, atoms, coordinate)?;
            self.expect("]")?;
            return Ok(Space::pair(name, a, b)?);
        }
        let mut n = 0;
        if !self.eat("]") {
            for i in offset.. {
                if i >= usize::from(u16::MAX) {
                    return Err(invalid("tuple arity overflow"));
                }
                let value = Affine::variable(side.var(i));
                if matches!(self.rest(), [name, "=", ..] if is_name(name)) {
                    // Guard overlap is checked after projecting the coordinate.
                    // A guard may still need the alias as an independent name.
                    if self.ahead(2, |word| matches!(word, ":" | "?" | ";")) {
                        let alias = self.primary()?;
                        atoms.push(Atom::eq(value.clone() - alias));
                    } else {
                        self.bind_coordinate(&value, atoms)?;
                    }
                    self.expect("=")?;
                }
                if !self.eat("*") {
                    coordinate(self, &value, atoms)?;
                }
                n += 1;
                if !self.eat(",") {
                    break;
                }
            }
            self.expect("]")?;
        }
        Ok(Space::tuple(name, n)?)
    }

    pub(super) fn parameter_value(&mut self, name: &str) -> Result<()> {
        let x = named(name);
        let minus = self.eat("-");
        let number = self.integer()?;
        let diff = x.clone() - Affine::constant(if minus { -number } else { number });
        if self.eat(":") {
            self.assumptions.push(Atom::ge(diff));
            if !matches!(self.peek(), "]" | ",") {
                let hi = self.integer()?;
                self.assumptions.push(Atom::ge(Affine::constant(hi) - x));
            }
        } else {
            self.assumptions.push(Atom::eq(diff));
        }
        Ok(())
    }

    // Only look inside the current coordinate. In particular, a colon
    // introducing a tuple guard after the closing bracket is unrelated.
    fn ahead(&self, skip: usize, found: impl Fn(&str) -> bool) -> bool {
        let mut depth = 0;
        for word in &self.rest()[skip..] {
            if found(word) {
                return true;
            }
            match *word {
                "(" | "[" => depth += 1,
                ")" | "]" | "," | ";" if depth == 0 => break,
                ")" | "]" => depth -= 1,
                _ => (),
            }
        }
        false
    }

    fn coordinate(&mut self, x: &Affine) -> Result<Formula> {
        let mut f = self.branch(x)?;
        while self.eat(";") {
            let other = self.branch(x)?;
            // ISL adds overlapping piecewise values. Never interpret such
            // overlap as two alternative outputs.
            let domain = |g: &Formula| g.clone().project(x.variables());
            if domain(&f)?.and(&domain(&other)?)?.sample()?.is_some() {
                return Err(crate::Error::Unsupported("overlapping coordinate guards"));
            }
            f.append(other);
        }
        Ok(f)
    }

    fn coordinate_guard(&mut self) -> Result<Formula> {
        self.in_guard = true;
        let guard = self.guard()?;
        self.in_guard = false;
        Ok(guard)
    }

    fn branch(&mut self, x: &Affine) -> Result<Formula> {
        // ISL adds overlapping coordinates. A NaN summand makes the
        // coordinate undefined everywhere its guard holds.
        if self.peek().eq_ignore_ascii_case("nan") {
            self.take()?;
            let domain = if self.eat(":") { self.coordinate_guard()? } else { Formula::all([]) };
            self.definitions.require(Formula::all([]).minus(&domain)?);
            return Ok(Formula::default());
        }
        if self.peek() == "(" && self.ahead(1, |word| word == ":") {
            self.take()?;
            let f = self.descend(|p| p.coordinate(x))?;
            self.expect(")")?;
            return Ok(f);
        }
        if self.ahead(0, |word| word == "?") {
            let condition = self.guard()?;
            self.expect("?")?;
            let yes = self.expr()?;
            self.expect(":")?;
            let no = self.expr()?;
            let mut selected = condition.and(&Formula::all([Atom::eq(x.clone() - yes)]))?;
            selected.append(Formula::all([Atom::eq(x.clone() - no)]).minus(&condition)?);
            return Ok(selected);
        }
        let lower = self.lower_bound(x)?;
        if self.peek() == ":" && self.ahead(1, conditional) {
            self.take()?;
            let value = lower.ok_or_else(|| invalid("expected guarded coordinate"))?;
            return self.coordinate_guard()?.and(&Formula::all([Atom::eq(value)]));
        }
        Ok(Formula::all(self.bounds(x, lower)?))
    }

    pub(super) fn lower_bound(&mut self, x: &Affine) -> Result<Option<Affine>> {
        if self.peek() == ":" {
            return Ok(None);
        }
        let (a, d) = self.fraction()?;
        Ok(Some(x.clone() * d - a))
    }

    pub(super) fn bounds(&mut self, x: &Affine, lower: Option<Affine>) -> Result<Vec<Atom>> {
        if !self.eat(":") {
            return Ok(vec![Atom::eq(lower.unwrap())]);
        }
        let lo = lower.map(Atom::ge);
        let hi = if matches!(self.peek(), "," | "]" | ")") {
            None
        } else {
            let (hi, d) = self.fraction()?;
            Some(Atom::ge(hi - x.clone() * d))
        };
        Ok(lo.into_iter().chain(hi).collect())
    }
}
