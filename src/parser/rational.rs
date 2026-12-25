//! Closed rational spaces use the same tuple and affine syntax as integer
//! sets. Keep raw halfspaces until projection so integer gcd rounding and
//! divisibility tests never change a rational facet.
use super::{
    Parser, Side, Space, compare_lists, header, lex, render_guard, tuple_text, variable_text,
};
use crate::name::Var;
use crate::solver::{Atom, Clause, Formula, check_size, lower};
use crate::{Affine, Error, Int, Matrix, Name, Polyhedron, Result, Set, Union, invalid};
use std::str::FromStr;

/// A union of closed rational polyhedra, parsed from ISL `rat:` tuples.
/// Parameters, in name order, precede tuple coordinates in each polyhedron.
#[derive(Clone, Debug)]
pub struct RationalSet {
    parameters: Vec<Name>,
    pieces: Vec<(Space, Polyhedron)>,
}

/// The columns of a polyhedron: the parameters, then the coordinates.
fn columns(parameters: &[Name], arity: usize) -> Vec<Var> {
    parameters.iter().map(|&name| Var::Parameter(name)).chain(Side::Input.vars(arity)).collect()
}

impl RationalSet {
    pub fn parameters(&self) -> &[Name] {
        &self.parameters
    }

    /// Tuple space and exact polyhedron, with nested coordinates in leaf order.
    pub fn pieces(&self) -> impl Iterator<Item = (&Space, &Polyhedron)> {
        self.pieces.iter().map(|(s, p)| (s, p))
    }

    pub fn simplify(&self) -> Result<Self> {
        let mut result = self.clone();
        for (_, poly) in &mut result.pieces {
            *poly = poly.simplify()?;
        }
        Ok(result)
    }

    fn facets(&self, space: &Space, poly: &Polyhedron) -> Clause {
        let names = columns(&self.parameters, space.arity());
        let facet = |row: &Vec<Int>| Atom::ge(Affine::from_row(row, names.iter().copied()));
        poly.rows().iter().map(facet).collect()
    }

    /// Restrict all coordinates, including the parameters, to integers.
    pub fn integer_points(&self) -> Set {
        let mut pieces = std::collections::BTreeMap::<_, Formula>::new();
        for (space, poly) in &self.pieces {
            let f = Formula::all(self.facets(space, poly));
            pieces.entry(space.clone()).or_default().append(f);
        }
        Union(pieces, self.parameters.clone())
    }
}

/// ISL text. Parsing it gives the same polyhedra.
impl std::fmt::Display for RationalSet {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let parameters: Vec<_> = self.parameters.iter().map(Name::to_string).collect();
        let (prefix, mut out) = header(false, &parameters);
        let name = |x| variable_text(x, &prefix, "");
        for (i, (space, poly)) in self.pieces.iter().enumerate() {
            out.push_str(if i == 0 { "rat: " } else { "; rat: " });
            out.push_str(&tuple_text(space, Side::Input, name));
            out.push_str(" : ");
            render_guard(&mut out, &self.facets(space, poly), name);
        }
        out.push_str(" }");
        f.write_str(&out)
    }
}

impl FromStr for RationalSet {
    type Err = Error;
    fn from_str(text: &str) -> Result<Self> {
        let mut pieces = vec![];
        let parameters = Parser::new(lex(text)?)?.body(|p, mut atoms| {
            p.expect("rat")?;
            p.expect(":")?;
            let space = p.tuple_with(Side::Input, 0, 0, &mut atoms, |p, x, atoms| {
                let lo = p.lower_bound(x)?;
                atoms.extend(p.bounds(x, lo)?);
                Ok(())
            })?;
            let guards = if p.has_guard() { p.rational_guard()? } else { vec![vec![]] };
            if p.definitions.constrained() {
                return Err(Error::Unsupported("nonlinear rational coordinate"));
            }
            for mut guard in guards {
                guard.extend_from_slice(&atoms);
                pieces.push((space.clone(), p.polyhedron(&guard, space.arity())?));
            }
            p.definitions = super::Definitions::default();
            Ok(())
        })?;
        Ok(Self { parameters, pieces })
    }
}

impl Parser<'_> {
    fn polyhedron(&self, row: &Clause, arity: usize) -> Result<Polyhedron> {
        let mut names = columns(&self.names, arity);
        let dim = names.len();
        names.extend((0..self.definitions.len()).map(super::Definitions::temporary));
        let poly = lower(row, &names)?.pop().unwrap();
        if dim == names.len() {
            return Ok(poly);
        }
        // Eliminate tuple aliases simultaneously over the rationals.
        let mut projection = Matrix::zeros(dim, names.len() + 1);
        for i in 0..dim {
            projection[i][i] = Int::from(1);
        }
        poly.image(&projection)
    }

    fn rational_guard(&mut self) -> Result<Vec<Clause>> {
        let mut union = vec![];
        loop {
            let mut pieces = self.rational_term()?;
            while self.eat("and") || self.eat("&&") {
                let rhs = self.rational_term()?;
                check_size(pieces.len(), rhs.len())?;
                crate::solver::charge_product(&pieces, &rhs)?;
                pieces = pieces
                    .into_iter()
                    .flat_map(|l| rhs.iter().map(move |r| l.iter().chain(r).cloned().collect()))
                    .collect();
            }
            union.extend(pieces);
            if !(self.eat("or") || self.eat("||")) {
                return Ok(union);
            }
        }
    }

    fn rational_term(&mut self) -> Result<Vec<Clause>> {
        if self.peek() == "(" && self.group() {
            self.take()?;
            let f = self.descend(Self::rational_guard)?;
            self.expect(")")?;
            return Ok(f);
        }
        if self.peek().eq_ignore_ascii_case("false") || self.peek().eq_ignore_ascii_case("true") {
            let empty = self.take()?.eq_ignore_ascii_case("false");
            return Ok(vec![vec![Atom::ge(Affine::constant(-i32::from(empty)))]]);
        }
        let mut row = vec![];
        let compared = self.chain(&["<=", ">=", "=", "=="], |left, op, right| {
            row.extend(compare_lists(left, op, right)?);
            Ok(())
        })?;
        if !compared {
            return Err(invalid("expected closed rational comparison"));
        }
        Ok(vec![row])
    }
}
