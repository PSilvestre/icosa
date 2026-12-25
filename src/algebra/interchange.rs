//! Sparse integer interchange. Solver variables never cross this boundary.
use super::{Key, Pieces, Side, Space, Union, ordered_params};
use crate::name::Var;
use crate::solver::{Atom, Clause, Formula, locals, witnesses};
use crate::{Affine, Int, Name, Result, Test, invalid};
use num_traits::Signed;
use std::collections::BTreeMap;

/// Zero-based column. Set coordinates use `Input`. Parameters follow name order.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub enum Dim {
    Param(usize),
    Input(usize),
    Output(usize),
    Local(usize),
}

/// The column of a parameter in a sorted parameter list.
fn param_column(params: &[Name], name: Name) -> usize {
    params.binary_search(&name).expect("a parameter of a formula is declared")
}

/// Constant plus a sparse sum of integer multiples. Repeated columns add.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct LinearForm {
    pub constant: Int,
    pub terms: Vec<(Dim, Int)>,
}

/// One conjunction. Local i is an existential integer, optionally defined
/// as floor(numerator / positive divisor) using only earlier locals.
/// All constraints apply, even when a local has a known definition.
/// An empty conjunction covers the space. A space with no pieces is empty.
///
/// This map sends each integer to its block of four, including negative inputs.
///
/// ```
/// use icosa::{BasicPiece, Dim::*, LinearForm, Relation, Space, Test};
///
/// let numerator = LinearForm { constant: 0.into(), terms: vec![(Input(0), 1.into())] };
/// let difference = LinearForm {
///     constant: 0.into(),
///     terms: vec![(Output(0), 1.into()), (Local(0), (-1).into())],
/// };
/// let piece = BasicPiece {
///     locals: vec![Some((numerator, 4.into()))],
///     constraints: vec![(difference, Test::Equal)],
/// };
/// let key = (Space::tuple("A", 1)?, Space::tuple("Block", 1)?);
/// let map = Relation::from_basic_spaces(&[], [(&key, [piece])])?;
/// let copy = Relation::from_basic_spaces(map.parameters(), map.basic_spaces())?;
/// assert!(copy.is_equal(&map)?);
/// # Ok::<(), icosa::Error>(())
/// ```
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct BasicPiece {
    pub locals: Vec<Option<(LinearForm, Int)>>,
    pub constraints: Vec<(LinearForm, Test)>,
}

mod matrices;
pub use matrices::{ConstraintMatrices, MatrixLimits, SparseConstraintMatrices};

/// A borrowed conjunction. Only local definitions need owned storage.
/// Walking constraints of a piece without locals allocates nothing.
pub struct BasicView<'a> {
    params: &'a [Name],
    row: &'a Clause,
    columns: BTreeMap<Var, usize>,
    locals: Vec<Option<(LinearForm, Int)>>,
}

impl<'a> BasicView<'a> {
    fn new(row: &'a Clause, params: &'a [Name]) -> Self {
        let unknown = locals(row);
        let locals = Vec::with_capacity(unknown.len());
        let mut view = Self { params, row, columns: BTreeMap::new(), locals };
        for (x, def) in witnesses(row, unknown) {
            let floor = def.map(|(num, d)| (view.form(&num), d));
            view.columns.insert(x, view.locals.len());
            view.locals.push(floor);
        }
        view
    }

    fn terms<'b>(&'b self, expr: &'b Affine) -> impl ExactSizeIterator<Item = (Dim, &'b Int)> {
        expr.iter().map(move |(x, k)| {
            let dim = match x {
                Var::Input(i) => Dim::Input(usize::from(i)),
                Var::Output(i) => Dim::Output(usize::from(i)),
                Var::Local(_) => Dim::Local(self.columns[&x]),
                Var::Parameter(name) => Dim::Param(param_column(self.params, name)),
                Var::Temporary(_) => unreachable!("temporary escaped projection"),
            };
            (dim, k)
        })
    }

    /// Optional floor definitions in dependency order. All guards still apply.
    pub fn locals(&self) -> &[Option<(LinearForm, Int)>] {
        &self.locals
    }

    /// Test, constant and sparse (column, coefficient) terms.
    pub fn constraints(
        &self,
    ) -> impl ExactSizeIterator<Item = (&Test, &Int, impl ExactSizeIterator<Item = (Dim, &Int)>)>
    {
        self.row.iter().map(move |Atom(f, t)| (t, f.intercept(), self.terms(f)))
    }

    fn form(&self, x: &Affine) -> LinearForm {
        let terms = self.terms(x).map(|(dim, k)| (dim, k.clone())).collect();
        LinearForm { constant: x.intercept().clone(), terms }
    }

    pub fn into_piece(self) -> BasicPiece {
        let constraints = self.row.iter().map(|Atom(x, t)| (self.form(x), t.clone())).collect();
        BasicPiece { locals: self.locals, constraints }
    }
}

/// Append `pieces` to `f`. Parameter columns index `params`, in the order of the caller.
fn append(
    f: &mut Formula,
    params: &[Name],
    (inputs, outputs): (usize, usize),
    pieces: impl IntoIterator<Item = BasicPiece>,
) -> Result<()> {
    let local = |i: usize| u32::try_from(i).map(Var::Local).map_err(|_| invalid("too many locals"));
    let lower = |form: LinearForm, count: usize| {
        let mut terms = Vec::with_capacity(form.terms.len());
        for (dim, k) in form.terms {
            let x = match dim {
                Dim::Param(i) if i < params.len() => Var::Parameter(params[i]),
                Dim::Input(i) if i < inputs => Side::Input.var(i),
                Dim::Output(i) if i < outputs => Side::Output.var(i),
                Dim::Local(i) if i < count => local(i)?,
                _ => return Err(invalid("column outside basic piece")),
            };
            terms.push((x, k));
        }
        Ok(Affine::from_coefficients(form.constant, terms))
    };
    for piece in pieces {
        let count = piece.locals.len();
        let mut row = Vec::with_capacity(piece.constraints.len());
        for (i, def) in piece.locals.into_iter().enumerate() {
            if let Some((num, d)) = def {
                if !d.is_positive() {
                    return Err(invalid("floor divisor must be positive"));
                }
                let r = lower(num, i)? - Affine::variable(local(i)?) * d.clone();
                row.extend(Atom::remainder_bounds(r, d));
            }
        }
        for (form, test) in piece.constraints {
            if matches!(&test, Test::Divisible(d, _) if !d.is_positive()) {
                return Err(invalid("modulus must be positive"));
            }
            row.push(Atom(lower(form, count)?, test));
        }
        f.push_clause(row);
    }
    Ok(())
}

/// A pair of spaces needs a tuple on both sides. A set may use the parameter space.
fn check_endpoints(key: &impl Key) -> Result<()> {
    if let (input, Some(output)) = key.sides()
        && (input == &Space::PARAMETERS || output == &Space::PARAMETERS)
    {
        return Err(invalid("expected tuple at relation endpoint"));
    }
    Ok(())
}

impl<K: Key> Union<K> {
    /// Walk the tuple spaces, or pairs of them, and their borrowed pieces. Empty spaces yield
    /// zero pieces.
    pub fn basic_views(
        &self,
    ) -> impl ExactSizeIterator<Item = (&K, impl ExactSizeIterator<Item = BasicView<'_>>)> {
        self.0
            .iter()
            .map(|(key, f)| (key, f.clauses().iter().map(|row| BasicView::new(row, &self.1))))
    }

    /// Like [`Self::basic_views`], materializing each piece on demand.
    pub fn basic_spaces(
        &self,
    ) -> impl ExactSizeIterator<Item = (&K, impl ExactSizeIterator<Item = BasicPiece>)> {
        self.basic_views().map(|(key, views)| (key, views.map(BasicView::into_piece)))
    }

    /// Materialize the sparse interchange under the active request. The keys
    /// preserve declared spaces even when they have no conjunctions.
    pub fn basic_snapshot(&self) -> Result<Vec<(&K, Vec<BasicPiece>)>> {
        let mut storage = crate::runtime::Workspace::for_model(0)?;
        storage.include::<(&K, Vec<BasicPiece>)>(self.0.len())?;
        self.0
            .iter()
            .map(|(key, f)| {
                crate::runtime::region()?;
                storage.include::<BasicPiece>(f.clauses().len())?;
                let mut out = Vec::with_capacity(f.clauses().len());
                for row in f.clauses() {
                    storage.include::<(LinearForm, Test)>(row.len())?;
                    for Atom(form, _) in row {
                        let terms = form.terms().len();
                        crate::runtime::charge_many(crate::Work::Traversal, 1 + terms)?;
                        // A term can also occur in the defining bound of a local.
                        storage.include::<(Dim, Int)>(terms.saturating_mul(2))?;
                    }
                    out.push(BasicView::new(row, &self.1).into_piece());
                }
                Ok((key, out))
            })
            .collect()
    }

    /// Union basic pieces over tuple spaces or pairs of them. Parameter columns index `params`.
    /// The parameter space is not an endpoint of a pair.
    pub fn from_basic_spaces<'a>(
        params: &[Name],
        spaces: impl IntoIterator<Item = (&'a K, impl IntoIterator<Item = BasicPiece>)>,
    ) -> Result<Self> {
        let mut out = Self(Pieces::new(), ordered_params(&[], params)?);
        for (key, pieces) in spaces {
            check_endpoints(key)?;
            append(out.0.entry(key.clone()).or_default(), params, key.arities(), pieces)?;
        }
        Ok(out)
    }

    /// Give the one declared space, or pair of spaces, the key `target` and declare exactly the
    /// parameters `names`, which must cover the present ones. Coordinates keep their
    /// left-to-right order across nested pairs. Input and output arities must each match.
    /// The formula moves, so nothing is copied.
    ///
    /// ```
    /// use icosa::{Name, Set, Space};
    /// let points: Set = "{ [i] : 0 <= i < 4 }".parse()?;
    /// let named = points.rebind(Space::tuple("A", 1)?, &["N".into()])?;
    /// assert!(named.is_equal(&"{ A[i] : 0 <= i < 4 }".parse()?)?);
    /// assert_eq!(named.parameters(), [Name::from("N")]);
    /// # Ok::<(), icosa::Error>(())
    /// ```
    pub fn rebind(mut self, target: K, names: &[Name]) -> Result<Self> {
        let Some((key, f)) = self.0.pop_first().filter(|_| self.0.is_empty()) else {
            return Err(invalid("rebinding requires exactly one declared space"));
        };
        check_endpoints(&target)?;
        if key.arities() != target.arities() {
            return Err(invalid("tuple arity mismatch"));
        }
        self.0.insert(target, f);
        self.1 = ordered_params(&self.1, names)?;
        Ok(self)
    }
}
