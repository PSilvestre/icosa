//! Integer constraints for consumers with existential columns.
use super::{Key, Union, param_column};
use crate::name::Var;
use crate::solver::{Atom, Clause, locals};
use crate::{Error, Int, LimitReason, Name, Result, Test};
use std::ops::Range;

/// Limits over all spaces in a single export, including disequality splits.
/// Cells count integer entries in both matrices, including zeros.
#[derive(Clone, Copy, Debug)]
pub struct MatrixLimits {
    pub max_pieces: usize,
    pub max_cells: usize,
}

/// One conjunction over integers. Each equation is zero and each inequality
/// is nonnegative. Both matrices have `width` columns even with zero rows.
///
/// Columns are constant, parameters in name order, input coordinates
/// (set coordinates for a set), output coordinates, then existential integers.
/// Local indices are private to each piece, including extra modular quotients.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ConstraintMatrices {
    pub width: usize,
    pub equations: Vec<Vec<Int>>,
    pub inequalities: Vec<Vec<Int>>,
}

/// Sparse counterpart of [`ConstraintMatrices`]. Column numbers are zero-based
/// and follow the same order, including the constant at column zero.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SparseConstraintMatrices {
    /// Number of columns, including zero columns and pieces with no rows.
    pub width: usize,
    entries: Vec<(usize, Int)>,
    equations: Vec<Range<usize>>,
    inequalities: Vec<Range<usize>>,
}

impl SparseConstraintMatrices {
    /// Nonzero (column, coefficient) pairs in increasing column order per equation.
    pub fn equations(&self) -> impl ExactSizeIterator<Item = &[(usize, Int)]> {
        self.rows(&self.equations)
    }

    /// Nonzero (column, coefficient) pairs in increasing column order per inequality.
    pub fn inequalities(&self) -> impl ExactSizeIterator<Item = &[(usize, Int)]> {
        self.rows(&self.inequalities)
    }

    fn rows<'a>(
        &'a self,
        rows: &'a [Range<usize>],
    ) -> impl ExactSizeIterator<Item = &'a [(usize, Int)]> {
        rows.iter().map(|r| &self.entries[r.clone()])
    }

    fn dense(&self) -> ConstraintMatrices {
        let expand = |entries: &[(usize, Int)]| {
            let mut row = vec![Int::ZERO; self.width];
            for (i, x) in entries {
                row[*i] = x.clone();
            }
            row
        };
        ConstraintMatrices {
            width: self.width,
            equations: self.equations().map(expand).collect(),
            inequalities: self.inequalities().map(expand).collect(),
        }
    }

    /// Append one row. Each column occurs at most once in `terms`.
    fn push(&mut self, equation: bool, constant: Int, terms: impl Iterator<Item = (usize, Int)>) {
        let start = self.entries.len();
        if constant != Int::ZERO {
            self.entries.push((0, constant));
        }
        self.entries.extend(terms);
        self.entries[start..].sort_unstable_by_key(|e| e.0);
        let row = start..self.entries.len();
        if equation { self.equations.push(row) } else { self.inequalities.push(row) }
    }
}

/// The columns of one clause, in the order of [`ConstraintMatrices`]. The quotients that
/// residue tests add follow the locals.
struct Columns<'a> {
    params: &'a [Name],
    locals: Vec<Var>,
    input: usize,
    output: usize,
    local: usize,
}

impl<'a> Columns<'a> {
    fn new(params: &'a [Name], (inputs, outputs): (usize, usize), clause: &[Atom]) -> Self {
        let input = 1 + params.len();
        let output = input + inputs;
        let locals = locals(clause).into_iter().collect();
        Self { params, locals, input, output, local: output + outputs }
    }

    fn first_quotient(&self) -> usize {
        self.local + self.locals.len()
    }

    fn index(&self, x: Var) -> usize {
        match x {
            Var::Parameter(name) => 1 + param_column(self.params, name),
            Var::Input(i) => self.input + usize::from(i),
            Var::Output(i) => self.output + usize::from(i),
            Var::Local(_) => self.local + self.locals.binary_search(&x).unwrap(),
            Var::Temporary(_) => unreachable!("temporary escaped projection"),
        }
    }
}

impl MatrixLimits {
    fn charge(&mut self, count: usize, width: usize, rows: usize) -> Result<()> {
        self.max_pieces =
            self.max_pieces.checked_sub(count).ok_or(Error::Limit(LimitReason::MatrixPieces))?;
        self.max_cells = width
            .checked_mul(rows)
            .and_then(|n| n.checked_mul(count))
            .filter(|&n| n <= isize::MAX as usize / size_of::<Int>())
            .and_then(|n| self.max_cells.checked_sub(n))
            .ok_or(Error::Limit(LimitReason::MatrixCells))?;
        Ok(())
    }

    fn export(
        &mut self,
        params: &[Name],
        arities: (usize, usize),
        pieces: &[Clause],
    ) -> Result<Vec<SparseConstraintMatrices>> {
        if pieces.len() > self.max_pieces {
            return Err(Error::Limit(LimitReason::MatrixPieces));
        }
        let mut out = Vec::with_capacity(pieces.len());
        for clause in pieces {
            let columns = Columns::new(params, arities, clause);
            let mut width = columns.first_quotient();
            let (mut equations, mut inequalities, mut count) = (0, 0, 1usize);
            for Atom(_, test) in clause {
                width += usize::from(matches!(test, Test::Divisible(..)));
                match test {
                    Test::Equal | Test::Divisible(_, true) => equations += 1,
                    Test::Divisible(_, false) => inequalities += 2,
                    Test::Nonnegative => inequalities += 1,
                    Test::Unequal => {
                        inequalities += 1;
                        count =
                            count.checked_mul(2).ok_or(Error::Limit(LimitReason::MatrixPieces))?;
                    }
                }
            }
            self.charge(count, width, equations + inequalities)?;
            let cells = width * (equations + inequalities);
            for branch in 0..count {
                crate::runtime::charge_many(crate::Work::MatrixExport, cells.div_ceil(256).max(1))?;
                let mut piece = SparseConstraintMatrices {
                    width,
                    entries: Vec::with_capacity(2 * (equations + inequalities)),
                    equations: Vec::with_capacity(equations),
                    inequalities: Vec::with_capacity(inequalities),
                };
                fill(&mut piece, &columns, clause, branch);
                out.push(piece);
            }
        }
        Ok(out)
    }
}

// The local floor constraints are already present in the original clause.
fn fill(
    piece: &mut SparseConstraintMatrices,
    columns: &Columns<'_>,
    clause: &[Atom],
    mut branch: usize,
) {
    let mut quotients = columns.first_quotient()..;
    for Atom(expr, test) in clause {
        let q = match test {
            Test::Divisible(d, _) => quotients.next().zip(Some(d)),
            _ => None,
        };
        let mut emit = |equation, negative: bool, c: Int| {
            let terms =
                expr.iter().map(|(x, k)| (columns.index(x), if negative { -k } else { k.clone() }));
            let extra = q.map(|(i, d)| (i, if negative { d.clone() } else { -d }));
            piece.push(equation, c, terms.chain(extra));
        };
        let c = expr.intercept();
        match test {
            Test::Equal | Test::Divisible(_, true) => emit(true, false, c.clone()),
            Test::Nonnegative => emit(false, false, c.clone()),
            Test::Unequal => {
                let negative = branch & 1 != 0;
                branch >>= 1;
                emit(false, negative, if negative { -c - 1 } else { c - 1 });
            }
            Test::Divisible(d, false) => {
                // For some integer q, 1 <= f - d*q <= d - 1.
                emit(false, false, c - 1);
                emit(false, true, d - 1 - c);
            }
        }
    }
}

impl<K: Key> Union<K> {
    /// Export each declared space, or pair of spaces, as a union of [`ConstraintMatrices`].
    /// Empty spaces have zero pieces. Each `f != 0` splits its piece into
    /// `f >= 1` and `-f >= 1`. Exceeding either limit returns [`Error::Limit`].
    pub fn constraint_matrices(
        &self,
        limits: MatrixLimits,
    ) -> Result<Vec<(&K, Vec<ConstraintMatrices>)>> {
        let mut out = Vec::with_capacity(self.0.len());
        for (key, pieces) in self.sparse_constraint_matrices(limits)? {
            out.push((key, pieces.iter().map(SparseConstraintMatrices::dense).collect()));
        }
        Ok(out)
    }

    /// Like [`Self::constraint_matrices`], omitting zero entries. The cell
    /// limit still counts the full rectangular matrices across all groups.
    pub fn sparse_constraint_matrices(
        &self,
        mut limits: MatrixLimits,
    ) -> Result<Vec<(&K, Vec<SparseConstraintMatrices>)>> {
        self.0
            .iter()
            .map(|(key, f)| Ok((key, limits.export(&self.1, key.arities(), f.clauses())?)))
            .collect()
    }
}
