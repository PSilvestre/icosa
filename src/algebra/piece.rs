//! The conjunctions of a set or a relation in executable form.
use super::{Key, Side, Union};
use crate::Result;
use crate::runtime::{self, Traversal};
use crate::solver::Piece;

impl<K: Key> Union<K> {
    /// The conjunctions of each tuple space or pair of spaces, with each floor written out. A
    /// relation also gives its output coordinates. Pieces can overlap where a set does or where
    /// their outputs agree. A declared space without pieces has an empty list.
    ///
    /// [`Error::Unsupported`] if the constraints of a conjunction do not write each output as an
    /// affine form of the inputs, the parameters and floors of them. Take
    /// [`Relation::lex_min`](crate::Relation::lex_min) first to select one of several outputs.
    ///
    /// ```
    /// use icosa::{Relation, Values};
    /// let map: Relation = "[N] -> { [i] -> [floor(i/2), i + N] : i >= 0 }".parse()?;
    /// let groups = map.explicit_pieces()?;
    /// let [(_, pieces)] = groups.as_slice() else { panic!("expected one pair of spaces") };
    /// let params = Values::from([("N".into(), 2.into())]);
    /// let outputs = pieces[0].evaluate(&[7.into()], &params)?;
    /// assert_eq!(outputs, Some(vec![3.into(), 9.into()]));
    /// assert_eq!(pieces[0].evaluate(&[(-1).into()], &params)?, None);
    /// # Ok::<(), icosa::Error>(())
    /// ```
    pub fn explicit_pieces(&self) -> Result<Vec<(&K, Vec<Piece>)>> {
        Traversal::default().add(self.0.values().map(|f| f.clauses().len().max(1)).sum())?;
        runtime::map(self.0.iter(), |(key, f)| {
            let (inputs, outputs) = key.arities();
            let axes: Vec<_> = Side::Output.vars(outputs).collect();
            let mut pieces = f.pieces(&axes)?;
            for piece in &mut pieces {
                piece.input_arity = inputs;
            }
            Ok((key, pieces))
        })
        .collect()
    }
}
