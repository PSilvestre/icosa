//! Label paths with their length by adding a counter to each node.
use super::{Closure, Relation, Side, Space, Until};
use crate::name::Var;
use crate::solver::{Atom, Formula};
use crate::{Affine, Name, Result, Set, runtime};

impl Relation {
    /// Positive powers as `[k] -> [source -> target]`. When exact, the image of
    /// `{ [k] }` unwrapped is [`Self::power`] at that length.
    ///
    /// The budget limits frontier passes. On exhaustion, including at zero,
    /// return an inexact cover by possible endpoints at every positive length.
    /// Use a [`crate::Request`] to limit the work within a pass.
    pub fn powers(&self, budget: usize) -> Result<Closure> {
        runtime::region()?;
        let length = Space::tuple(Name::ANONYMOUS, 1)?;
        if budget > 0 {
            let lift = |s: &Space| Space::pair(Name::ANONYMOUS, s.clone(), length.clone());
            let edges = self.map_pieces(|(a, b), f| {
                let pair = (lift(a)?, lift(b)?);
                let start = Affine::variable(Side::Input.var(a.arity()));
                let end = Affine::variable(Side::Output.var(b.arity()));
                let tick = Formula::all([Atom::eq(end - start - Affine::constant(1))]);
                Ok((pair, f.and(&tick)?))
            })?;
            // Unlike an endpoint-only frontier, two paths of different lengths
            // can never subsume each other here. Bound passes, not pair comparisons.
            let mut comparisons = usize::MAX;
            if let Some(paths) = Closure::saturate(&edges, &mut comparisons, Until::Passes(budget))?
            {
                return Ok(Closure { relation: decode(&paths, &length)?, exact: true });
            }
        }
        let guard = Formula::all([Atom::ge(Affine::variable(Var::Input(0)) - Affine::constant(1))]);
        let positive = Set::derived([(length, guard)].into(), self.parameters());
        let endpoints = self.domain()?.product(&self.range()?)?.wrap()?;
        Ok(Closure { relation: positive.product(&endpoints)?, exact: false })
    }
}

// Every edge adds one, independently of the incoming counter. Starting at
// zero identifies the final counter with the number of original edges.
fn decode(paths: &Relation, length: &Space) -> Result<Relation> {
    paths.map_pieces(|(a, b), f| {
        let (source, _) = a.parts().expect("lifted source");
        let (target, _) = b.parts().expect("lifted target");
        let pair = Space::pair(Name::ANONYMOUS, source.clone(), target.clone())?;
        let n = source.arity();
        let m = target.arity();
        let labelled = f.replace(|x| match x {
            Var::Input(i) if usize::from(i) == n => Affine::constant(0),
            Var::Output(i) if usize::from(i) == m => Affine::variable(Var::Input(0)),
            Var::Input(i) => Affine::variable(Var::Output(i)),
            Var::Output(i) => Affine::variable(Side::Output.var(n + usize::from(i))),
            _ => Affine::variable(x),
        });
        Ok(((length.clone(), pair), labelled))
    })
}
