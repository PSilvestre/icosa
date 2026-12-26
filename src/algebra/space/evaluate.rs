//! Evaluate a partial function directly where its outputs have explicit definitions.
use super::{Piecewise, Side, bind, coordinates, outputs_from, parameter};
use crate::runtime::Traversal;
use crate::solver::{Formula, Piece, optional_proof};
use crate::{Error, Name, Point, Result, Space, Values, invalid};
use std::collections::{BTreeMap, BTreeSet};

/// A function prepared for repeated point queries. Each input space indexes its
/// possible outputs in the same order as the original graph.
#[derive(Clone, Debug)]
pub struct PreparedPiecewise {
    inputs: BTreeMap<Space, Vec<(Space, Evaluation)>>,
}

#[derive(Clone, Debug)]
enum Evaluation {
    Explicit { parameters: Vec<Name>, pieces: Vec<Piece> },
    Implicit(Formula),
}

fn check(input: &Point) -> Result<()> {
    if input.coordinates.len() != input.space.arity() {
        return Err(invalid("point arity mismatch"));
    }
    Ok(())
}

fn solve(f: &Formula, target: &Space, input: &Point, params: &Values) -> Result<Option<Point>> {
    let fixed = Formula::all(coordinates(input, Side::Input));
    Ok(bind(f, params)?
        .and(&fixed)?
        .sample()?
        .map(|values| Point::from_values(target, Side::Output, &values)))
}

impl Piecewise {
    /// The output at this input, or `None` outside the domain.
    pub fn evaluate(&self, input: &Point, params: &Values) -> Result<Option<Point>> {
        check(input)?;
        let mut visits = Traversal::default();
        for (target, formula) in outputs_from(&self.0.0, &input.space) {
            visits.step()?;
            if let Some(point) = solve(formula, target, input, params)? {
                return Ok(Some(point));
            }
        }
        Ok(None)
    }

    /// Extract guards and output formulas once. A pair of spaces without
    /// explicit definitions keeps its exact graph for point queries.
    pub fn prepare(&self) -> Result<PreparedPiecewise> {
        let mut inputs = BTreeMap::<_, Vec<_>>::new();
        let mut visits = Traversal::default();
        for ((source, target), f) in &self.0.0 {
            visits.add(f.clauses().len().max(1))?;
            let axes = Side::Output.vars(target.arity()).collect::<Vec<_>>();
            let compiled = optional_proof(f.explicit_pieces(&axes, source.arity()).map(Some))?;
            let plan = if let Some(pieces) = compiled {
                // Check the whole original formula even if extraction removed
                // a guard or an earlier piece matches the input.
                let names = f.variables().filter_map(parameter).collect::<BTreeSet<_>>();
                Evaluation::Explicit { parameters: names.into_iter().collect(), pieces }
            } else {
                Evaluation::Implicit(f.clone())
            };
            inputs.entry(source.clone()).or_default().push((target.clone(), plan));
        }
        Ok(PreparedPiecewise { inputs })
    }
}

impl PreparedPiecewise {
    /// The same partial function as [`Piecewise::evaluate`].
    pub fn evaluate(&self, input: &Point, params: &Values) -> Result<Option<Point>> {
        check(input)?;
        let Some(outputs) = self.inputs.get(&input.space) else { return Ok(None) };
        let mut visits = Traversal::default();
        for (target, plan) in outputs {
            visits.step()?;
            if let Some(point) = plan.evaluate(target, input, params, &mut visits)? {
                return Ok(Some(point));
            }
        }
        Ok(None)
    }
}

impl Evaluation {
    fn evaluate(
        &self,
        target: &Space,
        input: &Point,
        params: &Values,
        visits: &mut Traversal,
    ) -> Result<Option<Point>> {
        match self {
            Self::Implicit(f) => solve(f, target, input, params),
            Self::Explicit { parameters, pieces } => {
                if let Some(key) = parameters.iter().find(|k| !params.contains_key(k)) {
                    return Err(Error::Missing(key.to_string()));
                }
                for piece in pieces {
                    visits.step()?;
                    if let Some(coordinates) = piece.evaluate(&input.coordinates, params)? {
                        return Ok(Some(Point { space: target.clone(), coordinates }));
                    }
                }
                Ok(None)
            }
        }
    }
}
