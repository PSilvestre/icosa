//! Configure a solver, and save one solve with its limits.
use super::{Problem, result::Schedule};
use crate::{Context, Relation, Request, detached, error};
use engine as rs;
use pyo3::{exceptions::PyValueError, prelude::*};
use std::collections::BTreeMap;

#[pyclass(frozen, module = "icosa")]
#[derive(Clone, Default)]
pub(crate) struct Goals(rs::Goals);

#[pymethods]
impl Goals {
    #[new]
    fn new() -> Self {
        Self::default()
    }

    /// Prefer short gaps on these pairs for this solve.
    fn near(&self, pairs: &Relation) -> Self {
        Self(self.0.clone().near(pairs.0.clone()))
    }
    /// Prefer equal steps on these pairs for this solve.
    fn align(&self, pairs: &Relation) -> Self {
        Self(self.0.clone().align(pairs.0.clone()))
    }

    /// Return a new plan with a lower-priority tier of named weights.
    fn tier(&self, rules: BTreeMap<String, u32>) -> Self {
        Self(self.0.clone().tier(rules.iter().map(|(k, &w)| (k.as_str(), w))))
    }
    fn parallel(&self, rules: BTreeMap<String, u32>) -> Self {
        Self(self.0.clone().parallel(rules.iter().map(|(k, &w)| (k.as_str(), w))))
    }
    fn lifetime(&self, rules: BTreeMap<String, u32>) -> Self {
        Self(self.0.clone().lifetime(rules.iter().map(|(k, &w)| (k.as_str(), w))))
    }
    /// Override the default priority and weight of one soft rule. Lower priorities win and
    /// weight 0 disables the rule. Only shared clocks accept it, without tiers.
    fn weigh(&self, name: &str, priority: u32, weight: u32) -> Self {
        Self(self.0.clone().weigh(name, priority, weight))
    }
    fn tie_break(&self, names: Vec<String>) -> Self {
        Self(self.0.clone().tie_break(names.iter().map(String::as_str)))
    }
}

/// A solver with its goals, limits and options.
#[pyclass(frozen, module = "icosa")]
pub(crate) struct Solver(rs::Solver);

/// Read a configured solver, or a solver name with default options.
pub(super) fn read(input: &Bound<'_, PyAny>) -> PyResult<rs::Solver> {
    match input.cast::<Solver>() {
        Ok(solver) => Ok(solver.get().0.clone()),
        Err(_) => rs::Solver::named(&input.extract::<String>()?).map_err(error),
    }
}

#[allow(clippy::too_many_arguments)]
fn affine(
    goals: Option<&Goals>,
    budget: Option<usize>,
    fusion: Option<&str>,
    maximize_band_depth: Option<bool>,
    max_coefficient: Option<u32>,
    max_norm: Option<u32>,
    max_offset: Option<u32>,
    parametric: Option<bool>,
) -> PyResult<rs::Pluto> {
    let defaults = rs::Pluto::default();
    Ok(rs::Pluto {
        goals: goals.map(|goals| goals.0.clone()).unwrap_or_default(),
        fusion: match fusion {
            None => defaults.fusion,
            Some("auto") => rs::Fusion::Auto,
            Some("joint") => rs::Fusion::Joint,
            Some("separate") => rs::Fusion::Separate,
            Some(_) => return Err(PyValueError::new_err("invalid fusion mode")),
        },
        maximize_band_depth: maximize_band_depth.unwrap_or(defaults.maximize_band_depth),
        max_coefficient: max_coefficient.or(defaults.max_coefficient),
        max_norm: max_norm.unwrap_or(defaults.max_norm),
        max_offset: max_offset.unwrap_or(defaults.max_offset),
        parametric: parametric.unwrap_or(defaults.parametric),
        budget: budget.unwrap_or(defaults.budget),
    })
}

macro_rules! solvers {
    ($($(#[$doc:meta])* $name:ident => $variant:ident,)*) => {
        #[pymethods]
        impl Solver {
            $(
                $(#[$doc])*
                #[staticmethod]
                #[pyo3(signature=(*, goals=None, budget=None, fusion=None, maximize_band_depth=None, max_coefficient=None, max_norm=None, max_offset=None, parametric=None))]
                #[allow(clippy::too_many_arguments)]
                fn $name(
                    goals: Option<&Goals>,
                    budget: Option<usize>,
                    fusion: Option<&str>,
                    maximize_band_depth: Option<bool>,
                    max_coefficient: Option<u32>,
                    max_norm: Option<u32>,
                    max_offset: Option<u32>,
                    parametric: Option<bool>,
                ) -> PyResult<Self> {
                    let options = affine(
                        goals,
                        budget,
                        fusion,
                        maximize_band_depth,
                        max_coefficient,
                        max_norm,
                        max_offset,
                        parametric,
                    )?;
                    Ok(Self(rs::Solver::$variant(options)))
                }
            )*

            /// One common slope from `coefficients` with an offset per statement.
            #[staticmethod]
            #[pyo3(signature=(*, goals=None, budget=None, coefficients=None, max_offset=None))]
            fn shared(
                goals: Option<&Goals>,
                budget: Option<usize>,
                coefficients: Option<Vec<Vec<i64>>>,
                max_offset: Option<u32>,
            ) -> Self {
                let defaults = rs::SharedOptions::default();
                Self(rs::Solver::Shared(rs::SharedOptions {
                    goals: goals.map(|goals| goals.0.clone()).unwrap_or_default(),
                    budget: budget.unwrap_or(defaults.budget),
                    coefficients: coefficients.unwrap_or(defaults.coefficients),
                    max_offset: max_offset.unwrap_or(defaults.max_offset),
                }))
            }

            fn __repr__(&self) -> String {
                format!("Solver({})", self.0.name())
            }
        }
    };
}

solvers! {
    /// Statement-specific affine rows in permutable bands.
    pluto => Pluto,
    /// Rows that carry whole dependence pieces first.
    feautrier => Feautrier,
    /// Pluto, then Feautrier only if Pluto stalls. Each search has its own budget.
    auto => Auto,
}

/// One solve that can be saved and repeated: the problem, the solver and the request limits.
#[pyclass(frozen, module = "icosa")]
pub(crate) struct Case(rs::Case);

#[pymethods]
impl Case {
    #[new]
    #[pyo3(signature=(problem, solver=rs::Solver::default(), *, limit=None, workspace_limit=None))]
    fn new(
        problem: &Problem,
        #[pyo3(from_py_with = read)] solver: rs::Solver,
        limit: Option<usize>,
        workspace_limit: Option<usize>,
    ) -> Self {
        let request = rs::Request::new(limit, None).with_workspace_limit(workspace_limit);
        Self(rs::Case::new(problem.0.clone(), solver, &request))
    }

    fn __repr__(&self) -> String {
        format!("Case({}, {})", self.problem().__repr__(), self.0.solver.name())
    }

    /// Read JSON text and check its rules and goals.
    #[staticmethod]
    fn parse(py: Python<'_>, source: &str) -> PyResult<Self> {
        detached(py, || rs::Case::from_json(source)).map(Self)
    }

    #[getter]
    fn problem(&self) -> Problem {
        Problem(self.0.problem.clone())
    }

    #[getter]
    fn solver(&self) -> Solver {
        Solver(self.0.solver.clone())
    }

    /// A fresh request with the saved limits, for counters or search evidence of the solve.
    #[pyo3(signature=(*, explain=false, context=None))]
    fn request(&self, explain: bool, context: Option<Py<Context>>) -> Request {
        Request::over(self.0.request(), explain, context)
    }

    /// Solve under a fresh request with the saved limits. Call it outside `Request.run`.
    fn solve(&self, py: Python<'_>) -> PyResult<Schedule> {
        detached(py, || self.0.solve()).map(Schedule)
    }

    fn json(&self, py: Python<'_>) -> PyResult<String> {
        detached(py, || self.0.to_json())
    }
}
