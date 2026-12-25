//! Configure a solver, and save one solve with its limits.
use super::{Problem, result::Schedule};
use crate::{
    Relation, error,
    request::{Context, Request, detached, interruptible},
};
use engine as rs;
use pyo3::{exceptions::PyValueError, prelude::*, types::PyType};
use std::collections::BTreeMap;

/// What a solve optimizes: soft pairs, tiers of weighted rules and the order of ties.
#[pyclass(frozen, module = "icosa")]
#[derive(Clone, Default)]
pub(crate) struct Goals(rs::Goals);

#[pymethods]
impl Goals {
    #[new]
    fn new() -> Self {
        Self::default()
    }

    fn __repr__(&self) -> PyResult<String> {
        text("Goals", serde_json::to_string(&self.0))
    }

    /// Prefer short gaps on these pairs for this solve.
    fn near(&self, pairs: &Relation) -> Self {
        Self(self.0.clone().near(pairs.0.clone()))
    }
    /// Prefer equal steps on these pairs for this solve.
    fn align(&self, pairs: &Relation) -> Self {
        Self(self.0.clone().align(pairs.0.clone()))
    }

    /// Add a lower-priority tier of named weights.
    fn tier(&self, rules: BTreeMap<String, u32>) -> Self {
        Self(self.0.clone().tier(rules.iter().map(|(k, &w)| (k.as_str(), w))))
    }
    /// Add a tier that prefers zero distance on these rules.
    fn parallel(&self, rules: BTreeMap<String, u32>) -> Self {
        Self(self.0.clone().parallel(rules.iter().map(|(k, &w)| (k.as_str(), w))))
    }

    /// Add a tier that minimizes the greatest gap on these rules.
    fn lifetime(&self, rules: BTreeMap<String, u32>) -> Self {
        Self(self.0.clone().lifetime(rules.iter().map(|(k, &w)| (k.as_str(), w))))
    }

    /// Order statements that share a time.
    fn tie_break(&self, names: Vec<String>) -> Self {
        Self(self.0.clone().tie_break(names.iter().map(String::as_str)))
    }
}

/// The options of a configuration object as JSON text.
fn text(class: &str, options: serde_json::Result<String>) -> PyResult<String> {
    let options = options.map_err(|e| PyValueError::new_err(e.to_string()))?;
    Ok(format!("{class}({options})"))
}

/// The priority and weight of named soft rules.
type Weights = Vec<(String, u32, u32)>;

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
    max_coefficient: Option<u32>,
    max_offset: Option<u32>,
    parametric: Option<bool>,
) -> PyResult<rs::schedule::AffineOptions> {
    let defaults = rs::schedule::AffineOptions::default();
    let fusion =
        fusion.map(|name| serde_json::from_value::<rs::schedule::Fusion>(name.into())).transpose();
    Ok(rs::schedule::AffineOptions {
        goals: goals.map(|goals| goals.0.clone()).unwrap_or_default(),
        fusion: fusion
            .map_err(|e| PyValueError::new_err(format!("invalid fusion mode: {e}")))?
            .unwrap_or(defaults.fusion),
        max_coefficient: max_coefficient.or(defaults.max_coefficient),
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
                #[pyo3(signature=(*, goals=None, budget=None, fusion=None, max_coefficient=None, max_offset=None, parametric=None))]
                #[allow(clippy::too_many_arguments)]
                fn $name(
                    goals: Option<&Goals>,
                    budget: Option<usize>,
                    fusion: Option<&str>,
                    max_coefficient: Option<u32>,
                    max_offset: Option<u32>,
                    parametric: Option<bool>,
                ) -> PyResult<Self> {
                    let options = affine(
                        goals,
                        budget,
                        fusion,
                        max_coefficient,
                        max_offset,
                        parametric,
                    )?;
                    Ok(Self(rs::Solver::$variant(options)))
                }
            )*

            /// One common slope from `coefficients` with an offset per statement. `weights` lists
            /// (rule, priority, weight) for soft rules. The lowest priority wins, and weight 0
            /// drops the rule. Goals with tiers exclude weights.
            #[staticmethod]
            #[pyo3(signature=(*, goals=None, budget=None, coefficients=None, max_offset=None, weights=None))]
            fn shared(
                goals: Option<&Goals>,
                budget: Option<usize>,
                coefficients: Option<Vec<Vec<i64>>>,
                max_offset: Option<u32>,
                weights: Option<Weights>,
            ) -> Self {
                let weights = weights.into_iter().flatten();
                let defaults = rs::schedule::SharedOptions::default();
                Self(rs::Solver::Shared(rs::schedule::SharedOptions {
                    goals: goals.map(|goals| goals.0.clone()).unwrap_or_default(),
                    budget: budget.unwrap_or(defaults.budget),
                    coefficients: coefficients.unwrap_or(defaults.coefficients),
                    max_offset: max_offset.unwrap_or(defaults.max_offset),
                    weights: weights.map(|(rule, p, w)| (rule.as_str().into(), p, w)).collect(),
                }))
            }

            fn __repr__(&self) -> PyResult<String> {
                text("Solver", serde_json::to_string(&self.0))
            }
        }
    };
}

solvers! {
    /// Statement-specific affine rows in permutable bands.
    pluto => Pluto,
    /// Rows that carry whole dependence pieces first.
    feautrier => Feautrier,
    /// Pluto, then Feautrier if Pluto stalls or meets a limit of its own. Each search has its
    /// own budget.
    auto => Auto,
}

/// One solve that can be saved and repeated: the problem, the solver and the request limits.
#[pyclass(frozen, module = "icosa")]
pub(crate) struct Case(rs::schedule::Case);

#[pymethods]
impl Case {
    #[new]
    #[pyo3(signature=(problem, solver=rs::Solver::default(), *, limit=None, workspace_limit=None), text_signature="(problem, solver='pluto', *, limit=None, workspace_limit=None)")]
    fn new(
        problem: &Problem,
        #[pyo3(from_py_with = read)] solver: rs::Solver,
        limit: Option<usize>,
        workspace_limit: Option<usize>,
    ) -> Self {
        let request = rs::Request::new(limit, None).with_workspace_limit(workspace_limit);
        Self(rs::schedule::Case::new(problem.0.clone(), solver, &request))
    }

    fn __repr__(&self) -> String {
        format!("Case({}, {})", self.problem().__repr__(), self.0.solver.name())
    }

    /// Read JSON text and check its rules and goals.
    #[classmethod]
    fn from_json(_cls: &Bound<'_, PyType>, py: Python<'_>, source: &str) -> PyResult<Self> {
        detached(py, || rs::schedule::Case::from_json(source)).map(Self)
    }

    /// The saved problem.
    #[getter]
    fn problem(&self) -> Problem {
        Problem(self.0.problem.clone())
    }

    /// The saved solver.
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
        let request = self.0.request();
        let solve = || request.run(|| self.0.problem.solve(&self.0.solver));
        interruptible(py, &request, solve)?.map_err(error).map(Schedule)
    }

    fn __reduce__<'py>(slf: &Bound<'py, Self>) -> PyResult<(Bound<'py, PyAny>, (String,))> {
        let text = slf.get().to_json(slf.py())?;
        Ok((slf.get_type().getattr("from_json")?, (text,)))
    }

    /// The problem, the solver and the limits as JSON text.
    fn to_json(&self, py: Python<'_>) -> PyResult<String> {
        detached(py, || self.0.to_json())
    }
}
