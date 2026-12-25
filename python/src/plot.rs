//! Translate notebook inputs into bounded, immutable Rust figures.
use crate::{
    Int, Relation, Set, Values,
    analysis::DemandResult,
    diagnostics::Conflict,
    request::searching,
    scheduling::{
        Buffers, Problem,
        access::Dependences,
        memory_model,
        result::{CheckedPlan, MemoryPlan, Schedule},
    },
    values,
};
use engine as rs;
use icosa_plot as draw;
use planning::memory::Memory;
#[cfg(not(target_arch = "wasm32"))]
use pyo3::types::PyBytes;
use pyo3::{
    exceptions::PyValueError,
    prelude::*,
    types::{PyDict, PyTuple},
};
use std::{path::PathBuf, sync::Arc};

fn error(e: draw::Error) -> PyErr {
    match e {
        draw::Error::Engine(e) => crate::error(e),
        draw::Error::Memory(e) => crate::diagnostics::memory_error(e),
        draw::Error::Invalid(reason) => PyValueError::new_err(reason),
        draw::Error::Io(e) => e.into(),
        draw::Error::Export(reason) => crate::diagnostics::Error::new_err(reason),
    }
}

/// A self-contained plot. Static exports show the first sweep assignment.
#[pyclass(frozen, module = "icosa")]
pub(crate) struct Figure {
    data: Arc<draw::Figure>,
    interactive: bool,
}

impl Figure {
    fn new(data: draw::Figure) -> Self {
        Self { data: Arc::new(data), interactive: false }
    }
}

#[pymethods]
impl Figure {
    /// Enable linked selection and parameter controls in notebook output.
    fn interactive(&self) -> Self {
        Self { data: self.data.clone(), interactive: true }
    }

    fn __repr__(&self) -> String {
        format!("Figure(height={})", self.data.height())
    }

    fn _repr_html_(&self, py: Python<'_>) -> String {
        if self.interactive { py.detach(|| self.data.iframe()) } else { self.svg(py) }
    }

    /// Return the diagram as SVG text.
    fn svg(&self, py: Python<'_>) -> String {
        py.detach(|| self.data.svg())
    }

    /// Return a complete HTML document with embedded controls.
    fn html(&self, py: Python<'_>) -> String {
        py.detach(|| self.data.html())
    }

    /// Return the diagram as PNG bytes.
    #[cfg(not(target_arch = "wasm32"))]
    fn png<'py>(&self, py: Python<'py>) -> PyResult<Bound<'py, PyBytes>> {
        let bytes = py.detach(|| self.data.png()).map_err(error)?;
        Ok(PyBytes::new(py, &bytes))
    }

    /// Return the diagram as PDF bytes.
    #[cfg(not(target_arch = "wasm32"))]
    fn pdf<'py>(&self, py: Python<'py>) -> PyResult<Bound<'py, PyBytes>> {
        let bytes = py.detach(|| self.data.pdf()).map_err(error)?;
        Ok(PyBytes::new(py, &bytes))
    }

    /// Write SVG or standalone HTML. Native builds also support PNG and PDF.
    fn save(&self, py: Python<'_>, path: PathBuf) -> PyResult<()> {
        py.detach(|| self.data.save(path)).map_err(error)
    }
}

fn bounded<T>(
    input: &Bound<'_, PyAny>,
    cap: usize,
    extract: impl Fn(Bound<'_, PyAny>) -> PyResult<T>,
) -> PyResult<Vec<T>> {
    let mut result = Vec::new();
    for item in input.try_iter()? {
        let item = item?;
        if result.len() == cap {
            return Err(PyValueError::new_err(format!("expected at most {cap} values")));
        }
        result.push(extract(item)?);
    }
    Ok(result)
}

fn pairs(input: &Bound<'_, PyAny>) -> PyResult<Vec<(rs::Int, rs::Int)>> {
    bounded(input, 512, |item| {
        let (x, y) = item.extract::<(Int, Int)>()?;
        Ok((x.into(), y.into()))
    })
}

/// Plot integer (parameter, value) pairs.
#[pyfunction]
#[pyo3(signature=(values, *, parameter="N", label="value"))]
pub(super) fn curve(values: &Bound<'_, PyAny>, parameter: &str, label: &str) -> PyResult<Figure> {
    draw::curve(label, parameter, &pairs(values)?).map(Figure::new).map_err(error)
}

/// Plot integer (x, y) cost pairs.
#[pyfunction]
#[pyo3(signature=(values, *, x_label="time", y_label="memory"))]
pub(super) fn tradeoffs(
    values: &Bound<'_, PyAny>,
    x_label: &str,
    y_label: &str,
) -> PyResult<Figure> {
    draw::tradeoffs(x_label, y_label, &pairs(values)?).map(Figure::new).map_err(error)
}

pub(crate) type Sweep<'py> = Bound<'py, PyDict>;

fn sweep(input: &Bound<'_, PyDict>) -> PyResult<(String, Vec<rs::Int>)> {
    let mut entries = input.iter();
    let (Some((key, values)), None) = (entries.next(), entries.next()) else {
        return Err(PyValueError::new_err("sweep needs exactly one parameter"));
    };
    Ok((key.extract()?, bounded(&values, 64, |v| v.extract::<Int>().map(Into::into))?))
}

pub(crate) fn render(
    py: Python<'_>,
    params: rs::Values,
    frames: Option<Sweep<'_>>,
    limit: usize,
    draw: impl Fn(&rs::Values) -> draw::Result<draw::Figure> + Send + Sync,
) -> PyResult<Figure> {
    if !(1..=512).contains(&limit) {
        return Err(PyValueError::new_err("limit must be between 1 and 512"));
    }
    let frames = frames.as_ref().map(sweep).transpose()?;
    let interactive = frames.is_some();
    let build = || {
        let Some((parameter, steps)) = &frames else { return draw(&params) };
        let name = rs::Name::text(parameter);
        if params.contains_key(&name) {
            return Err(draw::Error::Invalid(format!(
                "{parameter} supplied in both params and sweep"
            )));
        }
        let mut params = params.clone();
        draw::Figure::sweep(parameter, steps, |step| {
            params.insert(name, step.clone());
            draw(&params)
        })
    };
    let data = searching(py, || Ok(build()))?.map_err(error)?;
    Ok(Figure { data: Arc::new(data), interactive })
}

pub(crate) fn timeline(
    checked: &rs::schedule::CheckedPlan,
    model: Option<&Memory>,
    limit: usize,
) -> draw::Result<draw::Figure> {
    let events = draw::plan(checked, limit)?;
    let Some(model) = model else { return Ok(events) };
    let slots = draw::memory(&model.measure(checked)?, limit)?;
    draw::Figure::stack(vec![events, slots])
}

#[derive(FromPyObject)]
enum Item {
    Domain(Py<Set>),
    Reads(Py<Relation>),
    Demand(Py<DemandResult>),
    Dependences(Py<Dependences>),
    Schedule(Py<Schedule>),
    Plan(Py<CheckedPlan>),
    Memory(Py<MemoryPlan>),
    Problem(Py<Problem>),
    Conflict(Py<Conflict>),
    Figure(Py<Figure>),
}

impl Item {
    fn draw(
        &self,
        scope: Option<&rs::Set>,
        model: Option<&Memory>,
        params: &rs::Values,
        limit: usize,
    ) -> draw::Result<draw::Figure> {
        match self {
            Self::Domain(set) => draw::domain(&set.get().0, params, limit),
            Self::Reads(reads) => draw::relation(&reads.get().0, scope, params, limit),
            Self::Demand(result) => draw::demand(&result.get().0, scope, params, limit),
            Self::Dependences(facts) => draw::dependences(&facts.get().0, params, limit),
            Self::Schedule(schedule) => {
                timeline(&schedule.get().0.instantiate(params, limit)?, model, limit)
            }
            Self::Plan(plan) => timeline(&plan.get().0, model, limit),
            Self::Memory(plan) => draw::memory(&plan.get().0, limit),
            Self::Problem(problem) => draw::problem(&problem.get().0, params, false, limit),
            Self::Conflict(conflict) => draw::conflict(&conflict.get().0, limit),
            Self::Figure(figure) => Ok((*figure.get().data).clone()),
        }
    }
}

/// Stack linked views. One Set scopes the relations and demand unless domain is supplied.
#[pyfunction]
#[pyo3(signature=(*items, domain=None, memory=None, params=None, sweep=None, limit=128))]
pub(super) fn plot(
    items: &Bound<'_, PyTuple>,
    domain: Option<&Set>,
    memory: Option<Buffers>,
    params: Option<Values>,
    sweep: Option<Sweep<'_>>,
    limit: usize,
) -> PyResult<Figure> {
    if !(1..=32).contains(&items.len()) {
        return Err(PyValueError::new_err("plot needs between 1 and 32 items"));
    }
    let py = items.py();
    let items = items.extract::<Vec<Item>>()?;
    if sweep.is_some()
        && items.iter().any(|i| {
            matches!(i, Item::Plan(_) | Item::Memory(_) | Item::Conflict(_) | Item::Figure(_))
        })
    {
        return Err(PyValueError::new_err(
            "use parameterized objects in a sweep, such as a schedule before instantiation",
        ));
    }
    if memory.is_some() && !items.iter().any(|i| matches!(i, Item::Plan(_) | Item::Schedule(_))) {
        return Err(PyValueError::new_err("memory requires a schedule or checked plan"));
    }
    let model = memory.map(|buffers| memory_model(buffers, None));
    let mut domains = items.iter().filter_map(|item| match item {
        Item::Domain(set) => Some(set.get()),
        _ => None,
    });
    let scope = domain.or_else(|| domains.next());
    if domain.is_none()
        && domains.next().is_some()
        && items.iter().any(|i| matches!(i, Item::Reads(_) | Item::Demand(_)))
    {
        return Err(PyValueError::new_err("specify domain= when plotting multiple sets"));
    }
    render(py, values(params), sweep, limit, |p| {
        let views =
            items.iter().map(|item| item.draw(scope.map(|s| &s.0), model.as_ref(), p, limit));
        draw::Figure::try_stack(views)
    })
}
