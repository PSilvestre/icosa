//! One figure of several values. It reads every class that has a drawing.
use crate::{
    Relation, Set, Values,
    analysis::DemandResult,
    diagnostics::Conflict,
    figure::{Figure, Sweep, render, timeline},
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
use pyo3::{exceptions::PyValueError, prelude::*, types::PyTuple};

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
