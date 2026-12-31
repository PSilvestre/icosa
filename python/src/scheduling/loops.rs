//! Generated loops as text, as objects and as Rust source.
use crate::{
    Int as Integer, big,
    inspection::{Tuple, predicate, tuple},
    request::detached,
};
use engine::{
    self as rs, Affine,
    algebra::{Condition, Floor},
    schedule::{Indices, LoopIndex, LoopRange},
};
use pyo3::{prelude::*, types::PyTuple};

fn index(axis: LoopIndex) -> String {
    match axis {
        LoopIndex::Outer(i) => format!("t{i}"),
        LoopIndex::Coordinate(i) => format!("x{i}"),
        LoopIndex::Floor(i) => format!("q{i}"),
        LoopIndex::Parameter(name) => format!("${name}"),
    }
}

pub(super) fn describe(nodes: &[rs::schedule::LoopNode]) -> String {
    if nodes.is_empty() {
        return "pass".to_owned();
    }
    nodes.iter().map(ToString::to_string).collect::<Vec<_>>().join("\n")
}

fn form(py: Python<'_>, f: &Affine) -> PyResult<(Integer, Tuple)> {
    Ok((
        big(f.intercept()),
        PyTuple::new(py, LoopIndex::terms(f).map(|(axis, k)| (index(axis), big(k))))?.unbind(),
    ))
}

fn floor(py: Python<'_>, f: &Floor) -> PyResult<((Integer, Tuple), Integer)> {
    Ok((form(py, &f.numerator)?, big(&f.divisor)))
}

fn conditions(py: Python<'_>, guards: &[Condition]) -> PyResult<Tuple> {
    tuple(
        py,
        guards.iter().map(|c| {
            let (op, d) = predicate(&c.test);
            Ok((op, d, form(py, &c.form)?))
        }),
    )
}

fn range(
    py: Python<'_>,
    r: &LoopRange,
) -> PyResult<(Tuple, Tuple, (Integer, Tuple), Integer, Tuple)> {
    let bounds = |terms: &[Floor]| tuple(py, terms.iter().map(|f| floor(py, f)));
    let (lower, upper) = (bounds(&r.lower)?, bounds(&r.upper)?);
    Ok((lower, upper, form(py, &r.phase)?, big(&r.step), conditions(py, &r.guard)?))
}

/// One node of generated loops, with everything inside it. A field that its kind does not have is
/// None. `str` gives pseudocode.
#[pyclass(frozen, eq, module = "icosa")]
#[derive(PartialEq)]
pub(crate) struct LoopNode(rs::schedule::LoopNode);

#[pymethods]
impl LoopNode {
    fn __repr__(&self) -> String {
        format!("LoopNode({})", self.kind())
    }

    fn __str__(&self) -> String {
        self.0.to_string()
    }

    /// "let", "scan", "if", "assume", "mark", "call" or "launch".
    #[getter]
    fn kind(&self) -> &'static str {
        match self.0 {
            rs::schedule::LoopNode::Let { .. } => "let",
            rs::schedule::LoopNode::If { .. } => "if",
            rs::schedule::LoopNode::Scan { .. } => "scan",
            rs::schedule::LoopNode::Assume { .. } => "assume",
            rs::schedule::LoopNode::Mark { .. } => "mark",
            rs::schedule::LoopNode::Call { .. } => "call",
            rs::schedule::LoopNode::Launch { .. } => "launch",
        }
    }

    /// The name that a let or scan binds in its body.
    #[getter]
    fn index(&self) -> Option<String> {
        match self.0 {
            rs::schedule::LoopNode::Let { index: axis, .. }
            | rs::schedule::LoopNode::Scan { index: axis, .. } => Some(index(axis)),
            _ => None,
        }
    }

    /// The floor that a let computes, as (linear form, divisor).
    #[getter]
    fn value(&self, py: Python<'_>) -> PyResult<Option<((Integer, Tuple), Integer)>> {
        match &self.0 {
            rs::schedule::LoopNode::Let { value, .. } => floor(py, value).map(Some),
            _ => Ok(None),
        }
    }

    /// The alternatives of an if or an assume, each a conjunction of tests.
    #[getter]
    fn guards(&self, py: Python<'_>) -> PyResult<Option<Tuple>> {
        match &self.0 {
            rs::schedule::LoopNode::If { any, .. } | rs::schedule::LoopNode::Assume { any, .. } => {
                tuple(py, any.iter().map(|all| conditions(py, all))).map(Some)
            }
            _ => Ok(None),
        }
    }

    /// The ranges of a scan, as (lower bounds, upper bounds, phase, step, guards).
    #[getter]
    fn ranges(&self, py: Python<'_>) -> PyResult<Option<Tuple>> {
        match &self.0 {
            rs::schedule::LoopNode::Scan { ranges, .. } => {
                tuple(py, ranges.iter().map(|r| range(py, r))).map(Some)
            }
            _ => Ok(None),
        }
    }

    /// The level of the schedule that a scan runs over, or where a mark starts.
    #[getter]
    fn level(&self) -> Option<usize> {
        match self.0 {
            rs::schedule::LoopNode::Scan { level, .. }
            | rs::schedule::LoopNode::Mark { level, .. } => Some(level),
            _ => None,
        }
    }

    /// The iterations of every run of a scan, if a shape asked for a fixed number.
    #[getter]
    fn count(&self) -> Option<u64> {
        match self.0 {
            rs::schedule::LoopNode::Scan { count, .. } => count,
            _ => None,
        }
    }

    /// The statement that a call runs, or the name of a mark.
    #[getter]
    fn name(&self) -> Option<String> {
        match self.0 {
            rs::schedule::LoopNode::Call { name, .. }
            | rs::schedule::LoopNode::Mark { name, .. } => Some(name.to_string()),
            _ => None,
        }
    }

    /// The number of coordinates of a call.
    #[getter]
    fn arity(&self) -> Option<usize> {
        match self.0 {
            rs::schedule::LoopNode::Call { arity, .. } => Some(arity),
            _ => None,
        }
    }

    /// The position of the kernel that a launch runs.
    #[getter]
    fn kernel(&self) -> Option<usize> {
        match self.0 {
            rs::schedule::LoopNode::Launch { kernel, .. } => Some(kernel),
            _ => None,
        }
    }

    /// The names of the values that a launch gives to its kernel.
    #[getter]
    fn arguments(&self, py: Python<'_>) -> PyResult<Option<Tuple>> {
        match &self.0 {
            rs::schedule::LoopNode::Launch { arguments, .. } => {
                tuple(py, arguments.iter().map(|&axis| Ok(index(axis)))).map(Some)
            }
            _ => Ok(None),
        }
    }

    /// The index values of a call, mark or launch, as (name, cases). A case is (tests, linear
    /// forms), and the first one whose tests hold gives the values.
    #[getter]
    fn indices(&self, py: Python<'_>) -> PyResult<Option<Tuple>> {
        let (rs::schedule::LoopNode::Call { indices, .. }
        | rs::schedule::LoopNode::Mark { indices, .. }
        | rs::schedule::LoopNode::Launch { indices, .. }) = &self.0
        else {
            return Ok(None);
        };
        let case = |(tests, values): &(Vec<Condition>, Vec<Affine>)| {
            Ok((conditions(py, tests)?, tuple(py, values.iter().map(|value| form(py, value)))?))
        };
        let given = |Indices { name, cases }: &Indices| {
            Ok((name.to_string(), tuple(py, cases.iter().map(case))?))
        };
        tuple(py, indices.iter().map(given)).map(Some)
    }

    /// The nodes inside.
    #[getter]
    fn body(&self, py: Python<'_>) -> PyResult<Tuple> {
        tree(py, self.0.body())
    }
}

pub(super) fn tree(py: Python<'_>, nodes: &[rs::schedule::LoopNode]) -> PyResult<Tuple> {
    tuple(py, nodes.iter().map(|node| Ok(LoopNode(node.clone()))))
}

fn engine(nodes: &[Bound<'_, LoopNode>]) -> Vec<rs::schedule::LoopNode> {
    nodes.iter().map(|node| node.get().0.clone()).collect()
}

/// Rust source for loops, as `Schedule.rust` gives for a whole schedule.
#[pyfunction]
#[pyo3(signature=(nodes, /))]
pub(crate) fn rust(py: Python<'_>, nodes: Vec<Bound<'_, LoopNode>>) -> PyResult<String> {
    let nodes = engine(&nodes);
    detached(py, || rs::schedule::rust(&nodes))
}

/// The body of a mark as a program of its own.
#[pyclass(frozen, get_all, module = "icosa")]
pub(crate) struct Kernel {
    /// The outer indices that the body reads, each with the parameter that holds its value.
    parameters: Tuple,
    /// The nodes of the kernel.
    body: Tuple,
}

/// Move the body of each mark `name` into a kernel, and put a launch in its place. Equal bodies
/// share a kernel.
#[pyfunction]
#[pyo3(signature=(nodes, name, /))]
pub(crate) fn outline(
    py: Python<'_>,
    nodes: Vec<Bound<'_, LoopNode>>,
    name: &str,
) -> PyResult<(Tuple, Tuple)> {
    let (host, kernels) = rs::schedule::outline(engine(&nodes), name);
    let kernel = |kernel: &rs::schedule::Kernel| {
        let parameters = kernel.parameters.iter();
        let parameters = parameters.map(|(axis, name)| Ok((index(*axis), name.to_string())));
        Ok(Kernel { parameters: tuple(py, parameters)?, body: tree(py, &kernel.body)? })
    };
    Ok((tree(py, &host)?, tuple(py, kernels.iter().map(kernel))?))
}
