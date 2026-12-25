//! Problems, limits and saved solves that the scheduling and planning tests share.
use icosa::{
    Error, Name, Problem, Relation, Request, Result, Schedule, Solver,
    runtime::Limit,
    schedule::{Case, SharedOptions},
};
use serde_json::Value;

pub(crate) fn nm(name: &str) -> Name {
    Name::from(name)
}

pub(crate) fn shared(problem: &Problem, options: &SharedOptions) -> Result<Schedule> {
    problem.solve(&Solver::Shared(options.clone()))
}

/// Parse a relation. A dash is the empty relation.
pub(crate) fn rel(text: &str) -> Result<Relation> {
    if text == "-" { Ok(Relation::default()) } else { text.parse() }
}

/// Return the answer and the request that produced it. Every smaller work limit
/// and a cancelled request must fail.
pub(crate) fn controlled<T: std::fmt::Debug>(
    operation: impl Fn() -> Result<T>,
) -> Result<(T, Request)> {
    let full = Request::default();
    let answer = full.run(&operation)?;
    for limit in (0..full.total()).rev().step_by(full.total().div_ceil(8).max(1)) {
        let short = Request::new(Some(limit), None).run(&operation);
        assert!(matches!(short, Err(Error::Limit(Limit::Work))), "{limit} {short:?}");
    }
    let stopped = Request::default();
    stopped.cancel();
    assert!(matches!(stopped.run(&operation), Err(Error::Cancelled)));
    Ok((answer, full))
}

/// A saved solve without limits.
pub(crate) fn save(problem: &Problem, solver: Solver) -> Result<String> {
    Case::new(problem.clone(), solver, &Request::default()).to_json()
}

pub(crate) fn value(text: &str) -> Value {
    serde_json::from_str(text).unwrap()
}

/// Two unordered occurrences of `A`: tiled even instances, and odd instances.
pub(crate) const SPLIT: &str = r#"{
  "format": 1,
  "icosa": "0.20.0",
  "problem": {
    "domain": "{ A[i] : 0 <= i < 8 }",
    "rules": [{"name": "step", "kind": "before", "pairs": "{ A[i] -> A[i+2] : 0 <= i < 6 }"}]
  },
  "entries": [
    {"map": "{ A[i] -> [0, floor(i/3), i, 0, i] : 0 <= i < 8 and i%2 = 0 }",
     "unordered": [0], "branches": [0], "tail": 3},
    {"map": "{ A[i] -> [1, i, 0, i] : 0 <= i < 8 and i%2 = 1 }",
     "unordered": [0], "branches": [0], "tail": 2}
  ],
  "notes": {
    "order": ["A"],
    "bands": [{"path": [0], "levels": {"start": 1, "end": 3}},
              {"path": [1], "levels": {"start": 1, "end": 2}}],
    "marks": [{"path": [0], "depth": 1, "name": "even"}],
    "anchors": []
  }
}"#;
