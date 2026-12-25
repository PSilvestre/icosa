//! Solves and schedules as JSON. Algebra, names and integers are text. Every checked value is
//! built again by its own constructor, and unknown fields, missing fields and repeated names
//! are errors.
use super::Solver;
use crate::name::Var;
use crate::schedule::{Anchor, Entry, Level, Notes, Problem, Rule, Schedule, Times};
use crate::{Error, Int, Name, Relation, Request, Result, Set, invalid, runtime};
use serde::de::{Deserialize, DeserializeOwned, Deserializer, Error as _};
use serde::{Serialize, Serializer};

const VERSION: &str = env!("CARGO_PKG_VERSION");
const CHANGED: Error = Error::Unsupported("the file changes the stored algebra");

macro_rules! text_form {
    ($($type:ty),*) => {$(
        impl Serialize for $type {
            fn serialize<S: Serializer>(&self, output: S) -> std::result::Result<S::Ok, S::Error> {
                output.collect_str(self)
            }
        }

        impl<'de> Deserialize<'de> for $type {
            fn deserialize<D: Deserializer<'de>>(input: D) -> std::result::Result<Self, D::Error> {
                String::deserialize(input)?.parse().map_err(D::Error::custom)
            }
        }
    )*};
}
text_form!(Int, Name, Set, Relation);

impl Serialize for crate::Point {
    fn serialize<S: Serializer>(&self, out: S) -> std::result::Result<S::Ok, S::Error> {
        out.collect_str(self)
    }
}

/// Read a file. A stopped request returns its own error, also from inside the algebra text.
pub(in crate::schedule) fn read<T: DeserializeOwned>(text: &str) -> Result<T> {
    serde_json::from_str(text).or_else(|error| {
        runtime::check()?;
        Err(invalid(format!("invalid file: {error}")))
    })
}

fn write(file: &impl Serialize) -> Result<String> {
    serde_json::to_string_pretty(file).map_err(|error| invalid(error.to_string()))
}

/// The stored form of a [`Problem`]. A reader calls [`Problem::new`] outside serde, which would
/// turn a limit into a text error.
#[derive(serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub(in crate::schedule) struct ProblemFile {
    domain: Set,
    rules: Vec<Rule>,
}

impl From<Problem> for ProblemFile {
    fn from(problem: Problem) -> Self {
        Self { domain: problem.domain().clone(), rules: problem.rules().to_vec() }
    }
}

impl ProblemFile {
    pub(in crate::schedule) fn problem(self) -> Result<Problem> {
        Problem::new(self.domain, self.rules)
    }
}

/// Whether two lists have the same rules in the same order.
fn same_rules(a: &[Rule], b: &[Rule]) -> Result<bool> {
    let label = |rule: &Rule| (rule.name(), rule.kind());
    if !a.iter().map(label).eq(b.iter().map(label)) {
        return Ok(false);
    }
    for (a, b) in a.iter().zip(b) {
        if !a.pairs().is_equal(b.pairs())? {
            return Ok(false);
        }
    }
    Ok(true)
}

fn same_problem(a: &Problem, b: &Problem) -> Result<bool> {
    Ok(a.domain().is_equal(b.domain())? && same_rules(a.rules(), b.rules())?)
}

fn same_notes(a: &Notes, b: &Notes) -> Result<bool> {
    let place = |anchor: &Anchor| (anchor.path.clone(), anchor.depth, anchor.options.clone());
    if (&a.order, &a.bands, &a.marks) != (&b.order, &b.bands, &b.marks)
        || !a.anchors.iter().map(place).eq(b.anchors.iter().map(place))
    {
        return Ok(false);
    }
    for (a, b) in a.anchors.iter().zip(&b.anchors) {
        if !a.prefix.is_equal(&b.prefix)? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// One solve that can be repeated: the problem, the solver and the limits of the request.
///
/// ```
/// use icosa::{Case, Problem, Request, Solver};
///
/// let problem: Problem = "domain={ A[]; B[] }\nread={ A[] -> B[] }".parse()?;
/// let case = Case::new(problem, Solver::default(), &Request::new(Some(10_000), None));
/// let saved = Case::from_json(&case.to_json()?)?;
/// assert!(saved.solve()?.map()?.is_equal(&case.solve()?.map()?)?);
/// # Ok::<(), icosa::Error>(())
/// ```
#[derive(Clone, Debug, serde::Serialize)]
pub struct Case {
    /// The version that wrote the file.
    pub icosa: String,
    pub problem: Problem,
    pub solver: Solver,
    /// Work allowance of the request.
    pub limit: Option<usize>,
    /// Solver workspace allowance of the request in bytes.
    pub workspace_limit: Option<usize>,
}

/// The stored form of a [`Case`].
#[derive(serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct CaseFile {
    icosa: String,
    problem: ProblemFile,
    solver: Solver,
    #[serde(deserialize_with = "Option::deserialize")]
    limit: Option<usize>,
    #[serde(deserialize_with = "Option::deserialize")]
    workspace_limit: Option<usize>,
}

impl Case {
    /// Copies the limits of `request`. A deadline is not part of a case.
    pub fn new(problem: Problem, solver: Solver, request: &Request) -> Self {
        let (limit, workspace_limit) = (request.limit(), request.workspace_limit());
        Self { icosa: VERSION.into(), problem, solver, limit, workspace_limit }
    }

    /// A fresh request with the saved limits.
    pub fn request(&self) -> Request {
        Request::new(self.limit, None).with_workspace_limit(self.workspace_limit)
    }

    /// Solve under a fresh request with the saved limits.
    pub fn solve(&self) -> Result<Schedule> {
        self.request().run(|| self.problem.solve(&self.solver))
    }

    /// Fails if reading the text would change the stored algebra.
    pub fn to_json(&self) -> Result<String> {
        let text = write(self)?;
        let saved = Self::from_json(&text)?;
        let goals = |case: &Self| case.solver.goals().temporary().map(<[Rule]>::to_vec);
        let same = same_problem(&saved.problem, &self.problem)?
            && same_rules(&goals(&saved)?, &goals(self)?)?;
        same.then_some(text).ok_or(CHANGED)
    }

    /// Checks the rules against the domain and the goals against the rules.
    pub fn from_json(text: &str) -> Result<Self> {
        let CaseFile { icosa, problem, solver, limit, workspace_limit } = read(text)?;
        let problem = problem.problem()?;
        let goals = solver.goals();
        goals.temporary()?;
        if goals.weighted() && !matches!(solver, Solver::Shared(_)) {
            return Err(invalid("only a shared clock accepts weights"));
        }
        goals.resolve(problem.domain(), problem.rules())?;
        Ok(Self { icosa, problem, solver, limit, workspace_limit })
    }
}

#[derive(serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct ScheduleFile {
    icosa: String,
    problem: ProblemFile,
    entries: Vec<EntryFile>,
    notes: Notes,
}

/// Coordinate k of `map` is level k. The other fields are sorted positions in it.
#[derive(serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct EntryFile {
    map: Relation,
    unordered: Vec<usize>,
    branches: Vec<usize>,
    tail: usize,
}

impl EntryFile {
    fn new(entry: &Entry) -> Result<Self> {
        let (unordered, branches) = (entry.unordered(), entry.branches().to_vec());
        Ok(Self { map: entry.map()?, unordered, branches, tail: entry.tail() })
    }

    fn entry(self) -> Result<Entry> {
        Entry::from_map(&self.map, &self.unordered, self.branches, self.tail)
    }
}

/// Whether two entries give every instance the same levels. A level in floor form stays one.
fn same_entry(saved: &Entry, entry: &Entry) -> Result<bool> {
    let explicit = |level: &Level| !level.value.variables().any(|x| matches!(x, Var::Temporary(_)));
    let mut levels = saved.levels().iter().zip(entry.levels());
    Ok((saved.branches(), saved.tail()) == (entry.branches(), entry.tail())
        && saved.unordered() == entry.unordered()
        && levels.all(|(a, b)| explicit(a) || !explicit(b))
        && saved.map()?.is_equal(&entry.map()?)?)
}

impl ScheduleFile {
    fn new(schedule: &Schedule) -> Result<Self> {
        if schedule.has_effects() {
            return Err(Error::Unsupported("schedule JSON cannot preserve bound effects"));
        }
        Ok(Self {
            icosa: VERSION.into(),
            problem: schedule.problem().clone().into(),
            entries: schedule.times().occupied().map(EntryFile::new).collect::<Result<_>>()?,
            notes: schedule.notes().clone(),
        })
    }

    fn matches(self, schedule: &Schedule) -> Result<bool> {
        if !same_problem(&self.problem.problem()?, schedule.problem())?
            || !same_notes(&self.notes, schedule.notes())?
        {
            return Ok(false);
        }
        for (file, entry) in self.entries.into_iter().zip(schedule.times().occupied()) {
            if !same_entry(&file.entry()?, entry)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn schedule(self) -> Result<Schedule> {
        let problem = self.problem.problem()?;
        let mut entries = Vec::with_capacity(self.entries.len());
        for file in self.entries {
            entries.push(file.entry()?);
        }
        Schedule::new(problem, Times::new(entries)?, self.notes)
    }
}

impl Schedule {
    /// The problem, the levels of every instance and the notes. Fails if reading the text
    /// would change them.
    pub fn to_json(&self) -> Result<String> {
        let text = write(&ScheduleFile::new(self)?)?;
        let saved: ScheduleFile = read(&text)?;
        saved.matches(self)?.then_some(text).ok_or(CHANGED)
    }

    /// Checks the schedule again, also when this library wrote the file.
    pub fn from_json(text: &str) -> Result<Self> {
        read::<ScheduleFile>(text)?.schedule()
    }
}
