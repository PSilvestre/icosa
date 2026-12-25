//! Choose a solver by value or by name. Every solver returns a checked schedule.
mod file;
use super::pluto::{self, Pluto, Rows};
use super::{Goals, Problem, Schedule, SharedOptions, explain};
use crate::{Error, Name, Result, invalid, runtime};
pub use file::Case;
pub(in crate::schedule) use file::{ProblemFile, read};
use serde::Deserialize;
use serde::de::{Deserializer, Error as _, MapAccess, Visitor};
use std::collections::BTreeMap;
use std::marker::PhantomData;

/// A solver with its goals, limits and options.
///
/// Files, the command line and Python name a solver `pluto`, `feautrier`, `auto` or `shared`.
#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
#[serde(rename_all = "snake_case")]
#[non_exhaustive]
pub enum Solver {
    /// Statement-specific affine rows grouped into permutable bands. Greedy row selection can
    /// stall even if a different prefix would succeed.
    Pluto(Pluto),
    /// Prioritize carrying whole dependence pieces at each row.
    Feautrier(Pluto),
    /// Pluto, then Feautrier only on [`Error::Stalled`]. Each search has its own budget.
    /// A [`crate::Request`] bounds the total work of both.
    Auto(Pluto),
    /// One common slope with an offset per statement. [`Error::Exhausted`] rules out only
    /// the selected family.
    Shared(SharedOptions),
}

impl Default for Solver {
    fn default() -> Self {
        Self::Pluto(Pluto::default())
    }
}

impl Solver {
    /// Default options of `pluto`, `feautrier`, `auto` or `shared`.
    pub fn named(name: &str) -> Result<Self> {
        Ok(match name {
            "pluto" => Self::Pluto(Pluto::default()),
            "feautrier" => Self::Feautrier(Pluto::default()),
            "auto" => Self::Auto(Pluto::default()),
            "shared" => Self::Shared(SharedOptions::default()),
            _ => return Err(invalid(format!("unknown scheduler {name}"))),
        })
    }

    pub fn name(&self) -> &'static str {
        match self {
            Self::Pluto(_) => "pluto",
            Self::Feautrier(_) => "feautrier",
            Self::Auto(_) => "auto",
            Self::Shared(_) => "shared",
        }
    }

    pub fn goals(&self) -> &Goals {
        match self {
            Self::Pluto(options) | Self::Feautrier(options) | Self::Auto(options) => &options.goals,
            Self::Shared(options) => &options.goals,
        }
    }

    pub fn goals_mut(&mut self) -> &mut Goals {
        match self {
            Self::Pluto(options) | Self::Feautrier(options) | Self::Auto(options) => {
                &mut options.goals
            }
            Self::Shared(options) => &mut options.goals,
        }
    }

    /// The search budget of each solver that runs.
    pub fn budget_mut(&mut self) -> &mut usize {
        match self {
            Self::Pluto(options) | Self::Feautrier(options) | Self::Auto(options) => {
                &mut options.budget
            }
            Self::Shared(options) => &mut options.budget,
        }
    }
}

impl Problem {
    /// Solve with the selected settings, checking the result against the original hard rules.
    ///
    /// On [`Error::Stalled`], try [`Solver::Auto`] or investigate the constraints with
    /// [`Self::analyze_cycle`]. A limit leaves the question undecided.
    ///
    /// ```
    /// use icosa::{Goals, Pluto, Problem, Solver};
    /// let domain = "{ A[i] : 0 <= i < 4; B[] }".parse()?;
    /// let edges = "{ A[i] -> A[i+1] }".parse()?;
    /// let problem = Problem::from_dependencies(domain, edges)?;
    /// let goals = Goals::new().near("{ A[3] -> B[] }".parse()?).tie_break(["A", "B"]);
    /// let schedule = problem.solve(&Solver::Pluto(Pluto { goals, ..Default::default() }))?;
    /// assert!(schedule.map()?.is_injective()?);
    /// # Ok::<(), icosa::Error>(())
    /// ```
    pub fn solve(&self, solver: &Solver) -> Result<Schedule> {
        explain::search(Some(solver.name()), || match solver {
            Solver::Pluto(options) => pluto::synthesize(self, options, Rows::Pluto),
            Solver::Feautrier(options) => pluto::synthesize(self, options, Rows::Feautrier),
            Solver::Auto(options) => match pluto::synthesize(self, options, Rows::Pluto) {
                Err(Error::Stalled) => {
                    runtime::check()?;
                    let next = explain::Next::Solver("feautrier");
                    explain::transition(Some(&Error::Stalled), next);
                    pluto::synthesize(self, options, Rows::Feautrier)
                }
                result => result,
            },
            Solver::Shared(options) => self.shared(options),
        })
    }
}

/// Read a JSON object keyed by name. An empty or repeated name is an error.
pub(in crate::schedule) fn named<'de, T: Deserialize<'de>, D: Deserializer<'de>>(
    input: D,
) -> std::result::Result<BTreeMap<Name, T>, D::Error> {
    struct Named<T>(PhantomData<T>);
    impl<'de, T: Deserialize<'de>> Visitor<'de> for Named<T> {
        type Value = BTreeMap<Name, T>;
        fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            f.write_str("an object keyed by name")
        }
        fn visit_map<A: MapAccess<'de>>(
            self,
            mut entries: A,
        ) -> std::result::Result<Self::Value, A::Error> {
            let mut output = BTreeMap::new();
            while let Some((name, item)) = entries.next_entry::<Name, T>()? {
                if name == Name::ANONYMOUS || output.insert(name, item).is_some() {
                    return Err(A::Error::custom(format!("empty or repeated name '{name}'")));
                }
            }
            Ok(output)
        }
    }
    input.deserialize_map(Named(PhantomData))
}

pub(in crate::schedule) fn capacity<'de, D: Deserializer<'de>>(
    input: D,
) -> std::result::Result<Option<u128>, D::Error> {
    Option::<String>::deserialize(input)?.map(|s| s.parse().map_err(D::Error::custom)).transpose()
}

pub(in crate::schedule) fn decimal<S: serde::Serializer>(
    n: &u128,
    out: S,
) -> std::result::Result<S::Ok, S::Error> {
    out.collect_str(n)
}
