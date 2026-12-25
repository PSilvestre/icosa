//! Choose a solver by value or by name. Every solver returns a checked schedule.
mod file;
use super::pluto::{self, Pluto, Rows};
use super::{Goals, Problem, Schedule, SharedOptions, explain};
use crate::{Error, Result, invalid, runtime};
pub use file::Case;
pub(in crate::schedule) use file::ProblemFile;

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
    /// Prioritize carrying whole dependence pieces at each row. It scores soft rules only in
    /// explicit tiers, and rejects [`Goals::near`] and [`Goals::align`] without them.
    Feautrier(Pluto),
    /// Pluto, then Feautrier only on [`Error::Stalled`]. Each search has its own budget.
    /// A [`crate::Request`] bounds the total work of both. The second search ignores the soft
    /// rules that are not in a tier.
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
    pub fn budget(&self) -> usize {
        match self {
            Self::Pluto(options) | Self::Feautrier(options) | Self::Auto(options) => options.budget,
            Self::Shared(options) => options.budget,
        }
    }

    pub fn budget_mut(&mut self) -> &mut usize {
        match self {
            Self::Pluto(options) | Self::Feautrier(options) | Self::Auto(options) => {
                &mut options.budget
            }
            Self::Shared(options) => &mut options.budget,
        }
    }

    /// Reject goals that this solver cannot score.
    fn check_goals(&self) -> Result<()> {
        let goals = self.goals();
        if goals.weighted() && !matches!(self, Self::Shared(_)) {
            return Err(invalid("only a shared clock accepts weights"));
        }
        let preferred = !goals.temporary()?.is_empty();
        if preferred && !goals.explicit() && matches!(self, Self::Feautrier(_)) {
            return Err(invalid("feautrier needs a tier that lists the near or align goal"));
        }
        Ok(())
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
        explain::search(Some(solver.name()), || {
            solver.check_goals()?;
            match solver {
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
            }
        })
    }
}
