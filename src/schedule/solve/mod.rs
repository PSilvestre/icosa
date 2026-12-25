//! Choose a solver by value or by name. Every solver returns a checked schedule.
mod file;
use super::explain::{self, Next};
use super::goals::Resolved;
use super::pluto::{self, AffineOptions, Rows};
use super::{Goals, Problem, Schedule, SharedOptions};
use crate::{Error, Result, invalid, runtime};
pub use file::Case;

/// A solver with its goals, limits and options.
///
/// Files, the command line and Python name a solver `pluto`, `feautrier`, `auto` or `shared`.
#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
#[serde(rename_all = "snake_case")]
#[non_exhaustive]
pub enum Solver {
    /// Statement-specific affine rows grouped into permutable bands. Greedy row selection can
    /// stall even if a different prefix would succeed.
    Pluto(AffineOptions),
    /// Prioritize carrying whole dependence pieces at each row. It scores soft rules only in
    /// explicit tiers, and rejects [`Goals::near`] and [`Goals::align`] without them.
    Feautrier(AffineOptions),
    /// Pluto, then Feautrier if Pluto stalls or meets a limit of its own. Each search has its
    /// own budget. A [`crate::Request`] bounds both, so its limits end the solve. The second
    /// search ignores the soft rules that are not in a tier.
    Auto(AffineOptions),
    /// One common slope with an offset per statement. [`Error::Exhausted`] rules out only
    /// the selected family.
    Shared(SharedOptions),
}

impl Default for Solver {
    fn default() -> Self {
        Self::Pluto(AffineOptions::default())
    }
}

impl Solver {
    /// Default options of `pluto`, `feautrier`, `auto` or `shared`.
    pub fn named(name: &str) -> Result<Self> {
        Ok(match name {
            "pluto" => Self::Pluto(AffineOptions::default()),
            "feautrier" => Self::Feautrier(AffineOptions::default()),
            "auto" => Self::Auto(AffineOptions::default()),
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
        let preferred = !goals.temporary()?.is_empty();
        if preferred && !goals.explicit() && matches!(self, Self::Feautrier(_)) {
            return Err(invalid("feautrier needs a tier that lists the near or align goal"));
        }
        Ok(())
    }

    /// The scored rules of `problem`.
    fn resolve(&self, problem: &Problem) -> Result<Resolved> {
        self.check_goals()?;
        match self {
            Self::Shared(options) => problem.shared_goals(options),
            Self::Pluto(_) | Self::Feautrier(_) | Self::Auto(_) => {
                self.goals().resolve(problem.domain(), problem.rules())
            }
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
    /// use icosa::{AffineOptions, Goals, Problem, Solver};
    /// let domain = "{ A[i] : 0 <= i < 4; B[] }".parse()?;
    /// let edges = "{ A[i] -> A[i+1] }".parse()?;
    /// let problem = Problem::from_dependencies(domain, edges)?;
    /// let goals = Goals::new().near("{ A[3] -> B[] }".parse()?).tie_break(["A", "B"]);
    /// let options = AffineOptions { goals, ..Default::default() };
    /// let schedule = problem.solve(&Solver::Pluto(options))?;
    /// assert!(schedule.map()?.is_injective()?);
    /// # Ok::<(), icosa::Error>(())
    /// ```
    pub fn solve(&self, solver: &Solver) -> Result<Schedule> {
        explain::search(Some(solver.name()), || {
            solver.check_goals()?;
            match solver {
                Solver::Pluto(options) => pluto::synthesize(self, options, Rows::Pluto),
                Solver::Feautrier(options) => pluto::synthesize(self, options, Rows::Feautrier),
                Solver::Auto(options) => self.automatic(options),
                Solver::Shared(options) => self.shared(options),
            }
        })
    }

    fn automatic(&self, options: &AffineOptions) -> Result<Schedule> {
        let first = match pluto::synthesize(self, options, Rows::Pluto) {
            Err(error) if open(&error) => error,
            result => return result,
        };
        runtime::check()?;
        explain::transition(Some(&first), Next::Solver("feautrier"));
        let second = pluto::synthesize(self, options, Rows::Feautrier);
        if let Err(error @ Error::Stalled) = &second {
            // A limit leaves more to try than a stall, so it decides the error.
            explain::transition(Some(error), Next::Done);
            return Err(first);
        }
        second
    }
}

/// Whether another search under the same request can still find a schedule.
fn open(error: &Error) -> bool {
    match error {
        Error::Stalled => true,
        Error::Limit(reason) => !reason.is_request_resource(),
        _ => false,
    }
}
