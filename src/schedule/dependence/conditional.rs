//! Band-local conditional validity. Each tag groups a condition with its
//! adjacent validity edges. Different access tags never activate each other.
use crate::schedule::{Edit, Problem, Rule, Schedule, Solver, Times, inside};
use crate::{Error, Name, Relation, Result, Set, invalid};
use std::collections::{BTreeMap, BTreeSet};

/// Edges have statement instances as endpoints. Use a distinct tag for each
/// access group. A condition ends where a validity edge begins, or vice versa.
#[derive(Clone, Debug)]
pub struct Conditional {
    pub tag: Name,
    pub condition: Relation,
    pub validity: Relation,
}

/// Retains the obligations across edits, including currently inactive edges.
#[derive(Debug)]
pub struct Checked<'a> {
    schedule: Schedule,
    guards: &'a [Conditional],
}

impl Checked<'_> {
    /// Only expose queries and the final serialization. Further transforms
    /// go through edit so they cannot discard a pending guard.
    pub fn guarantees(&self, pairs: &Relation) -> Result<bool> {
        self.schedule.guarantees(pairs)
    }

    pub fn schedule_map(&self) -> Result<Relation> {
        self.schedule.map()
    }

    pub fn rust(&self) -> Result<String> {
        self.schedule.rust()
    }

    pub fn edit(&self, edits: &[Edit]) -> Result<Self> {
        let schedule = self.schedule.edit(edits)?;
        check_guards(schedule.problem(), &schedule, self.guards)?;
        Ok(Self { schedule, ..*self })
    }
}

/// Check original unconditional edges and each obligation carried by a band.
pub fn check(problem: &Problem, schedule: &Schedule, guards: &[Conditional]) -> Result<()> {
    schedule.check(problem)?;
    check_guards(problem, schedule, guards)
}

/// Try the unguarded schedule first. If a band violates a guard, retry
/// with all adjacent edges mandatory. Failure of that stronger search is
/// a stall, never evidence of a cycle in the original problem.
pub fn solve<'a>(
    problem: &Problem,
    solver: &Solver,
    guards: &'a [Conditional],
) -> Result<Checked<'a>> {
    // The result exposes only its serial execution, so its last ties also carry conditions.
    let mut schedule = problem.solve(solver)?.serial();
    match check_guards(problem, &schedule, guards) {
        Ok(()) => (),
        Err(Error::Violation { .. }) => {
            let mut rules = problem.rules().to_vec();
            for group in guards {
                rules.push(Rule::before(group.tag, adjacent(&group.condition, &group.validity)?));
            }
            let stronger = Problem::new(problem.domain().clone(), rules)?;
            let retry = stronger.solve(solver).map_err(|error| match error {
                Error::Cycle(_) | Error::Exhausted => Error::Stalled,
                other => other,
            })?;
            let retry = retry.serial();
            let (times, notes) = (retry.times().clone(), retry.notes().clone());
            schedule = Schedule::new(problem.clone(), times, notes)?;
            check_guards(problem, &schedule, guards)?;
        }
        Err(error) => return Err(error),
    }
    Ok(Checked { schedule, guards })
}

fn adjacent(changed: &Relation, pending: &Relation) -> Result<Relation> {
    Ok(pending
        .restrict_domain(&changed.range()?)?
        .union(&pending.restrict_range(&changed.domain()?)?))
}

fn check_guards(problem: &Problem, schedule: &Schedule, guards: &[Conditional]) -> Result<()> {
    let mut names = problem.rules().iter().map(Rule::name).collect::<BTreeSet<_>>();
    let bands = bands(schedule);
    let serial = schedule.serial();
    let mut rules = Vec::new();
    for group in guards {
        if group.tag == Name::ANONYMOUS || !names.insert(group.tag) {
            return Err(invalid("empty or duplicate conditional tag"));
        }
        for edges in [&group.condition, &group.validity] {
            inside(problem.domain(), edges, "conditional edge outside domain")?;
        }
        rules.push(Rule::before(group.tag, activated(group, serial.times(), &bands)?));
    }
    schedule.check(&Problem::new(problem.domain().clone(), rules)?)
}

/// The start and end of a band, with the instances whose levels it holds.
type Bands = BTreeMap<(usize, usize), Set>;

/// Cut the levels of each entry into bands. A branch is a band of its own and so is the tail,
/// where a missing level is zero. Levels between them without a noted band form one band.
fn bands(schedule: &Schedule) -> Bands {
    let width = schedule.times().entries().map(|entry| entry.levels().len()).max();
    let mut bands = BTreeMap::<_, Vec<Set>>::new();
    for entry in schedule.times().entries() {
        let path = entry.path();
        let mut cuts = BTreeSet::from([0, entry.tail(), width.unwrap_or(0)]);
        cuts.extend(entry.branches().iter().flat_map(|&branch| [branch, branch + 1]));
        let noted = schedule.notes().bands.iter().filter(|band| path.starts_with(&band.path));
        cuts.extend(noted.flat_map(|band| [band.levels.start, band.levels.end]));
        for band in cuts.iter().copied().zip(cuts.iter().copied().skip(1)) {
            bands.entry(band).or_default().push(entry.active());
        }
    }
    bands.into_iter().map(|(band, active)| (band, active.into_iter().collect())).collect()
}

/// The pairs of `edges` with equal values on the first levels, for each depth in `cuts`.
fn ties(
    edges: &Relation,
    order: &Times,
    cuts: &BTreeSet<usize>,
) -> Result<BTreeMap<usize, Relation>> {
    let mut tied = edges.clone();
    let mut levels = BTreeMap::new();
    for &depth in cuts {
        let backward = order.ordered(&tied.reverse(), Some(depth))?.reverse();
        tied = tied.difference(&order.ordered(&tied, Some(depth))?.union(&backward))?;
        levels.insert(depth, tied.clone());
    }
    Ok(levels)
}

/// The validity edges next to a condition edge that some band carries. Outer levels separate
/// neither edge. Instances that tie on every level activate nothing.
fn activated(group: &Conditional, serial: &Times, bands: &Bands) -> Result<Relation> {
    let cuts = bands.keys().flat_map(|&(start, end)| [start, end]).collect();
    let condition = ties(&group.condition, serial, &cuts)?;
    let validity = ties(&group.validity, serial, &cuts)?;
    let active = bands.iter().map(|((start, end), instances)| {
        let entered = condition[start].restrict_domain(instances)?;
        adjacent(&entered.difference(&condition[end])?, &validity[start])
    });
    active.collect()
}
