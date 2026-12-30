//! Choose the searches of one affine solve and try them in order. A search that stalls or meets
//! a limit of its own gives way to the next one.
use super::{
    AffineOptions, Fusion, Kind, Solved,
    dense::{SPENT, fits},
    explain::{self, Next},
    links::{Link, required, restrict},
    stalled,
    state::{Pass, Solver, Start, gives_way},
};
use crate::algebra::{Side, Space};
use crate::name::Var;
use crate::{Cap, Error, Limit, Result, Set};
use std::collections::BTreeSet;

#[derive(Clone, Copy)]
enum Search {
    /// The first axis of every statement, if it meets every preference exactly.
    Unit,
    /// All coefficients of a row together.
    Dense,
    Components(Start),
}

impl Search {
    /// The name in a search report.
    fn strategy(self) -> &'static str {
        match self {
            Self::Dense => "model",
            Self::Components(Start::Separate) => "scalar",
            Self::Unit | Self::Components(_) => "directions",
        }
    }
}

/// The attempts that gave way.
#[derive(Default)]
struct Misses {
    /// The error of the last attempt, until the report has it.
    last: Option<Error>,
    /// The first limit.
    limit: Option<Limit>,
}

impl Misses {
    fn enter(&mut self, strategy: &'static str, merge: bool) {
        match self.last.take() {
            Some(error) => explain::transition(Some(&error), Next::Route(strategy, merge)),
            None => explain::route(strategy),
        }
    }

    fn record(&mut self, error: Error) {
        if let Error::Limit(reason) = error {
            self.limit.get_or_insert(reason);
        }
        self.last = Some(error);
    }

    /// A limit leaves more to try than a stall, so it decides the error.
    fn close(self, undecided: bool) -> Error {
        let error = self.last.expect("a search of a plan solves or fails");
        explain::transition(Some(&error), Next::Done);
        let limit = self.limit.or(undecided.then_some(Limit::cap(Cap::AffineRankBranches)));
        limit.map_or(error, Error::Limit)
    }
}

/// Find rows for `links`. If no search meets the required orders together with the preferences,
/// find rows for the orders alone and fit the preferences to their directions.
pub(super) fn solve(
    domain: &Set,
    links: Vec<Link>,
    opts: &AffineOptions,
    carry: bool,
) -> Result<Solved> {
    if opts.budget == 0 {
        return Err(Error::cap(Cap::AffineRows));
    }
    let dims: Vec<usize> = domain.spaces().map(Space::arity).collect();
    let mut solver = Solver::new(opts, carry);
    let mut misses = Misses::default();
    let relax = opts.fusion != Fusion::Joint && links.iter().any(|e| e.kind != Kind::Before);
    let searches = plan(domain, &dims, &links, opts, carry)?;
    if let Some(out) = solver.attempt(&dims, &links, &searches, !relax, &mut misses)? {
        return Ok(out);
    }
    if relax {
        let hard: Vec<Link> = required(&links).cloned().collect();
        let searches = plan(domain, &dims, &hard, opts, carry)?;
        if let Some(out) = solver.attempt(&dims, &hard, &searches, true, &mut misses)? {
            return solver.reprice(&dims, links, out);
        }
    }
    Err(misses.close(solver.undecided > 0))
}

/// The searches for `links` in order, and whether each one may merge.
fn plan(
    domain: &Set,
    dims: &[usize],
    links: &[Link],
    opts: &AffineOptions,
    carry: bool,
) -> Result<Vec<(Search, bool)>> {
    let model = [(Search::Unit, true), (Search::Dense, true)];
    let start = match opts.fusion {
        Fusion::Joint => return Ok(model.to_vec()),
        Fusion::Separate => Start::Separate,
        Fusion::Auto if !fits(dims, links) => Start::Automatic,
        // Named goals decide the fusion of two phases themselves.
        Fusion::Auto
            if !carry
                && opts.max_offset > 0
                && links.iter().all(|e| e.goal().is_none())
                && barrier(domain, links)? =>
        {
            Start::Separate
        }
        Fusion::Auto => Start::Fallback,
    };
    let first: &[_] = match start {
        Start::Separate => &[],
        Start::Automatic => &model[..1],
        Start::Fallback => &model[..],
    };
    let components = [true, false].map(|merge| (Search::Components(start), merge));
    Ok(first.iter().copied().chain(components).collect())
}

/// Whether every producer must precede every consumer, across the whole domain.
/// A partial product (including a pointwise pipeline) is no reason to cut.
fn barrier(domain: &Set, links: &[Link]) -> Result<bool> {
    let sources: BTreeSet<_> = required(links).map(|e| e.a).collect();
    let n = domain.spaces().len();
    if sources.is_empty() || sources.len() == n || required(links).any(|e| sources.contains(&e.b)) {
        return Ok(false);
    }
    if links.iter().any(|e| e.kind == Kind::Align) || domain.spaces().any(|s| s.arity() == 0) {
        return Ok(false);
    }
    let spaces: Vec<_> = domain.space_views().map(|(_, f)| f).collect();
    let mut complete = BTreeSet::new();
    for e in required(links) {
        let [a] = spaces[e.a].clauses() else { return Ok(false) };
        let target = crate::algebra::rename(spaces[e.b], Side::Input, Side::Output);
        let [b] = target.clauses() else { return Ok(false) };
        let covered = |a_test: &crate::solver::Atom| {
            !a_test.0.variables().any(Var::is_local) && (a.contains(a_test) || b.contains(a_test))
        };
        if e.pairs.clauses().iter().any(|row| row.iter().all(covered)) && e.pairs.occupied()? {
            complete.insert((e.a, e.b));
        }
    }
    Ok(complete.len() == sources.len() * (n - sources.len()))
}

impl Solver<'_> {
    /// The rows of the first search that finds any. `last`: nothing follows these searches.
    fn attempt(
        &mut self,
        dims: &[usize],
        links: &[Link],
        searches: &[(Search, bool)],
        last: bool,
        misses: &mut Misses,
    ) -> Result<Option<Solved>> {
        let (mut failed, mut spent) = (false, false);
        self.merged = false;
        for (i, &(search, merge)) in searches.iter().enumerate() {
            let last = last && i + 1 == searches.len();
            let differs = merge || self.merged || last && self.undecided > 0;
            if !differs {
                continue;
            }
            misses.enter(search.strategy(), merge);
            let result = match search {
                Search::Unit => self.unit(dims, links),
                Search::Dense => self.dense(dims, links, last),
                Search::Components(start) => {
                    let pass = Pass { merge, modelled: failed || (spent && !last), last };
                    self.components(dims, links.to_vec(), start, pass).map(Some)
                }
            };
            match (result, search) {
                (Ok(Some(out)), _) => return Ok(Some(out)),
                (Ok(None), Search::Dense) => {
                    spent = true;
                    misses.record(stalled(SPENT, links));
                }
                (Ok(None), _) => {}
                (Err(error), _) if gives_way(&error) => {
                    failed |= matches!(search, Search::Dense);
                    misses.record(error);
                }
                (Err(error), _) => return Err(error),
            }
        }
        Ok(None)
    }

    fn components(
        &mut self,
        dims: &[usize],
        mut links: Vec<Link>,
        start: Start,
        mut pass: Pass,
    ) -> Result<Solved> {
        let (count, named) = (links.len(), links.iter().any(|e| e.goal().is_some()));
        restrict(&mut links, &[])?;
        // The dense model can succeed once the links without pairs are gone.
        pass.modelled &= links.len() == count;
        if named {
            self.weighted(dims, links, start, pass)
        } else {
            self.solve(dims, links, start, pass)
        }
    }
}
