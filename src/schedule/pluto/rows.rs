//! Affine rows as the levels of a schedule.
use super::Hyperplane;
use crate::algebra::Side;
use crate::name::Var;
use crate::schedule::{Band, Level, Notes, Problem, Schedule, Times};
use crate::{Name, Result, Values, invalid};
use std::collections::BTreeMap;

impl From<&Hyperplane> for Level {
    fn from(plane: &Hyperplane) -> Self {
        Self::new(plane.expression(Side::Input))
    }
}

/// The plane of an affine level over `arity` coordinates, if its coefficients fit.
fn plane(level: &Level, arity: usize) -> Option<Hyperplane> {
    let value = level.affine()?;
    let mut coefficients = vec![0; arity];
    let mut parameters = Values::new();
    for (x, c) in value.iter() {
        if let Var::Parameter(name) = x {
            parameters.insert(name, c.clone());
        } else {
            *coefficients.get_mut(Side::Input.index(x)?)? = i64::try_from(c).ok()?;
        }
    }
    let offset = i64::try_from(value.intercept()).ok()?;
    Some(Hyperplane { coefficients, offset, parameters })
}

impl Schedule {
    /// Check affine rows. Each row names every statement. Each index in `starts` begins a band
    /// of permutable rows. `ranks` orders statements whose rows all tie.
    ///
    /// The rows alone must order the required instances of one statement.
    /// Distinct instances that tie on every row give an [`Error::Violation`](crate::Error)
    /// with `unordered` set. A reversed pair or a required pair of one instance
    /// with itself leaves it clear.
    pub fn from_rows(
        problem: Problem,
        rows: &[BTreeMap<Name, Hyperplane>],
        starts: &[usize],
        ranks: &BTreeMap<Name, usize>,
    ) -> Result<Self> {
        let (domain, ids) = (problem.domain(), &problem.0.ids);
        let mut planes = Vec::with_capacity(rows.len());
        for row in rows {
            if !row.keys().eq(ids.keys()) {
                return Err(invalid("each row needs exactly the statements of the domain"));
            }
            let indexed: Vec<_> = domain.spaces().map(|s| &row[&s.name()]).collect();
            if domain.spaces().zip(&indexed).any(|(s, p)| p.coefficients.len() != s.arity()) {
                return Err(invalid("hyperplane arity differs from its statement"));
            }
            planes.push(indexed);
        }
        let bands = bands(starts, rows.len())?;
        if !ranks.keys().eq(ids.keys()) {
            return Err(invalid("ranks need each statement once with distinct values"));
        }
        let ranks: Vec<_> = domain.spaces().map(|s| ranks[&s.name()]).collect();
        checked(problem, &planes, bands, &ranks)
    }

    /// The levels before the tail as affine rows, keyed by statement. `None` if a statement has
    /// several entries, or if a level is a branch, a floor, unordered or beyond `i64`.
    pub fn rows(&self) -> Option<Vec<BTreeMap<Name, Hyperplane>>> {
        let depth = self.times().entries().next()?.tail();
        let mut rows = vec![BTreeMap::new(); depth];
        for group in self.times().groups() {
            let [entry] = group else { return None };
            let space = entry.space();
            if entry.tail() != depth || !entry.branches().is_empty() {
                return None;
            }
            for (row, level) in rows.iter_mut().zip(entry.levels()) {
                if level.unordered {
                    return None;
                }
                row.insert(space.name(), plane(level, space.arity())?);
            }
        }
        Some(rows)
    }
}

pub(super) fn bands(starts: &[usize], depth: usize) -> Result<Vec<Band>> {
    if starts.windows(2).any(|w| w[0] >= w[1])
        || (depth != 0 && starts.first() != Some(&0))
        || starts.iter().any(|&s| s >= depth)
    {
        return Err(invalid("band starts must increase from 0 within the rows"));
    }
    let ends = starts.iter().copied().skip(1).chain([depth]);
    let bands = starts.iter().zip(ends).map(|(&start, end)| Band {
        levels: start..end,
        permutable: true,
        ..Band::default()
    });
    Ok(bands.collect())
}

pub(super) fn checked(
    problem: Problem,
    rows: &[Vec<impl std::borrow::Borrow<Hyperplane>>],
    bands: Vec<Band>,
    ranks: &[usize],
) -> Result<Schedule> {
    let domain = problem.domain();
    let mut ranked: Vec<_> =
        domain.spaces().zip(ranks).map(|(s, &rank)| (rank, s.name())).collect();
    ranked.sort_unstable_by_key(|&(rank, _)| rank);
    if ranks.len() != domain.spaces().len() || ranked.windows(2).any(|w| w[0].0 == w[1].0) {
        return Err(invalid("ranks need each statement once with distinct values"));
    }
    let times = Times::whole(domain, |i, _| {
        let levels = rows.iter().map(|row| Level::from(row[i].borrow()));
        (levels.chain([Level::constant(ranks[i])]).collect(), rows.len())
    })?;
    let order = ranked.into_iter().map(|(_, name)| name).collect();
    let notes = Notes { order, bands, ..Notes::default() };
    Schedule::checked(problem, times, notes, false)
}
