//! The serial order of a checked clock at one binding.
use super::Binding;
use super::binding::find;
use crate::traverse;
use icosa::algebra::Index;
use icosa::runtime::Workspace;
use icosa::schedule::{Entry, Level, Times};
use icosa::{Error, Int, Point, Relation, Result, Space, Values};
use num_traits::{One, Signed};

/// How to find the levels of the instances of one statement.
enum Levels<'a> {
    /// Forms of the coordinates and parameters, for every instance.
    Forms(&'a [Level]),
    /// Maps of entries that divide the instances or define temporaries.
    Maps(Vec<Relation>),
}

impl<'a> Levels<'a> {
    /// `entries` are those of one statement.
    fn new(entries: &[&'a Entry]) -> Result<Self> {
        if let [entry] = *entries
            && is_explicit(entry)
        {
            return Ok(Self::Forms(entry.levels()));
        }
        Ok(Self::Maps(entries.iter().map(|entry| entry.map()).collect::<Result<_>>()?))
    }

    /// Write the levels of `points`, all instances of the statement at `case`, to one row of
    /// `width` values each.
    fn write(
        &self,
        case: &Binding,
        points: &[Point],
        rows: &mut [Int],
        width: usize,
    ) -> Result<()> {
        match self {
            Self::Forms(levels) => {
                for (point, row) in points.iter().zip(rows.chunks_exact_mut(width)) {
                    for (level, slot) in levels.iter().zip(row) {
                        *slot = value(level, &point.coordinates, &case.parameters)?;
                    }
                }
            }
            Self::Maps(maps) => {
                for map in maps {
                    for (point, time) in map.pairs(&case.parameters, case.limit)? {
                        let row = rows[find(points, &point) * width..].iter_mut();
                        row.zip(time.coordinates).for_each(|(slot, value)| *slot = value);
                    }
                }
            }
        }
        Ok(())
    }
}

/// The times of one schedule, ready for many bindings.
pub(super) struct Evaluator<'a> {
    /// In space order.
    statements: Vec<(&'a Space, Levels<'a>)>,
    /// Levels per instance, at least one. An absent level is zero.
    width: usize,
    /// The arrays of one execution at the largest binding.
    _space: Workspace,
}

/// All instances of one binding in the order of a clock.
pub(super) struct Execution {
    /// The instance at each position.
    pub(super) instances: Vec<usize>,
    /// The position of each instance.
    pub(super) positions: Vec<usize>,
    /// The first level of each instance.
    ticks: Vec<Int>,
}

impl<'a> Evaluator<'a> {
    /// `times` cover every instance of `cases` and leave no two of them tied.
    pub(super) fn new(times: &'a Times, cases: &[Binding]) -> Result<Self> {
        let entries: Vec<&'a Entry> = times.entries().collect();
        let width = entries.iter().map(|entry| entry.levels().len()).max().unwrap_or(0).max(1);
        let groups = entries.chunk_by(|a, b| a.space() == b.space());
        let statements =
            groups.map(|group| -> Result<_> { Ok((group[0].space(), Levels::new(group)?)) });
        let statements = statements.collect::<Result<_>>()?;
        let count = cases.iter().map(|case| case.points.len()).max().unwrap_or(0);
        let mut space = Workspace::new()?;
        space.include::<Int>(count.saturating_mul(width.saturating_add(1)))?;
        space.include::<usize>(count.saturating_mul(2))?;
        Ok(Self { statements, width, _space: space })
    }

    pub(super) fn at(&self, case: &Binding) -> Result<Execution> {
        let rows = self.rows(case)?;
        let row = |i: usize| &rows[i * self.width..(i + 1) * self.width];
        let mut instances: Vec<_> = (0..case.points.len()).collect();
        // Each statement often comes in order already, which a stable sort uses.
        instances.sort_by(|&a, &b| row(a).cmp(row(b)));
        let mut positions = vec![0; instances.len()];
        for (position, &i) in instances.iter().enumerate() {
            positions[i] = position;
        }
        let ticks = rows.into_iter().step_by(self.width).collect();
        Ok(Execution { instances, positions, ticks })
    }

    /// The levels of all instances, one row each.
    fn rows(&self, case: &Binding) -> Result<Vec<Int>> {
        traverse(case.points.len())?;
        let mut rows = vec![Int::ZERO; case.points.len() * self.width];
        let mut start = 0;
        for points in case.points.chunk_by(|a, b| a.space == b.space) {
            let space = &points[0].space;
            let at = self.statements.binary_search_by(|(known, _)| (*known).cmp(space));
            let (_, levels) = &self.statements[at.expect("a clock covers the domain")];
            let end = start + points.len() * self.width;
            levels.write(case, points, &mut rows[start..end], self.width)?;
            start = end;
        }
        Ok(rows)
    }
}

impl Execution {
    /// The instances in order.
    pub(super) fn points(&self, case: &Binding) -> Vec<Point> {
        self.instances.iter().map(|&i| case.points[i].clone()).collect()
    }

    /// The largest distance between the ticks of a pair.
    pub(super) fn gap(&self, pairs: &[(usize, usize)]) -> Int {
        let apart = |&(a, b): &(usize, usize)| (&self.ticks[a] - &self.ticks[b]).abs();
        pairs.iter().map(apart).max().unwrap_or(Int::ZERO)
    }
}

/// Whether the levels read only coordinates and parameters.
fn is_explicit(entry: &Entry) -> bool {
    let mut terms = entry.levels().iter().flat_map(|level| Index::terms(&level.value));
    terms.all(|(index, _)| matches!(index, Index::Coordinate(_) | Index::Parameter(_)))
}

/// The value of an explicit level.
fn value(level: &Level, coordinates: &[Int], parameters: &Values) -> Result<Int> {
    let mut sum = level.value.intercept().clone();
    for (index, factor) in Index::terms(&level.value) {
        let x = match index {
            Index::Coordinate(axis) => &coordinates[usize::from(axis)],
            Index::Parameter(name) => {
                parameters.get(&name).ok_or_else(|| Error::Missing(name.to_string()))?
            }
            Index::Floor(_) | Index::Outer(_) => unreachable!("an explicit level reads {index:?}"),
        };
        sum += factor * x;
    }
    if level.divisor.is_one() {
        return Ok(sum);
    }
    // Division truncates, and the divisor is positive.
    let below = (&sum % &level.divisor).is_negative();
    let quotient = sum / &level.divisor;
    Ok(if below { quotient - 1 } else { quotient })
}
