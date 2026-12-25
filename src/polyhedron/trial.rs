//! Isolated replays for diagnosing a phase without dispatching a solver query.
use super::{
    Int, Matrix, Polyhedron, Result, bounded, finite::FiniteSeries, invalid, projection, width,
};

#[derive(Clone, Copy)]
pub enum Probe<'a> {
    /// Count occupied dyadic cells for independent primitive columns.
    Cells(&'a Matrix),
    /// Visit every chamber down to one hidden coordinate without products.
    Geometry(&'a Polyhedron, usize),
    /// Check a prescribed height and one witness over the single empty key.
    Heights(&'a Polyhedron, bool),
    /// Project trailing coordinates with a full or early height filter.
    Products(&'a Polyhedron, usize, bool),
    /// Check the union of two injective images against their known support.
    Slices {
        pieces: [&'a Polyhedron; 2],
        map: &'a Matrix,
        support: &'a Polyhedron,
        axes: &'a [usize],
    },
}

fn bounded_input(p: &Polyhedron) -> Result<()> {
    match bounded::classify(p)? {
        bounded::Domain::Bounded => Ok(()),
        _ => Err(invalid("expected a nonempty bounded trial input")),
    }
}

fn slice(p: &Polyhedron, map: &Matrix) -> Result<FiniteSeries> {
    bounded_input(p)?;
    let Some((part, affine)) = p.restrict(map)? else {
        return Ok(FiniteSeries::empty(map.shape().0));
    };
    let (lift, embedding) = bounded::adapt(&part, &affine)?;
    if lift.dim + 1 != embedding.shape().1 {
        return Err(invalid("slice not injective"));
    }
    FiniteSeries::points(&lift)?.push(&embedding)
}

fn united(pieces: [&Polyhedron; 2], map: &Matrix, support: &Polyhedron) -> Result<FiniteSeries> {
    let a = slice(pieces[0], map)?;
    let b = slice(pieces[1], map)?;
    if crate::projection_reference::checking() {
        for axes in [&[][..], &[0]] {
            if axes.len() > map.shape().0 {
                break;
            }
            let raw = a.moment(axes)? + b.moment(axes)?;
            record!(|s| s.raw_moments.push(raw));
        }
    }
    let union = a.union(&b)?;
    bounded_input(support)?;
    if support.dim != map.shape().0 + 1 {
        return Err(invalid("wrong slice output dimension"));
    }
    let expected = FiniteSeries::one_hidden(support, false)?;
    if !union.same(&expected)? {
        return Err(invalid("slice union differs from independent image"));
    }
    Ok(union)
}

pub fn replay(probe: Probe<'_>) -> Result<Int> {
    match probe {
        Probe::Cells(rays) => width::occupied(rays).map(Int::from),
        Probe::Geometry(p, visible) => {
            bounded_input(p)?;
            if visible > p.dim {
                return Err(invalid("too many key coordinates"));
            }
            projection::leaves(p, visible).map(Int::from)
        }
        Probe::Heights(p, early) => {
            bounded_input(p)?;
            if p.dim != 2 {
                return Err(invalid("expected one trial height and one witness"));
            }
            let count = FiniteSeries::one_hidden(p, true)?.filter(8, early)?.moment(&[])?;
            if count > Int::from(1) {
                return Err(invalid("trial height exceeds the gap bound"));
            }
            Ok(count)
        }
        Probe::Products(p, visible, early) => {
            bounded_input(p)?;
            projection::project(p, visible, early)?.moment(&[])
        }
        Probe::Slices { pieces, map, support, axes } => united(pieces, map, support)?.moment(axes),
    }
}
