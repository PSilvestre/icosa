//! Keep quotient witnesses in the integer problem until after convexification.
use super::{Affine, Atom, Formula, linear::lower};
use crate::{Polyhedron, Result};

impl Formula {
    pub(crate) fn integer_hull(&self) -> Result<Self> {
        let mut vars: Vec<_> = self.names().into_iter().filter(|x| !x.is_local()).collect();
        let visible = vars.len();
        let clauses = self.clauses().iter().map(|row| {
            vars.truncate(visible);
            vars.extend(super::locals(row));
            lower(row, &vars)
        });
        let hull = Polyhedron::projected_hull(visible, clauses)?;
        // The visible variables come first.
        let facets = hull.rows().iter();
        Ok(Self::all(facets.map(|row| Atom::ge(Affine::from_row(row, vars.iter().copied())))))
    }
}
