//! Keep the original read and location together during flow analysis.
use crate::algebra::space::endpoint;
use crate::algebra::{Pieces, Relation, Set, Side, Union, aligned};
use crate::name::Var;
use crate::{Result, invalid};
use std::collections::BTreeMap;

/// A wrapped relation that also checks a filtered subset against its original pairs.
#[derive(Clone, Debug)]
pub struct Wrapped {
    set: Set,
}

impl Wrapped {
    pub fn new(relation: &Relation) -> Result<Self> {
        Ok(Self { set: relation.wrap()? })
    }

    pub fn set(&self) -> &Set {
        &self.set
    }

    /// Restore the original endpoints only if every selected pair was present.
    pub fn unwrap(&self, subset: &Set) -> Result<Relation> {
        if !subset.is_subset(&self.set)? {
            return Err(invalid("outside wrapped space"));
        }
        let mut out = subset.unpack(Some(&self.set))?;
        out.include_parameters(&self.set.1);
        Ok(out)
    }

    pub(super) fn missing(&self, reads: &Relation, writers: &Relation) -> Result<Relation> {
        reads.difference(&self.unwrap(&writers.domain()?)?)
    }

    pub(super) fn sources(&self, writers: &Relation) -> Result<Relation> {
        writers.restrict_range(&self.set)
    }

    // Read sites -> writes of the same location at the events that `order`
    // relates to the reader. Keep both the read site and the precise location
    // in the join key.
    pub(super) fn candidates(&self, writes: &Relation, order: &Relation) -> Result<Relation> {
        let mut visits = crate::runtime::Traversal::default();
        let mut by_cell = BTreeMap::<_, Vec<_>>::new();
        for ((writer, cell), write) in &writes.0 {
            visits.step()?;
            by_cell.entry(cell).or_default().push((writer, write));
        }
        let mut out = Union(Pieces::new(), aligned(&aligned(&self.set.1, &writes.1), &order.1));
        if order.0.is_empty() {
            return Ok(out);
        }
        let probes = self.set.0.len().saturating_mul(writes.0.len());
        let related = crate::algebra::lookup(&order.0, probes)?;
        for (space, read) in &self.set.0 {
            visits.step()?;
            let (reader, location) = space.parts().expect("wrapped access");
            let Some(sources) = by_cell.get(location) else { continue };
            for &(writer, write) in sources {
                visits.step()?;
                let key = (reader.clone(), writer.clone());
                let Some(related) = related(&key) else { continue };
                let access = write.rename(|x| match x {
                    Var::Input(i) => Var::Output(i),
                    Var::Output(i) => Side::Input.var(reader.arity() + usize::from(i)),
                    _ => x,
                });
                out.0.insert((space.clone(), writer.clone()), read.and(related)?.and(&access)?);
            }
        }
        Ok(out)
    }
}

impl Relation {
    /// Keep the reader of the wrapped access on `side` and project out its location.
    pub(super) fn project_access(&self, side: Side) -> Result<Self> {
        self.map_pieces(|pair, f| {
            let access = endpoint(pair, side);
            let (reader, _) = access.parts().ok_or_else(|| invalid("expected wrapped access"))?;
            let projected = f.clone().project(side.vars(access.arity()).skip(reader.arity()))?;
            let other = endpoint(pair, side.opposite()).clone();
            let key =
                if side == Side::Input { (reader.clone(), other) } else { (other, reader.clone()) };
            Ok((key, projected))
        })
    }
}
