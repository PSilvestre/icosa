//! Owned storage relations shared by the retention and execution tests.
use icosa::schedule::retention::{Pool, PreparedStorage, Retention, Storage};
use icosa::{Name, Relation, Result, Set};

/// The fields of [`Storage`]. Each pool is its name, allocations and capacity.
pub(crate) struct Layout {
    pub(crate) values: Set,
    pub(crate) acquires: Relation,
    pub(crate) holds: Relation,
    pub(crate) backing: Relation,
    pub(crate) bytes: Relation,
    pub(crate) pools: Vec<(Name, Set, Option<u128>)>,
}

impl Layout {
    pub(crate) fn prepare(&self) -> Result<PreparedStorage> {
        let pools: Vec<_> = self
            .pools
            .iter()
            .map(|&(name, ref allocations, capacity)| Pool {
                name,
                allocations: allocations.clone(),
                capacity,
            })
            .collect();
        Storage {
            values: self.values.clone(),
            acquires: self.acquires.clone(),
            holds: self.holds.clone(),
            backing: self.backing.clone(),
            bytes: self.bytes.clone(),
            pools,
        }
        .prepare()
    }

    pub(crate) fn at(&self, clock: &Relation) -> Result<Retention> {
        self.prepare()?.at(clock)
    }
}
