//! Exhaust small clock families when the cost depends on execution order.
//! A common translation changes neither order nor equality of ticks.
use super::{Clock, Edge, Error, LimitReason, Name, Result, Search};

fn next_order(order: &mut [usize]) -> bool {
    let Some(i) = order.windows(2).rposition(|p| p[0] < p[1]) else { return false };
    let j = order.iter().rposition(|&x| x > order[i]).unwrap();
    order.swap(i, j);
    order[i + 1..].reverse();
    true
}

// Enumerate the offset box with minimum zero. When the suffix is
// positive, the least significant coordinate can only be zero.
fn next_offsets(offsets: &mut [i64], max: i64) -> bool {
    let skip = offsets.get(1..).is_some_and(|tail| !tail.contains(&0));
    for x in offsets.iter_mut().skip(usize::from(skip)) {
        if *x < max {
            *x += 1;
            return true;
        }
        *x = 0;
    }
    false
}

impl Search {
    fn accepts(&self, offsets: &[i64], ranks: &[usize]) -> bool {
        self.hard.iter().all(|Edge(a, b, d)| {
            let delta = offsets[*b] - offsets[*a];
            *d <= crate::Int::from(delta - i64::from(ranks[*a] > ranks[*b]))
        })
    }

    pub(super) fn visit(
        &self,
        slope: &[i64],
        names: &[Name],
        ids: &[usize],
        budget: &mut usize,
        mut emit: impl FnMut(Clock, &[usize]) -> Result<()>,
    ) -> Result<()> {
        let n = names.len();
        let mut offsets = vec![0; n];
        let mut ranks = vec![0; n];
        loop {
            let mut order: Vec<_> = (0..n).collect();
            loop {
                *budget =
                    budget.checked_sub(1).ok_or(Error::Limit(LimitReason::ExecutionClocks))?;
                crate::runtime::charge(crate::Work::Feasibility, 1)?;
                for (rank, &i) in order.iter().enumerate() {
                    ranks[ids[i]] = rank;
                }
                if self.accepts(&offsets, &ranks) {
                    let order = order.iter().map(|&i| (names[ids[i]], offsets[ids[i]])).collect();
                    emit(Clock { coefficients: slope.to_vec(), order }, &ranks)?;
                }
                if !next_order(&mut order) {
                    break;
                }
            }
            if !next_offsets(&mut offsets, self.max.into()) {
                break;
            }
        }
        Ok(())
    }
}
