//! The pairs of each rule between two statements, and what a solve has proved about them.
//! Equal points share their proofs, and each distinct fact is proved once. So the work does
//! not depend on the timing of the workers.
use super::{Hyperplane, Row};
use crate::algebra::{PieceMap, Side, Sign, where_signs};
use crate::name::Var;
use crate::schedule::{Kind, loops::dot};
use crate::solver::{Bounds, Formula};
use crate::{Affine, Int, Name, Result, runtime};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::sync::{Arc, Mutex, Weak};

type Direction = smallvec::SmallVec<[i64; 2]>;

/// The key of the distance along two planes, and whether it stands for the opposite distance.
/// Opposite directions share one key. Trailing zeros add nothing to a distance.
fn oriented(source: &[i64], sink: &[i64]) -> ([Direction; 2], bool) {
    let terms = || source.iter().chain(sink);
    let negative = terms().find(|&&a| a != 0).is_some_and(|&a| a < 0);
    let flip = negative && terms().all(|&a| a != i64::MIN);
    let key = [source, sink].map(|plane| {
        let width = plane.iter().rposition(|&a| a != 0).map_or(0, |i| i + 1);
        plane[..width].iter().map(|&a| if flip { -a } else { a }).collect()
    });
    (key, flip)
}

/// Necessary tests for a row to be nonnegative on the related points of a link.
pub(super) struct Certificate {
    /// Integral generators over the requested axes, each ending in its constant.
    pub(super) generators: BTreeSet<Vec<Int>>,
    /// A fractional vertex needs counterexample refinement.
    pub(super) incomplete: bool,
}

/// The point sets of one solve. Links with equal points share their proofs,
/// including links between different statements.
#[derive(Default)]
pub(super) struct Table(Mutex<PieceMap<Arc<Pairs>>>);

impl Table {
    pub(super) fn share(self: &Arc<Self>, points: Formula) -> Arc<Pairs> {
        let mut known = self.0.lock().unwrap();
        if let Some(pairs) = known.get(&points) {
            return pairs.clone();
        }
        let pairs =
            Arc::new(Pairs { table: Arc::downgrade(self), points, facts: Mutex::default() });
        known.insert(&pairs.points, pairs.clone());
        pairs
    }
}

/// Related points and what the solve has proved about them.
pub(super) struct Pairs {
    table: Weak<Table>,
    points: Formula,
    // The lock covers lookups and insertions only. A proof can start parallel work.
    facts: Mutex<Facts>,
}

#[derive(Default)]
struct Facts {
    occupied: Option<bool>,
    ranges: HashMap<[Direction; 2], Option<Bounds>>,
    // Keyed by the ordered axes, so each coefficient layout has its own entry.
    certificates: BTreeMap<Vec<Var>, Arc<Certificate>>,
}

impl std::ops::Deref for Pairs {
    type Target = Formula;

    fn deref(&self) -> &Formula {
        &self.points
    }
}

impl Pairs {
    /// The proofs of other points in the same solve.
    pub(super) fn derive(&self, points: Formula) -> Arc<Self> {
        self.table.upgrade().expect("a solve owns its table").share(points)
    }

    pub(super) fn occupied(&self) -> Result<bool> {
        if let Some(known) = self.facts.lock().unwrap().occupied {
            return Ok(known);
        }
        let found = self.points.feasible()?;
        self.facts.lock().unwrap().occupied = Some(found);
        Ok(found)
    }

    /// The range of the distance from the source to the sink along two planes without their
    /// offsets; `None` when nothing is related.
    pub(super) fn range(&self, source: &[i64], sink: &[i64]) -> Result<Option<Bounds>> {
        let (key, flip) = oriented(source, sink);
        let turn = |range: Option<Bounds>| match range {
            Some(b) if flip => Some(Bounds { min: b.max.map(|x| -x), max: b.min.map(|x| -x) }),
            range => range,
        };
        if let Some(range) = self.facts.lock().unwrap().ranges.get(&key) {
            return Ok(turn(range.clone()));
        }
        let distance = dot(sink, Side::Output, sink.len()) - dot(source, Side::Input, source.len());
        let range = self.points.image_bounds(&distance)?;
        self.facts.lock().unwrap().ranges.insert(key, turn(range.clone()));
        Ok(range)
    }

    /// The certificate over `axes` in this order. Only a completed one is kept.
    pub(super) fn certificate(&self, axes: &[Var]) -> Result<Arc<Certificate>> {
        if let Some(found) = self.facts.lock().unwrap().certificates.get(axes) {
            return Ok(found.clone());
        }
        let (generators, incomplete) = self.points.certificates(axes)?;
        let found = Arc::new(Certificate { generators, incomplete });
        self.facts.lock().unwrap().certificates.insert(axes.to_vec(), found.clone());
        Ok(found)
    }
}

/// The pairs of one rule between two statements.
#[derive(Clone)]
pub(super) struct Link {
    pub(super) rule: usize,
    // Component partitioning renumbers both endpoints.
    pub(super) origin: [Name; 3],
    pub(super) kind: Kind,
    /// The priority and weight of a soft rule.
    pub(super) cost: (u32, u32),
    /// Price each soft rule by itself. Otherwise all of them share one bound.
    pub(super) named: bool,
    pub(super) a: usize,
    pub(super) b: usize,
    pub(super) pairs: Arc<Pairs>,
}

impl Link {
    /// The priority and weight of a preference that is priced by itself.
    pub(super) fn goal(&self) -> Option<(u32, u32)> {
        (self.named && self.kind != Kind::Before).then_some(self.cost)
    }

    /// The range of the distance along `planes` without their offsets.
    pub(super) fn distance(&self, planes: &[Hyperplane]) -> Result<Option<Bounds>> {
        let (a, b) = (&planes[self.a], &planes[self.b]);
        if a.parameters == b.parameters {
            return self.pairs.range(&a.coefficients, &b.coefficients);
        }
        self.pairs.image_bounds(&(a.gap(b) - Affine::constant(b.offset - a.offset)))
    }
}

pub(super) fn required(links: &[Link]) -> impl Iterator<Item = &Link> {
    links.iter().filter(|e| e.kind == Kind::Before)
}

/// The distance of each link along parameter-free `planes`. Prove distinct ones in parallel, then
/// read them for every link.
pub(super) fn distances(links: &[&Link], planes: &[Hyperplane]) -> Result<Vec<Option<Bounds>>> {
    let mut seen = HashSet::new();
    let mut distinct = links.to_vec();
    distinct.retain(|e| {
        let [a, b] = [e.a, e.b].map(|s| &planes[s].coefficients);
        seen.insert((Arc::as_ptr(&e.pairs), oriented(a, b).0))
    });
    runtime::map(distinct.into_iter(), |e| e.distance(planes).map(drop))?;
    links.iter().map(|e| e.distance(planes)).collect()
}

/// Keep the pairs that tie on every row, and the links that still have one.
pub(super) fn restrict(links: &mut Vec<Link>, rows: &[Row]) -> Result<()> {
    if !rows.is_empty() {
        let tie = |link: &mut Link| -> Result<()> {
            let ties = rows.iter().map(|row| (row[link.a].gap(&row[link.b]), Sign::Zero));
            link.pairs = link.pairs.derive(where_signs(&link.pairs, ties)?);
            Ok(())
        };
        runtime::map(links.iter_mut(), tie)?;
    }
    let mut seen = HashSet::new();
    let mut distinct: Vec<&Pairs> = links.iter().map(|e| &*e.pairs).collect();
    distinct.retain(|pairs| seen.insert(std::ptr::from_ref(*pairs)));
    runtime::map(distinct.into_iter(), |pairs| pairs.occupied().map(drop))?;
    links.retain(|e| e.pairs.occupied().expect("the pairs of every link are tested"));
    Ok(())
}
