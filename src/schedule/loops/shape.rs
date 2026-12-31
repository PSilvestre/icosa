//! Requests about the loops of a schedule.
use crate::{Name, Relation, Set};
use std::fmt;

/// Requests about the loops that [`Schedule::lower`](super::Schedule::lower) makes. They never
/// change the order of the instances.
///
/// Without a request, the outermost scan that varies is cut at constants where the set of active
/// statements changes, and the other levels have one loop each.
///
/// ```
/// use icosa::schedule::{Form, Loops, Need, Shape};
/// use icosa::{Edit, Problem, Set, Solver};
/// let problem: Problem = "domain = [N] -> { S[i] : 0 <= i < N }".parse()?;
/// let schedule = problem.solve(&Solver::default())?;
/// let tiled = schedule.edit(&[Edit::Tile { path: vec![], sizes: vec![32] }])?;
/// let full = tiled.whole(1)?;
/// let inner = Loops::at(1).within(full.clone());
/// let shape = Shape::default()
///     .cut(full)
///     .form(inner.clone(), Form::Unroll { by: 4, aligned: false })
///     .need(inner, Need::Fixed);
/// let nodes = tiled.lower(&Set::universe(), &shape)?;
/// assert_eq!(nodes.len(), 2);
/// # Ok::<(), icosa::Error>(())
/// ```
#[derive(Clone, Debug, Default)]
pub struct Shape {
    pub(super) cuts: Vec<Set>,
    pub(super) forms: Vec<(Loops, Form)>,
    pub(super) needs: Vec<(Loops, Need)>,
    pub(super) indices: Vec<(Name, Relation)>,
}

impl Shape {
    /// Give the loops of a region their own nodes. A region is a set of instances, or a set of
    /// values of the first levels in one tuple without a name.
    #[must_use]
    pub fn cut(mut self, region: Set) -> Self {
        self.cuts.push(region);
        self
    }

    /// Request a form. There are three kinds: separation, copies and marks. The last request of
    /// each kind wins, and requests of two kinds add up.
    #[must_use]
    pub fn form(mut self, loops: Loops, form: Form) -> Self {
        self.forms.push((loops, form));
        self
    }

    /// Require a property. [`Schedule::lower`](super::Schedule::lower) proves it for the finished
    /// loops or fails with an example.
    #[must_use]
    pub fn need(mut self, loops: Loops, need: Need) -> Self {
        self.needs.push((loops, need));
        self
    }

    /// Give each call of the statements in the domain of `relation` its value there. Each
    /// instance needs exactly one. The name of a mark takes the values of the levels around it.
    #[must_use]
    pub fn index(mut self, name: impl Into<Name>, relation: Relation) -> Self {
        self.indices.push((name.into(), relation));
        self
    }
}

impl Shape {
    /// The regions of the selected loops.
    pub(super) fn regions(&self) -> impl Iterator<Item = &Set> {
        let forms = self.forms.iter().map(|(loops, _)| loops);
        forms.chain(self.needs.iter().map(|(loops, _)| loops)).filter_map(|l| l.region.as_ref())
    }
}

/// Selects loops. A level with one value is a loop with one iteration.
#[derive(Clone, Debug)]
pub struct Loops {
    pub(super) place: Place,
    pub(super) region: Option<Set>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Place {
    All,
    Level(usize),
    Mark(Name, usize),
}

impl Loops {
    pub fn all() -> Self {
        Self { place: Place::All, region: None }
    }

    /// The loops at a level of [`Schedule::serial`](super::Schedule::serial).
    pub fn at(level: usize) -> Self {
        Self { place: Place::Level(level), region: None }
    }

    /// The loops `offset` levels after a mark of the schedule, inside the mark.
    pub fn marked(name: impl Into<Name>, offset: usize) -> Self {
        Self { place: Place::Mark(name.into(), offset), region: None }
    }

    /// Only the loops that lie wholly in `region`. This never cuts a loop: see [`Shape::cut`].
    #[must_use]
    pub fn within(self, region: Set) -> Self {
        Self { region: Some(region), ..self }
    }
}

impl fmt::Display for Loops {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.place {
            Place::All => f.write_str("all loops")?,
            Place::Level(level) => write!(f, "the loops at level {level}")?,
            Place::Mark(name, offset) => write!(f, "the loops {offset} levels after mark {name}")?,
        }
        match &self.region {
            Some(region) => write!(f, " within {region}"),
            None => Ok(()),
        }
    }
}

/// What becomes of a loop.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Form {
    /// Separation: one loop, with tests where statements need them.
    Whole,
    /// Separation: cut wherever a statement starts or stops, also at a parameter.
    Separate,
    /// Copies: a loop over blocks of `by` iterations with one copy of the body for each. Loops
    /// for the iterations before and after the blocks stay. `by: 1` keeps the loop.
    ///
    /// Blocks start at the first iteration. If they are `aligned`, or if several lower bounds
    /// leave the first one open, they start at multiples of `by`, so that remainders by `by` are
    /// constant in each copy.
    Unroll { by: u32, aligned: bool },
    /// Copies: the body for each iteration, without a loop.
    Flat,
    /// A [`LoopNode::Mark`](super::LoopNode::Mark) around each loop.
    Mark(Name),
}

/// What must be true of a loop. For an unrolled loop this means the loop over the blocks.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Need {
    /// One constant is the number of iterations of every run. An empty run counts.
    Fixed,
    /// Nothing inside the loop depends on a test: no `If`, no guarded range, no union of ranges
    /// and no loop that runs at most once and can be empty.
    Plain,
}
