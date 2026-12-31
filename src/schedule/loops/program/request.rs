//! The requests of a shape on the levels of one schedule.
use super::cuts::Cut;
use super::index::Lookup;
use super::parts::Part;
use super::simplify::Context;
use crate::algebra::Side;
use crate::name::Var;
use crate::schedule::Schedule;
use crate::schedule::loops::shape::{Form, Loops, Need, Place, Shape};
use crate::solver::{Formula, known};
use crate::{Affine, Name, Result, Set, invalid};
use std::collections::{BTreeMap, BTreeSet};

/// Values of the first `depth` levels, and the complement. Level `k` is temporary `k` until it
/// has a binding.
#[derive(Clone)]
pub(super) struct Region {
    depth: usize,
    inside: Formula,
    outside: Formula,
    /// Whether the scans are cut around it.
    cuts: bool,
}

impl Region {
    fn new(depth: usize, inside: Formula, cuts: bool) -> Result<Self> {
        let outside = Formula::all([]).minus(&inside)?;
        Ok(Self { depth, inside, outside, cuts })
    }

    /// Whether a level from `level` on decides membership.
    fn is_open(&self, level: usize) -> bool {
        self.depth > level
    }

    /// The region where `level` has the value `value`.
    pub(super) fn at(&self, level: usize, value: &Affine) -> Self {
        let x = Side::Temporary.var(level);
        if self.depth <= level || *value == Affine::variable(x) {
            return self.clone();
        }
        let at = |points: &Formula| points.substitute(x, value);
        Self { inside: at(&self.inside), outside: at(&self.outside), ..*self }
    }

    /// Where to cut the scan of `x`, the value of `level`.
    pub(super) fn cuts(&self, x: Var, level: usize) -> Result<Vec<Cut>> {
        if !self.cuts || !self.is_open(level) {
            return Ok(Vec::new());
        }
        let inner: Vec<_> = (level + 1..self.depth).map(|k| Side::Temporary.var(k)).collect();
        Cut::covers(&self.at(level, &Affine::variable(x)).inside, x, &inner)
    }

    /// The points of `region` that `parts` reach where `tests` hold, or those outside it.
    fn meets(
        &self,
        parts: &[Part],
        tests: &Formula,
        context: &Context,
        inside: bool,
    ) -> Result<Option<String>> {
        let points = if inside { &self.inside } else { &self.outside };
        let near = points.and(tests)?;
        if context.example(&near)?.is_none() {
            return Ok(None);
        }
        for part in parts {
            let mut points = near.and(&part.guard)?;
            for (k, level) in part.levels.iter().enumerate().take(self.depth) {
                points = points.and(&level.constraints(Side::Temporary.var(k)))?;
            }
            if let Some(example) = context.example(&points)? {
                return Ok(Some(example));
            }
        }
        Ok(None)
    }
}

/// What a node knows about the levels around it.
#[derive(Clone)]
pub(super) struct Prefix {
    /// The regions where the levels have their values.
    pub(super) regions: Vec<Region>,
    /// The levels with an affine form in the indices around the node.
    pub(super) values: BTreeMap<usize, Affine>,
}

impl Prefix {
    /// The prefix where `level` has the value `value`.
    pub(super) fn at(&self, level: usize, value: &Affine) -> Self {
        let regions = self.regions.iter().map(|region| region.at(level, value)).collect();
        let mut values = self.values.clone();
        values.insert(level, value.clone());
        Self { regions, values }
    }
}

/// The loops of one level that a request can select.
#[derive(Clone)]
pub(super) struct Site<'a> {
    pub(super) parts: &'a [Part],
    pub(super) level: usize,
    /// The tests that the index passes in these loops.
    pub(super) tests: Formula,
    /// What holds around the loops.
    pub(super) context: &'a Context,
    /// The levels up to this one.
    pub(super) prefix: &'a Prefix,
}

/// A request, and whether it selected a loop.
pub(super) struct Request<T> {
    loops: Loops,
    region: Option<usize>,
    pub(super) what: T,
    met: bool,
    /// Values outside the region at a place that fits.
    outside: Option<String>,
}

impl<T: Copy> Request<T> {
    fn fits(&self, parts: &[Part], level: usize) -> bool {
        match self.loops.place {
            Place::All => true,
            Place::Level(at) => at == level,
            Place::Mark(name, offset) => {
                let marked = |&(at, mark): &(usize, _)| mark == name && at + offset == level;
                parts.iter().all(|part| part.marks.iter().any(marked))
            }
        }
    }

    /// Whether the request is for the loops of `site`.
    pub(super) fn selects(&mut self, site: &Site) -> Result<bool> {
        if !self.fits(site.parts, site.level) {
            return Ok(false);
        }
        if let Some(region) = self.region.map(|k| &site.prefix.regions[k]) {
            let outside = region.meets(site.parts, &site.tests, site.context, false)?;
            if outside.is_some() {
                self.outside = self.outside.take().or(outside);
                return Ok(false);
            }
        }
        self.met = true;
        Ok(true)
    }

    fn finish(&self, plan: &[Region], parts: &[Part], context: &Context) -> Result<()> {
        let Self { loops, .. } = self;
        if self.met || parts.is_empty() {
            return Ok(());
        }
        if let Some(region) = self.region.map(|k| &plan[k])
            && region.meets(parts, &Formula::all([]), context, true)?.is_none()
        {
            return Ok(());
        }
        Err(invalid(match &self.outside {
            Some(example) => {
                format!("a request selects none of {loops}. One is outside at {example}")
            }
            None => format!("a request selects none of {loops}"),
        }))
    }
}

/// The requests of a [`Shape`] and its regions.
pub(super) struct Plan {
    pub(super) regions: Vec<Region>,
    pub(super) forms: Vec<Request<Form>>,
    pub(super) needs: Vec<Request<Need>>,
    pub(super) lookups: Vec<Lookup>,
}

/// Whether a level is the same for all instances of each statement.
fn is_constant(parts: &[Part], level: usize) -> bool {
    parts.iter().all(|part| part.levels.get(level).is_none_or(|l| l.value.value().is_some()))
}

impl Plan {
    pub(super) fn new(
        schedule: &Schedule,
        shape: &Shape,
        fixed: &BTreeMap<Var, Affine>,
        facts: &Formula,
    ) -> Result<Self> {
        let mut regions = Vec::new();
        let mut region = |set: &Set, cuts: bool| -> Result<usize> {
            let (depth, points) = schedule.region(set)?;
            regions.push(Region::new(depth, points.replace(known(fixed)), cuts)?);
            Ok(regions.len() - 1)
        };
        for set in &shape.cuts {
            region(set, true)?;
        }
        let mut forms = Vec::with_capacity(shape.forms.len());
        for (loops, what) in &shape.forms {
            forms.push(Request::new(loops, *what, &mut region)?);
        }
        let mut needs = Vec::with_capacity(shape.needs.len());
        for (loops, what) in &shape.needs {
            needs.push(Request::new(loops, *what, &mut region)?);
        }
        let mut lookups = Vec::new();
        for index in &shape.indices {
            lookups.extend(Lookup::new(schedule, index, fixed, facts)?);
        }
        Ok(Self { regions, forms, needs, lookups })
    }

    /// Check the levels of the requests before any loop exists.
    pub(super) fn check(&self, parts: &[Part]) -> Result<()> {
        let width = parts.iter().map(|part| part.levels.len()).max().unwrap_or_default();
        let levels = |loops: &Loops| -> Vec<usize> {
            let fits = |&level: &usize| match loops.place {
                Place::All => true,
                Place::Level(at) => at == level,
                Place::Mark(name, offset) => {
                    let marked = |&(at, mark): &(usize, _)| mark == name && at + offset == level;
                    parts.iter().any(|part| part.marks.iter().any(marked))
                }
            };
            (0..width).filter(fits).collect()
        };
        let forms = self.forms.iter().map(|request| (&request.loops, Some(request.what)));
        for (loops, form) in forms.chain(self.needs.iter().map(|request| (&request.loops, None))) {
            let levels = levels(loops);
            if levels.is_empty() && !parts.is_empty() {
                return Err(invalid(format!("the schedule has no level for {loops}")));
            }
            let copies = matches!(form, Some(Form::Unroll { .. } | Form::Flat));
            if copies && !levels.is_empty() && levels.iter().all(|&k| is_constant(parts, k)) {
                return Err(invalid(format!(
                    "nothing to copy: {loops} have one value for each statement"
                )));
            }
            if let Some(Form::Unroll { by: 0, .. }) = form {
                return Err(invalid("a block needs at least one iteration"));
            }
        }
        let requested = self.forms.iter().filter_map(|request| match request.what {
            Form::Mark(name) => Some(name),
            _ => None,
        });
        let scheduled = parts.iter().flat_map(|part| part.marks.iter().map(|mark| mark.1));
        let marks: BTreeSet<Name> = requested.chain(scheduled).collect();
        if let Some(part) = parts.iter().find(|part| marks.contains(&part.name)) {
            return Err(invalid(format!("mark {} has the name of a statement", part.name)));
        }
        let unknown = |lookup: &&Lookup| lookup.marks && !marks.contains(&lookup.target);
        if let Some(Lookup { target, .. }) = self.lookups.iter().find(unknown) {
            return Err(invalid(format!("no statement or mark has the name {target}")));
        }
        Ok(())
    }

    /// Whether a request below `level` reads its value.
    pub(super) fn reads(&self, level: usize) -> bool {
        self.regions.iter().any(|region| region.is_open(level))
            || self.lookups.iter().any(|lookup| lookup.marks && lookup.arity > level)
    }

    /// Whether a request can select a loop of `parts` at one of `levels`.
    pub(super) fn asks(
        &self,
        parts: &[Part],
        mut levels: impl Iterator<Item = usize>,
        kind: impl Fn(&Form) -> bool,
    ) -> bool {
        levels.any(|level| {
            self.forms.iter().any(|r| kind(&r.what) && r.fits(parts, level))
                || self.needs.iter().any(|r| r.fits(parts, level))
        })
    }

    /// The last form of one kind for the loops of `site`.
    pub(super) fn form(
        &mut self,
        site: &Site,
        kind: impl Fn(&Form) -> bool,
    ) -> Result<Option<Form>> {
        let mut last = None;
        for request in &mut self.forms {
            if kind(&request.what) && request.selects(site)? {
                last = Some(request.what);
            }
        }
        Ok(last)
    }

    /// [`Error::Invalid`] for a request that selected no loop, unless its region has no instance.
    pub(super) fn finish(&self, parts: &[Part], context: &Context) -> Result<()> {
        let all = |request: &Request<Form>| request.finish(&self.regions, parts, context);
        self.forms.iter().try_for_each(all)?;
        self.needs.iter().try_for_each(|r| r.finish(&self.regions, parts, context))
    }
}

impl<T> Request<T> {
    fn new(
        loops: &Loops,
        what: T,
        region: &mut impl FnMut(&Set, bool) -> Result<usize>,
    ) -> Result<Self> {
        let index = loops.region.as_ref().map(|set| region(set, false)).transpose()?;
        Ok(Self { loops: loops.clone(), region: index, what, met: false, outside: None })
    }
}

impl Form {
    pub(super) fn separates(&self) -> bool {
        matches!(self, Form::Whole | Form::Separate)
    }

    pub(super) fn copies(&self) -> bool {
        matches!(self, Form::Unroll { .. } | Form::Flat)
    }

    pub(super) fn marks(&self) -> bool {
        matches!(self, Form::Mark(_))
    }
}
