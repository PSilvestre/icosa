//! The requests of a shape on the levels of one schedule.
use super::cuts::Cut;
use super::index::Lookup;
use super::parts::Part;
use super::simplify::Context;
use crate::algebra::Side;
use crate::name::Var;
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
    /// The number of levels whose value a request reads.
    depth: usize,
    /// The regions where the levels have their values.
    pub(super) regions: Vec<Region>,
    /// The levels with an affine form in the indices around the node.
    pub(super) values: BTreeMap<usize, Affine>,
}

impl Prefix {
    /// Whether a request below `level` reads its value.
    pub(super) fn reads(&self, level: usize) -> bool {
        level < self.depth
    }

    /// The prefix where `level` has the value `value`.
    pub(super) fn at(&self, level: usize, value: &Affine) -> Self {
        let regions = self.regions.iter().map(|region| region.at(level, value)).collect();
        let mut values = self.values.clone();
        values.insert(level, value.clone());
        Self { regions, values, ..*self }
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

/// The loops of one request, and whether it met one.
struct Selection {
    loops: Loops,
    region: Option<usize>,
    met: bool,
    /// Values outside the region at a place that fits.
    outside: Option<String>,
}

/// Whether `loops` can be at `level` of `part`.
fn fits(loops: &Loops, part: &Part, level: usize) -> bool {
    match loops.place {
        Place::All => true,
        Place::Level(at) => at == level,
        Place::Mark(name, offset) => {
            part.marks.iter().any(|&(at, mark)| mark == name && at + offset == level)
        }
    }
}

impl Selection {
    fn new(loops: &Loops, region: &mut impl FnMut(&Set) -> Result<usize>) -> Result<Self> {
        let index = loops.region.as_ref().map(region).transpose()?;
        Ok(Self { loops: loops.clone(), region: index, met: false, outside: None })
    }

    fn fits(&self, parts: &[Part], level: usize) -> bool {
        parts.iter().all(|part| fits(&self.loops, part, level))
    }

    /// Check that some level can have the loops, and that `form` can change one of them.
    fn check(&self, form: Option<Form>, parts: &[Part]) -> Result<()> {
        let Self { loops, .. } = self;
        let width = parts.iter().map(|part| part.levels.len()).max().unwrap_or_default();
        let fits = |&level: &usize| parts.iter().any(|part| fits(loops, part, level));
        let mut levels = (0..width).filter(fits).peekable();
        if levels.peek().is_none() && !parts.is_empty() {
            return Err(invalid(format!("the schedule has no level for {loops}")));
        }
        if let Some(Form::Unroll { by: 0, .. }) = form {
            return Err(invalid("a block needs at least one iteration"));
        }
        let copies = form.is_some_and(|form| form.kind() == Kind::Copies);
        if copies && !parts.is_empty() && levels.all(|level| is_constant(parts, level)) {
            return Err(invalid(format!("nothing to copy: {loops} have one value per statement")));
        }
        Ok(())
    }

    /// Whether the request is for the loops of `site`.
    fn selects(&mut self, site: &Site) -> Result<bool> {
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

    /// [`Error::Invalid`] if the request met no loop, unless its region has no instance.
    fn finish(&self, regions: &[Region], parts: &[Part], context: &Context) -> Result<()> {
        let Self { loops, .. } = self;
        if self.met || parts.is_empty() {
            return Ok(());
        }
        if let Some(region) = self.region.map(|k| &regions[k])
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
    regions: Vec<Region>,
    forms: Vec<(Selection, Form)>,
    needs: Vec<(Selection, Need)>,
    lookups: Vec<Lookup>,
}

/// Whether a level is the same for all instances of each statement.
fn is_constant(parts: &[Part], level: usize) -> bool {
    parts.iter().all(|part| part.levels.get(level).is_none_or(|l| l.value.value().is_some()))
}

impl Plan {
    /// The requests of `shape` for the statements in `domain`, where the parameters in `fixed`
    /// have these values and `facts` hold. `region` gives the depth and the points of a
    /// [`Region`].
    pub(super) fn new(
        shape: &Shape,
        domain: &Set,
        fixed: &BTreeMap<Var, Affine>,
        facts: &Formula,
        mut region: impl FnMut(&Set) -> Result<(usize, Formula)>,
    ) -> Result<Self> {
        let mut regions = Vec::new();
        for set in &shape.cuts {
            let (depth, points) = region(set)?;
            regions.push(Region::new(depth, points.replace(known(fixed)), true)?);
        }
        let mut selected = |set: &Set| -> Result<usize> {
            let (depth, points) = region(set)?;
            regions.push(Region::new(depth, points.replace(known(fixed)), false)?);
            Ok(regions.len() - 1)
        };
        let mut forms = Vec::with_capacity(shape.forms.len());
        for (loops, form) in &shape.forms {
            forms.push((Selection::new(loops, &mut selected)?, *form));
        }
        let mut needs = Vec::with_capacity(shape.needs.len());
        for (loops, need) in &shape.needs {
            needs.push((Selection::new(loops, &mut selected)?, *need));
        }
        let mut lookups = Vec::new();
        for index in &shape.indices {
            lookups.extend(Lookup::new(domain, index, fixed, facts)?);
        }
        Ok(Self { regions, forms, needs, lookups })
    }

    /// Check the requests before any loop exists.
    pub(super) fn check(&self, parts: &[Part]) -> Result<()> {
        for (selection, form) in &self.forms {
            selection.check(Some(*form), parts)?;
        }
        for (selection, _) in &self.needs {
            selection.check(None, parts)?;
        }
        let requested = self.forms.iter().filter_map(|(_, form)| match form {
            Form::Mark(name) => Some(*name),
            _ => None,
        });
        let scheduled = parts.iter().flat_map(|part| part.marks.iter().map(|mark| mark.1));
        let marks: BTreeSet<Name> = requested.chain(scheduled).collect();
        if let Some(part) = parts.iter().find(|part| marks.contains(&part.name)) {
            return Err(invalid(format!("mark {} has the name of a statement", part.name)));
        }
        let mut targets = self.lookups.iter().filter_map(Lookup::mark);
        if let Some(target) = targets.find(|target| !marks.contains(target)) {
            return Err(invalid(format!("no statement or mark has the name {target}")));
        }
        Ok(())
    }

    /// The regions around all loops.
    pub(super) fn prefix(&self) -> Prefix {
        let marks = self.lookups.iter().filter(|lookup| lookup.mark().is_some());
        let regions = self.regions.iter().map(|region| region.depth);
        let depth = marks.map(|lookup| lookup.arity).chain(regions).max().unwrap_or_default();
        Prefix { depth, regions: self.regions.clone(), values: BTreeMap::new() }
    }

    /// The lookups of a statement or a mark with the name `target`.
    pub(super) fn lookups(
        &self,
        target: Name,
        marks: bool,
    ) -> impl Iterator<Item = &Lookup> + Clone {
        self.lookups.iter().filter(move |lookup| lookup.is_for(target, marks))
    }

    /// Whether a form of the kinds or a need can select a loop of `parts` at one of `levels`.
    pub(super) fn asks(
        &self,
        parts: &[Part],
        mut levels: impl Iterator<Item = usize>,
        kinds: &[Kind],
    ) -> bool {
        levels.any(|level| {
            let form = |(s, form): &(Selection, Form)| {
                kinds.contains(&form.kind()) && s.fits(parts, level)
            };
            self.forms.iter().any(form) || self.needs.iter().any(|(s, _)| s.fits(parts, level))
        })
    }

    /// The last form of one kind for the loops of `site`.
    pub(super) fn form(&mut self, site: &Site, kind: Kind) -> Result<Option<Form>> {
        let mut last = None;
        for (selection, form) in &mut self.forms {
            if form.kind() == kind && selection.selects(site)? {
                last = Some(*form);
            }
        }
        Ok(last)
    }

    /// What must be true of the loops of `site`.
    pub(super) fn needs(&mut self, site: &Site) -> Result<Vec<Need>> {
        let mut needs = Vec::new();
        for (selection, need) in &mut self.needs {
            if selection.selects(site)? {
                needs.push(*need);
            }
        }
        Ok(needs)
    }

    /// [`Error::Invalid`] for a request that met no loop.
    pub(super) fn finish(&self, parts: &[Part], context: &Context) -> Result<()> {
        let forms = self.forms.iter().map(|(selection, _)| selection);
        let mut all = forms.chain(self.needs.iter().map(|(selection, _)| selection));
        all.try_for_each(|selection| selection.finish(&self.regions, parts, context))
    }
}

/// Forms of one kind replace each other.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Kind {
    Separation,
    Copies,
    Mark,
}

impl Kind {
    pub(super) const ALL: [Self; 3] = [Self::Separation, Self::Copies, Self::Mark];
}

impl Form {
    fn kind(self) -> Kind {
        match self {
            Self::Whole | Self::Separate => Kind::Separation,
            Self::Unroll { .. } | Self::Flat => Kind::Copies,
            Self::Mark(_) => Kind::Mark,
        }
    }
}
