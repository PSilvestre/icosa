//! The requests of a shape on the levels of one schedule.
use super::context::Context;
use super::cuts::Cut;
use super::index::Lookup;
use super::parts::Part;
use crate::algebra::{Condition, Side};
use crate::name::Var;
use crate::schedule::loops::shape::{Form, Loops, Need, Place, Shape};
use crate::schedule::loops::tiles::Points;
use crate::solver::{Formula, known};
use crate::{Affine, Name, Result, Set, Test, invalid};
use std::collections::{BTreeMap, BTreeSet};
use std::ops::Range;
use std::rc::Rc;

/// Values of the first `depth` levels, and the complement. Level `k` is temporary `k` until it
/// has a binding.
#[derive(Clone)]
pub(super) struct Region {
    depth: usize,
    inside: Formula,
    /// The complement, if a request selects loops in the region. A union of many pieces has a
    /// large one.
    outside: Option<Formula>,
    /// The points where the scans are cut, if they are. Each clause states the values that the
    /// levels before it determine.
    cut: Option<Formula>,
}

impl Region {
    fn new(points: Points, fixed: &BTreeMap<Var, Affine>) -> Self {
        let Points { depth, inside, related } = points;
        let inside = inside.replace(known(fixed));
        let cut = related.map(|points| points.replace(known(fixed)));
        Self { depth, inside, outside: None, cut }
    }

    /// Find the complement, so that a request can select loops in the region.
    fn select(&mut self) -> Result<()> {
        if self.outside.is_none() {
            self.outside = Some(Formula::all([]).minus(&self.inside)?);
        }
        Ok(())
    }

    /// Why loops can lie partly in the region.
    fn hint(&self) -> &'static str {
        let tests = self.inside.clauses().iter().flatten();
        let mut tests =
            tests.filter(|atom| atom.0.variables().any(|x| !matches!(x, Var::Parameter(_))));
        if self.cut.is_none() {
            ". Cut the region, so that it has loops of its own"
        } else if tests.any(|atom| matches!(atom.1, Test::Divisible(..))) {
            ". A cut separates intervals of a level, not remainders"
        } else {
            ""
        }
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
        Self {
            inside: at(&self.inside),
            outside: self.outside.as_ref().map(at),
            cut: self.cut.as_ref().map(at),
            ..*self
        }
    }

    /// Where to cut the scan of `x`, the value of `level`. A test of only parameters waits for the
    /// last level, whose loops the bounds mostly decide. There the pieces of the region that touch
    /// count as one.
    pub(super) fn cuts(&self, x: Var, level: usize, context: &Context) -> Result<Vec<Cut>> {
        let Some(cut) = self.cut.as_ref().filter(|_| self.is_open(level)) else {
            return Ok(Vec::new());
        };
        let inner: Vec<_> = (level + 1..self.depth).map(|k| Side::Temporary.var(k)).collect();
        let points = cut.substitute(Side::Temporary.var(level), &Affine::variable(x));
        let mut cuts = Cut::covers(&points, x, &inner)?;
        if inner.is_empty() {
            let ranges = context.distinct(x, cuts.into_iter().map(Cut::range))?;
            return Ok(context.connected(x, ranges)?.iter().map(Cut::from).collect());
        }
        let reads_index =
            |test: &Condition| test.form.variables().any(|x| !matches!(x, Var::Parameter(_)));
        for cut in &mut cuts {
            cut.guard.retain(reads_index);
        }
        Ok(cuts)
    }

    /// The points of `region` that `parts` reach where `tests` hold, or those outside it.
    fn meets(
        &self,
        parts: &[Part],
        tests: &Formula,
        context: &Context,
        inside: bool,
    ) -> Result<Option<String>> {
        let points = if inside { Some(&self.inside) } else { self.outside.as_ref() };
        let Some(points) = points else { return Ok(None) };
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
    /// The index, if it has a name.
    pub(super) x: Option<Var>,
    /// The tests that the index passes in these loops.
    pub(super) tests: Formula,
    /// The levels up to this one.
    pub(super) prefix: Rc<Prefix>,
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
    level < part.levels.len()
        && match loops.place {
            Place::All => true,
            Place::Level(at) => at == level,
            Place::Mark(name, offset) => {
                part.marks.iter().any(|&(at, mark)| mark == name && at + offset == level)
            }
        }
}

impl Selection {
    fn new(loops: &Loops, region: Option<usize>) -> Self {
        Self { loops: loops.clone(), region, met: false, outside: None }
    }

    fn fits(&self, parts: &[Part], level: usize) -> bool {
        parts.iter().all(|part| fits(&self.loops, part, level))
    }

    /// Check that some level can have the loops, and that one of them can have copies if the request
    /// asks for them.
    fn check(&self, copies: bool, parts: &[Part]) -> Result<()> {
        let Self { loops, .. } = self;
        let width = parts.iter().map(|part| part.levels.len()).max().unwrap_or_default();
        let fits = |&level: &usize| parts.iter().any(|part| fits(loops, part, level));
        let mut levels = (0..width).filter(fits).peekable();
        if levels.peek().is_none() && !parts.is_empty() {
            return Err(invalid(format!("the schedule has no level for {loops}")));
        }
        if copies && !parts.is_empty() && levels.all(|level| is_constant(parts, level)) {
            return Err(invalid(format!("nothing to copy: {loops} have one value per statement")));
        }
        Ok(())
    }

    /// Whether the request is for the loops of `site`. The selection keeps that it met them, or an
    /// example outside its region.
    fn selects(&mut self, site: &Site, context: &Context) -> Result<bool> {
        if !self.fits(site.parts, site.level) {
            return Ok(false);
        }
        if let Some(region) = self.region.map(|k| &site.prefix.regions[k]) {
            let outside = region.meets(site.parts, &site.tests, context, false)?;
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
        let outside = self.outside.as_ref();
        let outside = outside.map_or_default(|at| format!(". One is outside at {at}"));
        let hint = self.region.map_or("", |k| regions[k].hint());
        Err(invalid(format!("a request selects none of {loops}{outside}{hint}")))
    }
}

/// The requests of a [`Shape`] and its regions.
pub(super) struct Plan {
    regions: Vec<Region>,
    forms: Vec<(Selection, Effect)>,
    needs: Vec<(Selection, Need)>,
    lookups: Vec<Lookup>,
}

/// Whether a level is the same for all instances of each statement.
fn is_constant(parts: &[Part], level: usize) -> bool {
    parts.iter().all(|part| part.levels.get(level).is_none_or(|l| l.value.value().is_some()))
}

impl Plan {
    /// The requests of `shape` for the statements in `domain`, where the parameters in `fixed`
    /// have these values and `facts` hold.
    pub(super) fn new<'s>(
        shape: &'s Shape,
        domain: &Set,
        (fixed, facts): (&BTreeMap<Var, Affine>, &Formula),
        cut: impl Fn(&Set) -> Result<Points>,
        region: impl Fn(&Set) -> Result<Points>,
    ) -> Result<Self> {
        let mut regions = Vec::new();
        let mut sets: Vec<&Set> = Vec::new();
        for set in &shape.cuts {
            if !sets.contains(&set) {
                regions.push(Region::new(cut(set)?, fixed));
                sets.push(set);
            }
        }
        // A request shares the region of a cut.
        let mut place = |set| -> Result<usize> {
            let known = sets.iter().position(|&old| old == set);
            if known.is_none() {
                regions.push(Region::new(region(set)?, fixed));
                sets.push(set);
            }
            let k = known.unwrap_or(sets.len() - 1);
            regions[k].select()?;
            Ok(k)
        };
        let mut selected = |loops: &'s Loops| -> Result<Selection> {
            let region = loops.region.as_ref().map(&mut place).transpose()?;
            Ok(Selection::new(loops, region))
        };
        let mut forms = Vec::with_capacity(shape.forms.len());
        for (loops, form) in &shape.forms {
            forms.push((selected(loops)?, Effect::of(*form)?));
        }
        let mut needs = Vec::with_capacity(shape.needs.len());
        for (loops, need) in &shape.needs {
            needs.push((selected(loops)?, *need));
        }
        let mut lookups: Vec<Lookup> = Vec::new();
        for index in &shape.indices {
            for lookup in Lookup::new(domain, index, fixed, facts)? {
                if lookups.iter().any(|old| old.is_twin(&lookup)) {
                    return Err(invalid(format!("two relations give the index {}", index.0)));
                }
                lookups.push(lookup);
            }
        }
        Ok(Self { regions, forms, needs, lookups })
    }

    /// Check the requests before any loop exists.
    pub(super) fn check(&self, parts: &[Part]) -> Result<()> {
        for (selection, effect) in &self.forms {
            selection.check(matches!(effect, Effect::Copies(_)), parts)?;
        }
        for (selection, _) in &self.needs {
            selection.check(false, parts)?;
        }
        let requested = self.forms.iter().filter_map(|(_, effect)| match effect {
            Effect::Mark(name) => Some(*name),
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

    /// Whether a request can select a loop of `parts` at one of `levels`.
    pub(super) fn touches(&self, parts: &[Part], levels: Range<usize>) -> bool {
        levels.into_iter().any(|level| self.separates(parts, level) || self.changes(parts, level))
    }

    /// Whether a request can decide how the loops of `parts` at `level` are separated.
    pub(super) fn separates(&self, parts: &[Part], level: usize) -> bool {
        self.forms.iter().any(|(selection, effect)| {
            matches!(effect, Effect::Separation(_)) && selection.fits(parts, level)
        })
    }

    /// Whether a request can change or prove a loop of `parts` at `level` after the separation.
    pub(super) fn changes(&self, parts: &[Part], level: usize) -> bool {
        let forms = self.forms.iter().filter(|(_, form)| !matches!(form, Effect::Separation(_)));
        let mut all = forms.map(|(selection, _)| selection).chain(self.needs.iter().map(|n| &n.0));
        all.any(|selection| selection.fits(parts, level))
    }

    /// How to separate the loops of `site`.
    pub(super) fn separation(&mut self, site: &Site, context: &Context) -> Result<Separation> {
        let last = self.last(site, context, |effect| match effect {
            Effect::Separation(separation) => Some(separation),
            _ => None,
        });
        Ok(last?.unwrap_or(Separation::Constant))
    }

    /// The copies for the loops of `site`.
    pub(super) fn copies(&mut self, site: &Site, context: &Context) -> Result<Option<Copies>> {
        let last = self.last(site, context, |effect| match effect {
            Effect::Copies(copies) => Some(copies),
            _ => None,
        });
        Ok(last?.flatten())
    }

    /// The mark around the loops of `site`.
    pub(super) fn mark(&mut self, site: &Site, context: &Context) -> Result<Option<Name>> {
        self.last(site, context, |effect| match effect {
            Effect::Mark(name) => Some(name),
            _ => None,
        })
    }

    /// What the last request for the loops of `site` decides, of those that `which` accepts.
    fn last<T>(
        &mut self,
        site: &Site,
        context: &Context,
        which: impl Fn(Effect) -> Option<T>,
    ) -> Result<Option<T>> {
        let mut last = None;
        for (selection, effect) in &mut self.forms {
            if let Some(found) = which(*effect)
                && selection.selects(site, context)?
            {
                last = Some(found);
            }
        }
        Ok(last)
    }

    /// Note that `site` has the forms that its requests ask for: a loop with one iteration is
    /// separate and its body is its only copy.
    pub(super) fn meet(&mut self, site: &Site, context: &Context) -> Result<()> {
        self.forms.iter_mut().try_for_each(|(request, _)| request.selects(site, context).map(drop))
    }

    /// What must be true of the loops of `site`.
    pub(super) fn needs(&mut self, site: &Site, context: &Context) -> Result<Vec<Need>> {
        let mut needs = Vec::new();
        for (selection, need) in &mut self.needs {
            if selection.selects(site, context)? {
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

/// Where a new loop starts.
#[derive(Clone, Copy)]
pub(super) enum Separation {
    /// Where the statements change at a constant.
    Constant,
    /// Wherever they change.
    Full,
    None,
}

/// The copies that replace a loop.
#[derive(Clone, Copy)]
pub(super) enum Copies {
    Blocks { by: u32, aligned: bool },
    All,
}

/// What a form decides. Of the requests that decide the same thing, the last one wins.
#[derive(Clone, Copy)]
enum Effect {
    Separation(Separation),
    /// The copies, or none.
    Copies(Option<Copies>),
    Mark(Name),
}

impl Effect {
    fn of(form: Form) -> Result<Self> {
        Ok(match form {
            Form::Unroll { by: 0, .. } => {
                return Err(invalid("a block needs at least one iteration"));
            }
            Form::Whole => Self::Separation(Separation::None),
            Form::Separate => Self::Separation(Separation::Full),
            Form::Unroll { by: 1, .. } => Self::Copies(None),
            Form::Unroll { by, aligned } => Self::Copies(Some(Copies::Blocks { by, aligned })),
            Form::Flat => Self::Copies(Some(Copies::All)),
            Form::Mark(name) => Self::Mark(name),
        })
    }
}
