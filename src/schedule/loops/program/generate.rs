//! The nodes that run parts in the order of their levels.
use super::cuts::{self, Cell, Cut};
use super::parts::{Part, groups, joined};
use super::request::{Plan, Prefix, Site};
use super::simplify::Context;
use super::{Indices, LoopIndex, LoopNode, LoopRange, index, point, proof, whole};
use crate::algebra::{Floor, Side};
use crate::name::Var;
use crate::schedule::loops::shape::{Form, Need};
use crate::solver::Formula;
use crate::{Affine, Cap, Error, Name, Result, invalid};
use std::collections::BTreeMap;

/// The calls and cells of one program beyond one per statement.
const EXTRA: usize = 1024;

/// What the enclosing nodes prove, and what they leave to do.
#[derive(Clone)]
pub(super) struct Scope {
    pub(super) context: Context,
    prefix: Prefix,
    /// Whether the next scan that varies is cut at constants.
    outermost: bool,
}

impl Scope {
    /// The scope where `level` has the value `x`, which is in `ranges` or is `equal`.
    pub(super) fn bind(
        &self,
        level: usize,
        x: Var,
        ranges: &[LoopRange],
        equal: Option<&Affine>,
    ) -> Result<Self> {
        let context = self.context.within(x, ranges, equal)?;
        Ok(Self { context, ..self.at(level, &Affine::variable(x)) })
    }

    fn at(&self, level: usize, value: &Affine) -> Self {
        Self { prefix: self.prefix.at(level, value), ..self.clone() }
    }
}

/// The nodes `body` for each value of an index in `ranges`. Without a node, nothing runs.
#[derive(Default)]
pub(super) struct Loop {
    pub(super) ranges: Vec<LoopRange>,
    pub(super) body: Vec<LoopNode>,
}

/// One index and the statements inside it.
pub(super) struct Scan<'a> {
    pub(super) x: Var,
    pub(super) level: usize,
    pub(super) parts: &'a [Part],
}

impl Scan<'_> {
    /// The parts that own a range of `cell`.
    pub(super) fn active(&self, cell: &Cell) -> Vec<Part> {
        cell.chunk_by(|a, b| a.0 == b.0).map(|own| self.parts[own[0].0].clone()).collect()
    }

    /// The tests that the index passes in `ranges`.
    fn tests(&self, ranges: &[LoopRange]) -> Formula {
        let mut tests = Formula::default();
        for range in ranges {
            tests.append(range.tests(&Affine::variable(self.x)));
        }
        tests
    }
}

pub(super) struct Generator {
    pub(super) plan: Plan,
    spent: usize,
    limit: usize,
    /// The next index without a name. Nodes side by side share names.
    pub(super) fresh: usize,
}

/// The nodes that run `parts` in the order of their levels.
pub(super) fn lower(parts: Vec<Part>, plan: Plan, context: &Context) -> Result<Vec<LoopNode>> {
    plan.check(&parts)?;
    let fresh = parts.iter().map(|part| part.levels.len()).max().unwrap_or_default();
    let mut generator = Generator { plan, spent: 0, limit: parts.len() + EXTRA, fresh };
    let prefix = Prefix { regions: generator.plan.regions.clone(), values: BTreeMap::new() };
    let scope = Scope { context: context.clone(), prefix, outermost: true };
    let nodes = generator.lower(parts.clone(), 0, &scope)?;
    generator.plan.finish(&parts, context)?;
    Ok(nodes)
}

/// The nodes that run `body` for each value of `x` in `ranges`.
pub(super) fn bind(
    x: Var,
    level: usize,
    ranges: Vec<LoopRange>,
    body: Vec<LoopNode>,
    context: &Context,
) -> Result<Vec<LoopNode>> {
    let index = LoopIndex::of(x);
    let Some(value) = point(ranges.iter()).cloned() else {
        let (parallel, count) = (false, None);
        return Ok(vec![LoopNode::Scan { index, level, parallel, count, ranges, body }]);
    };
    let any: Vec<_> = ranges.iter().map(|range| (vec![], range.tests(&value))).collect();
    context.guarded(any, LoopNode::Let { index, value: whole(value), body })
}

/// The ranges of `cell` before `cut`, in it and after it, without those that hold no value.
pub(super) fn apart(cell: &Cell, cut: &Cut, x: Var, context: &Context) -> Result<[Cell; 3]> {
    let mut sides = [Cell::new(), Cell::new(), Cell::new()];
    for (i, range) in cell {
        for (side, ranges) in sides.iter_mut().zip(range.apart(cut)) {
            for range in ranges {
                if context.allows(&range.tests(&Affine::variable(x)))? {
                    side.push((*i, range));
                }
            }
        }
    }
    Ok(sides)
}

impl Generator {
    /// Count `more` calls or cells.
    pub(super) fn spend(&mut self, more: usize) -> Result<()> {
        self.spent += more;
        if self.spent > self.limit { Err(Error::cap(Cap::LoopCopies)) } else { Ok(()) }
    }

    /// An index that no level has.
    pub(super) fn fresh(&mut self) -> Var {
        self.fresh += 1;
        Side::Temporary.var(self.fresh - 1)
    }

    pub(super) fn lower(
        &mut self,
        parts: Vec<Part>,
        level: usize,
        scope: &Scope,
    ) -> Result<Vec<LoopNode>> {
        let parts = joined(parts, level);
        let Some(first) = parts.first() else { return Ok(Vec::new()) };
        let starts = |mark: &&(usize, Name)| {
            mark.0 == level && parts.iter().all(|part| part.marks.contains(mark))
        };
        let names: Vec<Name> = first.marks.iter().filter(starts).map(|mark| mark.1).collect();
        if names.is_empty() {
            return self.nodes(parts, level, scope);
        }
        let mut nodes = self.nodes(parts.clone(), level, scope)?;
        for name in names.into_iter().rev() {
            let (tests, context, prefix) = (Formula::all([]), &scope.context, &scope.prefix);
            let site = Site { parts: &parts, level, tests, context, prefix };
            nodes = self.marked(name, nodes, &site, None)?;
        }
        Ok(nodes)
    }

    fn nodes(&mut self, parts: Vec<Part>, level: usize, scope: &Scope) -> Result<Vec<LoopNode>> {
        if let [part] = parts.as_slice() {
            let (closed, width) = (!part.is_open(), part.levels.len());
            let quiet = closed
                && part.marks.iter().all(|&(at, _)| at < level)
                && !self.plan.asks(&parts, level..width, |_| true);
            if closed && (level >= width || quiet) {
                self.spend(1)?;
                return self.call(part, &scope.context);
            }
            if level < width && (closed || part.is_fixed(level)) {
                return self.once(&parts, level, scope);
            }
        }
        let Some(groups) = groups(&parts, level) else { return self.scan(parts, level, scope) };
        let mut nodes = Vec::new();
        for group in groups {
            nodes.extend(self.once(&group, level, scope)?);
        }
        Ok(nodes)
    }

    /// A level that has one value for all `parts`, which the enclosing nodes give.
    fn once(&mut self, parts: &[Part], level: usize, scope: &Scope) -> Result<Vec<LoopNode>> {
        let Some(value) = parts[0].levels.get(level) else {
            return self.lower(parts.to_vec(), level + 1, scope);
        };
        let floor = Floor { numerator: value.value.clone(), divisor: value.divisor.clone() };
        let known = value.value.variables().all(|x| !parts[0].free.contains(&x));
        let mut binding = None;
        let mut inner = scope.clone();
        if let Some(value) = floor.exact().filter(|_| known) {
            inner = scope.at(level, &value);
        } else if known && self.plan.reads(level) {
            // A request reads the value, which has no affine form.
            let x = Side::Temporary.var(level);
            inner = scope.at(level, &Affine::variable(x));
            inner.context = scope.context.bound(x, &floor)?;
            binding = Some((LoopIndex::of(x), floor));
        }
        let mut body = self.lower(parts.to_vec(), level + 1, &inner)?;
        if let Some((index, value)) = binding
            && !body.is_empty()
        {
            body = vec![LoopNode::Let { index, value, body }];
        }
        let tests = Formula::all([]);
        let site = Site { parts, level, tests, context: &scope.context, prefix: &inner.prefix };
        self.settle(body, &site, None, true)
    }

    /// Bind the next index and run the later levels inside.
    fn scan(&mut self, mut parts: Vec<Part>, level: usize, scope: &Scope) -> Result<Vec<LoopNode>> {
        let mut equal = parts.iter().map(|part| part.coordinate(level));
        let coordinate = equal.next().flatten().filter(|&x| equal.all(|y| y == Some(x)));
        let x = coordinate.unwrap_or_else(|| Side::Temporary.var(level));
        let mut ranges = Vec::new();
        for (i, part) in parts.iter_mut().enumerate() {
            if coordinate.is_none() {
                part.guard = part.guard.and(&part.levels[level].constraints(x))?;
            }
            part.bind(x, level)?;
            ranges.extend(part.ranges(x)?.into_iter().map(|range| (i, range)));
        }
        let value = point(ranges.iter().map(|(_, range)| range)).cloned();
        if let Some(value) = &value
            && !parts.iter().any(Part::is_open)
        {
            // The call tests what the last binding leaves open.
            let inner = scope.bind(level, x, &[], Some(value))?;
            let body = self.lower(parts.clone(), level + 1, &inner)?;
            let (index, value) = (LoopIndex::of(x), whole(value.clone()));
            let node = (!body.is_empty()).then(|| LoopNode::Let { index, value, body });
            let (tests, parts) = (Formula::all([]), parts.as_slice());
            let (context, prefix) = (&scope.context, &inner.prefix);
            let site = Site { parts, level, tests, context, prefix };
            return self.settle(node.into_iter().collect(), &site, Some(x), true);
        }
        let scan = Scan { x, level, parts: &parts };
        let mut cells = vec![ranges];
        for region in &scope.prefix.regions {
            for cut in region.cuts(x, level)? {
                cells = self.refine(cells, &cut, x, &scope.context)?;
            }
        }
        let mut nodes = Vec::new();
        for cell in cells {
            nodes.extend(self.separated(&scan, cell, value.is_some(), scope)?);
        }
        Ok(nodes)
    }

    /// Cut each cell. A cell that lies on one side stays as it is.
    pub(super) fn refine(
        &mut self,
        cells: Vec<Cell>,
        cut: &Cut,
        x: Var,
        context: &Context,
    ) -> Result<Vec<Cell>> {
        let mut refined = Vec::with_capacity(cells.len());
        for cell in cells {
            let sides = apart(&cell, cut, x, context)?.into_iter();
            let mut sides: Vec<_> = sides.filter(|side| !side.is_empty()).collect();
            if sides.len() > 1 {
                self.spend(sides.len() - 1)?;
                refined.append(&mut sides);
            } else if !sides.is_empty() {
                refined.push(cell);
            }
        }
        Ok(refined)
    }

    /// Cells where all ranges have the same bounds and guard, so that they only differ in their
    /// remainders.
    fn even(&mut self, cell: Cell, x: Var, context: &Context) -> Result<Vec<Cell>> {
        for range in context.distinct(x, cell.iter().map(|(_, range)| range.clone()))? {
            let cells = self.refine(vec![cell.clone()], &Cut::from(&range), x, context)?;
            if cells.len() > 1 {
                let mut even = Vec::with_capacity(cells.len());
                for cell in cells {
                    even.extend(self.even(cell, x, context)?);
                }
                return Ok(even);
            }
        }
        Ok(vec![cell])
    }

    /// The loops of one cell after its separation.
    fn separated(
        &mut self,
        scan: &Scan,
        cell: Cell,
        is_point: bool,
        scope: &Scope,
    ) -> Result<Vec<LoopNode>> {
        let &Scan { x, level, parts } = scan;
        let separation = if self.plan.asks(parts, level..=level, Form::separates) {
            let ranges: Vec<_> = cell.iter().map(|(_, range)| range.clone()).collect();
            let (active, inner) = (scan.active(&cell), scope.at(level, &Affine::variable(x)));
            let (tests, context) = (scan.tests(&ranges), &scope.context);
            let site = Site { parts: &active, level, tests, context, prefix: &inner.prefix };
            self.plan.form(&site, Form::separates)?
        } else {
            None
        };
        let cells = match separation {
            Some(Form::Separate) => {
                // Afterwards each range is either everywhere in a cell or nowhere.
                let mut cuts: Vec<Cut> = Vec::new();
                for (_, range) in &cell {
                    let cut = range.into();
                    if !cuts.contains(&cut) {
                        cuts.push(cut);
                    }
                }
                let mut cells = vec![cell];
                for cut in cuts {
                    cells = self.refine(cells, &cut, x, &scope.context)?;
                }
                cells
            }
            None if scope.outermost && !is_point => cuts::constant(cell, parts.len()),
            _ => vec![cell],
        };
        let inner = Scope { outermost: scope.outermost && is_point, ..scope.clone() };
        let requested = self.plan.asks(parts, level..=level, |form| !form.separates());
        let mut nodes = Vec::new();
        let mut loops: Vec<Loop> = Vec::new();
        for cell in cells {
            if requested {
                nodes.extend(self.requested(scan, &cell, &inner)?);
                continue;
            }
            let next = self.inside(scan, &cell, &inner)?;
            let extended = loops.last_mut().is_some_and(|last| last.join(&next));
            if !next.body.is_empty() && !extended {
                loops.push(next);
            }
        }
        for Loop { ranges, body } in loops {
            nodes.extend(bind(x, level, ranges, body, &scope.context)?);
        }
        Ok(nodes)
    }

    /// Run the later levels of the parts in `cell`.
    fn inside(&mut self, scan: &Scan, cell: &Cell, scope: &Scope) -> Result<Loop> {
        let ranges = scope.context.distinct(scan.x, cell.iter().map(|(_, range)| range.clone()))?;
        if ranges.is_empty() {
            return Ok(Loop::default());
        }
        let inner = scope.bind(scan.level, scan.x, &ranges, point(ranges.iter()))?;
        let body = self.lower(scan.active(cell), scan.level + 1, &inner)?;
        Ok(Loop { ranges, body })
    }

    /// The loops of one cell where a request can ask for copies, a mark or a proof.
    fn requested(&mut self, scan: &Scan, cell: &Cell, scope: &Scope) -> Result<Vec<LoopNode>> {
        let &Scan { x, level, .. } = scan;
        let ranges = scope.context.distinct(x, cell.iter().map(|(_, range)| range.clone()))?;
        if ranges.is_empty() {
            return Ok(Vec::new());
        }
        let active = scan.active(cell);
        let prefix = scope.prefix.at(level, &Affine::variable(x));
        let tests = scan.tests(&ranges);
        let context = &scope.context;
        let site = Site { parts: &active, level, tests, context, prefix: &prefix };
        let copies = self.plan.form(&site, Form::copies)?;
        if copies.is_some_and(|form| !matches!(form, Form::Unroll { by: 1, .. })) {
            let cells = self.even(cell.clone(), x, context)?;
            if cells.len() > 1 {
                let mut nodes = Vec::new();
                for cell in cells {
                    nodes.extend(self.requested(scan, &cell, scope)?);
                }
                return Ok(nodes);
            }
        }
        let names = self.fresh;
        let nodes = match copies {
            Some(Form::Unroll { by, aligned }) if by > 1 => {
                self.unroll(scan, cell, &site, &ranges, (by, aligned), scope)
            }
            Some(Form::Flat) => self.flat(scan, cell, &site, &ranges, scope),
            _ => {
                let Loop { ranges, body } = self.inside(scan, cell, scope)?;
                if body.is_empty() {
                    return Ok(body);
                }
                let nodes = bind(x, level, ranges, body, &scope.context)?;
                self.settle(nodes, &site, Some(x), false)
            }
        };
        self.fresh = names;
        nodes
    }

    /// The loop of one cell without copies.
    pub(super) fn plain(
        &mut self,
        scan: &Scan,
        cell: &Cell,
        scope: &Scope,
    ) -> Result<Vec<LoopNode>> {
        let Loop { ranges, body } = self.inside(scan, cell, scope)?;
        if body.is_empty() {
            return Ok(body);
        }
        bind(scan.x, scan.level, ranges, body, &scope.context)
    }

    /// Prove the needs of finished loops and add their mark. `copies` says that all `nodes` are
    /// inside the loop, which has none of its own.
    pub(super) fn settle(
        &mut self,
        mut nodes: Vec<LoopNode>,
        site: &Site,
        x: Option<Var>,
        copies: bool,
    ) -> Result<Vec<LoopNode>> {
        if nodes.is_empty() || !self.plan.asks(site.parts, site.level..=site.level, |_| true) {
            return Ok(nodes);
        }
        for request in &mut self.plan.needs {
            if request.selects(site)? {
                match request.what {
                    Need::Fixed if copies => {}
                    Need::Fixed => proof::fixed(&mut nodes, site.context)?,
                    Need::Plain => proof::plain(&mut nodes, site.context, copies)?,
                }
            }
        }
        // A loop with one iteration has every other form already.
        self.plan.form(site, |form| copies && !form.marks())?;
        if let Some(Form::Mark(name)) = self.plan.form(site, Form::marks)? {
            return self.marked(name, nodes, site, x);
        }
        Ok(nodes)
    }

    /// The call of a statement whose coordinates all have a value.
    fn call(&mut self, part: &Part, context: &Context) -> Result<Vec<LoopNode>> {
        let (tests, parts) = (Formula::all([]), std::slice::from_ref(part));
        let &Part { name, arity, .. } = part;
        let own =
            self.plan.lookups.iter().filter(|l| !l.marks && (l.target, l.arity) == (name, arity));
        let (indices, slots) = index::indices(own, parts, (&tests, None), None, context)?;
        self.spend(1 + further(&indices))?;
        context.guarded(part.runs(&tests, [])?, slots.bind(LoopNode::Call { name, arity, indices }))
    }

    /// `nodes` inside a mark, which runs only if one of the parts has an instance where the index
    /// passes the tests of `site`.
    fn marked(
        &mut self,
        name: Name,
        nodes: Vec<LoopNode>,
        site: &Site,
        x: Option<Var>,
    ) -> Result<Vec<LoopNode>> {
        if nodes.is_empty() {
            return Ok(nodes);
        }
        let Site { parts, level, tests, context, prefix } = site;
        let mut any = Vec::new();
        for part in *parts {
            any.extend(part.runs(tests, x)?);
        }
        let own = self.plan.lookups.iter().filter(|l| l.marks && l.target == name);
        if let Some(lookup) = own.clone().find(|lookup| lookup.arity != *level) {
            let arity = lookup.arity;
            return Err(invalid(format!("mark {name} has {level} levels around it, not {arity}")));
        }
        let (indices, slots) =
            index::indices(own, parts, (tests, x), Some(&prefix.values), context)?;
        self.spend(further(&indices))?;
        let node = LoopNode::Mark { name, level: *level, indices, body: nodes };
        context.guarded(any, slots.bind(node))
    }
}

/// The cases beyond one for each index.
fn further(indices: &[Indices]) -> usize {
    indices.iter().map(|index| index.cases.len().saturating_sub(1)).sum()
}
