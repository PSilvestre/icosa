//! The nodes that run parts in the order of their levels.
use super::copies::{Blocks, Flat};
use super::cuts::{self, Cell, Cut};
use super::parts::{Part, groups, joined};
use super::request::{Kind, Plan, Prefix, Site};
use super::simplify::Context;
use super::{Indices, LoopIndex, LoopNode, LoopRange, index, point, proof, whole};
use crate::algebra::{Floor, Side};
use crate::name::Var;
use crate::schedule::loops::shape::{Form, Need};
use crate::solver::Formula;
use crate::{Affine, Cap, Error, Int, Name, Result, invalid};
use std::rc::Rc;

/// The calls and cells of one program beyond one per statement.
const EXTRA: usize = 1024;

/// What the enclosing nodes prove, and what they leave to do.
#[derive(Clone)]
struct Scope {
    context: Rc<Context>,
    prefix: Rc<Prefix>,
    /// Whether the next scan that varies is cut at constants.
    outermost: bool,
}

impl Scope {
    /// The scope where `level` has the value `x`, which is in `ranges` or is `equal`.
    fn bind(
        &self,
        level: usize,
        x: Var,
        ranges: &[LoopRange],
        equal: Option<&Affine>,
    ) -> Result<Self> {
        let context = self.context.within(x, ranges, equal)?;
        Ok(self.at(level, &Affine::variable(x)).inside(context))
    }

    fn at(&self, level: usize, value: &Affine) -> Self {
        if !self.prefix.reads(level) {
            return self.clone();
        }
        Self { prefix: self.prefix.at(level, value).into(), ..self.clone() }
    }

    fn inside(self, context: Context) -> Self {
        Self { context: context.into(), ..self }
    }
}

/// The nodes `body` for each value of an index in `ranges`. Without a node, nothing runs.
#[derive(Default)]
struct Loop {
    ranges: Vec<LoopRange>,
    body: Vec<LoopNode>,
}

impl Loop {
    /// Extend the last range over `next` if both run the same nodes.
    fn join(&mut self, next: &Self) -> bool {
        match (self.ranges.as_mut_slice(), next.ranges.as_slice()) {
            ([range], [more]) => self.body == next.body && range.extend(more),
            _ => false,
        }
    }
}

/// One index and the statements inside it.
struct Scan<'a> {
    x: Var,
    level: usize,
    parts: &'a [Part],
    /// Whether the index can have several values.
    varies: bool,
}

impl Scan<'_> {
    /// The parts that own a range of `cell`.
    fn active(&self, cell: &Cell) -> Vec<Part> {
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

/// Indices that no level has. Nodes side by side share them.
#[derive(Clone, Copy)]
struct Fresh(usize);

impl Fresh {
    fn next(&mut self) -> Var {
        self.0 += 1;
        Side::Temporary.var(self.0 - 1)
    }
}

struct Generator {
    plan: Plan,
    spent: usize,
    limit: usize,
    names: Fresh,
}

/// The nodes that run `parts` in the order of their levels.
pub(super) fn lower(parts: &[Part], plan: Plan, context: &Context) -> Result<Vec<LoopNode>> {
    plan.check(parts)?;
    let width = parts.iter().map(|part| part.levels.len()).max().unwrap_or_default();
    let mut generator =
        Generator { plan, spent: 0, limit: parts.len() + EXTRA, names: Fresh(width) };
    let prefix = generator.plan.prefix().into();
    let scope = Scope { context: context.clone().into(), prefix, outermost: true };
    let nodes = generator.lower(parts, 0, &scope)?;
    generator.plan.finish(parts, context)?;
    Ok(nodes)
}

/// The nodes that run `body` for each value of `x` in `ranges`.
fn bind(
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
fn apart(cell: &Cell, cut: &Cut, x: Var, context: &Context) -> Result<[Cell; 3]> {
    let mut sides = [Cell::new(), Cell::new(), Cell::new()];
    for (i, range) in cell {
        for (side, ranges) in sides.iter_mut().zip(cut.split(range)) {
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
    fn spend(&mut self, more: usize) -> Result<()> {
        self.spent += more;
        if self.spent > self.limit { Err(Error::cap(Cap::LoopCopies)) } else { Ok(()) }
    }

    fn lower(&mut self, parts: &[Part], level: usize, scope: &Scope) -> Result<Vec<LoopNode>> {
        let parts = &*joined(parts, level);
        let Some(first) = parts.first() else { return Ok(Vec::new()) };
        let starts = |mark: &&(usize, Name)| {
            mark.0 == level && parts.iter().all(|part| part.marks.contains(mark))
        };
        let names: Vec<Name> = first.marks.iter().filter(starts).map(|mark| mark.1).collect();
        let mut nodes = self.nodes(parts, level, scope)?;
        for name in names.into_iter().rev() {
            let (tests, context, prefix) = (Formula::all([]), &scope.context, &scope.prefix);
            let site = Site { parts, level, tests, context, prefix };
            nodes = self.marked(name, nodes, &site, None)?;
        }
        Ok(nodes)
    }

    fn nodes(&mut self, parts: &[Part], level: usize, scope: &Scope) -> Result<Vec<LoopNode>> {
        if let [part] = parts {
            let (closed, width) = (!part.is_open(), part.levels.len());
            let quiet = closed
                && part.marks.iter().all(|&(at, _)| at < level)
                && !self.plan.asks(parts, level..width, &Kind::ALL);
            if closed && (level >= width || quiet) {
                self.spend(1)?;
                return self.call(part, &scope.context);
            }
            if level < width && (closed || part.is_fixed(level)) {
                return self.once(parts, level, scope);
            }
        }
        let Some(groups) = groups(parts, level) else { return self.scan(parts, level, scope) };
        let mut nodes = Vec::new();
        for group in groups {
            nodes.extend(self.once(&group, level, scope)?);
        }
        Ok(nodes)
    }

    /// A level that has one value for all `parts`, which the enclosing nodes give.
    fn once(&mut self, parts: &[Part], level: usize, scope: &Scope) -> Result<Vec<LoopNode>> {
        let Some(value) = parts[0].levels.get(level) else {
            return self.lower(parts, level + 1, scope);
        };
        let floor = Floor { numerator: value.value.clone(), divisor: value.divisor.clone() };
        let known = value.value.variables().all(|x| !parts[0].free.contains(&x));
        let mut binding = None;
        let mut inner = scope.clone();
        if let Some(value) = floor.exact().filter(|_| known) {
            inner = scope.at(level, &value);
        } else if known && scope.prefix.reads(level) {
            // A request reads the value, which has no affine form.
            let x = Side::Temporary.var(level);
            inner = scope.at(level, &Affine::variable(x)).inside(scope.context.bound(x, &floor)?);
            binding = Some((LoopIndex::of(x), floor));
        }
        let mut body = self.lower(parts, level + 1, &inner)?;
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
    fn scan(&mut self, parts: &[Part], level: usize, scope: &Scope) -> Result<Vec<LoopNode>> {
        let mut parts = parts.to_vec();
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
            let body = self.lower(&parts, level + 1, &inner)?;
            let (index, value) = (LoopIndex::of(x), whole(value.clone()));
            let node = (!body.is_empty()).then(|| LoopNode::Let { index, value, body });
            let (tests, parts) = (Formula::all([]), parts.as_slice());
            let (context, prefix) = (&scope.context, &inner.prefix);
            let site = Site { parts, level, tests, context, prefix };
            return self.settle(node.into_iter().collect(), &site, Some(x), true);
        }
        let scan = Scan { x, level, parts: &parts, varies: value.is_none() };
        let mut cells = vec![ranges];
        for region in &scope.prefix.regions {
            for cut in region.cuts(x, level)? {
                cells = self.refine(cells, &cut, x, &scope.context)?;
            }
        }
        let mut nodes = Vec::new();
        for cell in cells {
            nodes.extend(self.loops(&scan, cell, scope)?);
        }
        Ok(nodes)
    }

    /// Cut each cell. A cell that lies on one side stays as it is.
    fn refine(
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

    /// Cells where each range of `cell` is either everywhere or nowhere.
    fn separate(&mut self, cell: Cell, x: Var, context: &Context) -> Result<Vec<Cell>> {
        let mut cuts: Vec<Cut> = Vec::new();
        for (_, range) in &cell {
            let cut = range.into();
            if !cuts.contains(&cut) {
                cuts.push(cut);
            }
        }
        cuts.iter().try_fold(vec![cell], |cells, cut| self.refine(cells, cut, x, context))
    }

    /// The cells of `cell` that the separation of its loops asks for.
    fn separated(&mut self, scan: &Scan, cell: Cell, scope: &Scope) -> Result<Vec<Cell>> {
        let &Scan { x, level, parts, varies } = scan;
        let mut form = None;
        if self.plan.asks(parts, level..=level, &[Kind::Separation]) {
            let ranges: Vec<_> = cell.iter().map(|(_, range)| range.clone()).collect();
            let (active, inner) = (scan.active(&cell), scope.at(level, &Affine::variable(x)));
            let (tests, context) = (scan.tests(&ranges), &scope.context);
            let site = Site { parts: &active, level, tests, context, prefix: &inner.prefix };
            form = self.plan.form(&site, Kind::Separation)?;
        }
        match form {
            Some(Form::Separate) => self.separate(cell, x, &scope.context),
            None if scope.outermost && varies => Ok(cuts::constant(cell, parts.len())),
            _ => Ok(vec![cell]),
        }
    }

    /// The loops of one cell of the regions.
    fn loops(&mut self, scan: &Scan, cell: Cell, scope: &Scope) -> Result<Vec<LoopNode>> {
        let &Scan { x, level, parts, varies } = scan;
        let cells = self.separated(scan, cell, scope)?;
        let scope = &Scope { outermost: scope.outermost && !varies, ..scope.clone() };
        let requested = self.plan.asks(parts, level..=level, &[Kind::Copies, Kind::Mark]);
        let mut nodes = Vec::new();
        let mut loops: Vec<Loop> = Vec::new();
        for cell in cells {
            if requested {
                nodes.extend(self.requested(scan, &cell, scope)?);
                continue;
            }
            let next = self.inside(scan, &cell, scope)?;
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
        let body = self.lower(&scan.active(cell), scan.level + 1, &inner)?;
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
        let copies = self.plan.form(&site, Kind::Copies)?;
        let copies = copies.filter(|form| !matches!(form, Form::Unroll { by: 1, .. }));
        if copies.is_some() {
            let cells = self.even(cell.clone(), x, context)?;
            if cells.len() > 1 {
                let mut nodes = Vec::new();
                for cell in cells {
                    nodes.extend(self.requested(scan, &cell, scope)?);
                }
                return Ok(nodes);
            }
        }
        let names = self.names;
        let nodes = match copies {
            Some(Form::Unroll { by, aligned }) => {
                self.unroll(scan, cell, &site, &ranges, (by, aligned), scope)
            }
            Some(_) => self.flat(scan, cell, &site, &ranges, scope),
            None => {
                let nodes = self.plain(scan, cell, scope)?;
                self.settle(nodes, &site, Some(x), false)
            }
        };
        self.names = names;
        nodes
    }

    /// A loop over blocks of iterations, with a copy of the body for each iteration of a block.
    fn unroll(
        &mut self,
        scan: &Scan,
        cell: &Cell,
        site: &Site,
        ranges: &[LoopRange],
        (by, aligned): (u32, bool),
        scope: &Scope,
    ) -> Result<Vec<LoopNode>> {
        let &Scan { x, level, .. } = scan;
        let names = &mut self.names;
        let all = Blocks::new(x, ranges, (by, aligned), &scope.context, &mut || names.next())?;
        let scope = scope.clone().inside(all.names.define(&scope.context)?);
        let context = &scope.context;
        let (q, numbers) = &all.number;
        let (q, blocks) = (*q, std::slice::from_ref(numbers));
        if !context.allows(&numbers.tests(&Affine::variable(q)))? {
            // The loop is shorter than a block.
            let nodes = self.plain(scan, cell, &scope)?;
            let nodes = self.settle(nodes, &Site { context, ..site.clone() }, Some(x), false)?;
            return Ok(all.names.bind(nodes));
        }
        let [before, _, after] = apart(cell, &all.cut, x, context)?;
        let mut nodes = self.plain(scan, &before, &scope)?;
        let around = scope.clone().inside(context.within(q, blocks, point(blocks.iter()))?);
        let mut copies = Vec::new();
        for c in 0..by {
            let value = all.first.clone() + Affine::constant(&all.range.step * Int::from(c));
            let inner = around.bind(level, x, std::slice::from_ref(&all.range), Some(&value))?;
            copies.extend(self.copy(scan, cell, value, &inner)?);
        }
        if !copies.is_empty() {
            let loops = bind(q, level, blocks.to_vec(), copies, context)?;
            let Cut { lower, upper, .. } = all.cut;
            let inside = LoopRange { lower, upper, ..all.range };
            let tests = inside.tests(&Affine::variable(x));
            let site = Site { tests, context, ..site.clone() };
            nodes.extend(self.settle(loops, &site, Some(x), false)?);
        }
        nodes.extend(self.plain(scan, &after, &scope)?);
        Ok(all.names.bind(nodes))
    }

    /// A copy of the body for each value of the index.
    fn flat(
        &mut self,
        scan: &Scan,
        cell: &Cell,
        site: &Site,
        ranges: &[LoopRange],
        scope: &Scope,
    ) -> Result<Vec<LoopNode>> {
        let &Scan { x, level, .. } = scan;
        let names = &mut self.names;
        let all = Flat::new(x, ranges, level, &scope.context, &mut || names.next())?;
        self.spend(all.count)?;
        let scope = scope.clone().inside(all.names.define(&scope.context)?);
        let context = &scope.context;
        let mut nodes = Vec::new();
        for c in 0..all.count {
            let value = all.first.clone() + Affine::constant(&all.range.step * Int::from(c));
            let mut here = Vec::with_capacity(ranges.len());
            for range in ranges {
                let tests = range.tests(&value);
                if context.allows(&tests)? {
                    here.push((vec![], tests));
                }
            }
            if here.is_empty() {
                continue;
            }
            let inner = scope.bind(level, x, ranges, Some(&value))?;
            if let Some(copy) = self.copy(scan, cell, value, &inner)? {
                nodes.extend(context.guarded(here, copy)?);
            }
        }
        let tests = all.range.tests(&Affine::variable(x));
        let nodes = self.settle(nodes, &Site { tests, context, ..site.clone() }, Some(x), true)?;
        Ok(all.names.bind(nodes))
    }

    /// The body where the index has the value `value`, if something runs there.
    fn copy(
        &mut self,
        scan: &Scan,
        cell: &Cell,
        value: Affine,
        scope: &Scope,
    ) -> Result<Option<LoopNode>> {
        let body = self.lower(&scan.active(cell), scan.level + 1, scope)?;
        let (index, value) = (LoopIndex::of(scan.x), whole(value));
        Ok((!body.is_empty()).then(|| LoopNode::Let { index, value, body }))
    }

    /// The loop of one cell without copies.
    fn plain(&mut self, scan: &Scan, cell: &Cell, scope: &Scope) -> Result<Vec<LoopNode>> {
        let Loop { ranges, body } = self.inside(scan, cell, scope)?;
        if body.is_empty() {
            return Ok(body);
        }
        bind(scan.x, scan.level, ranges, body, &scope.context)
    }

    /// Prove the needs of finished loops and add their mark. `copies` says that all `nodes` are
    /// inside the loop, which has none of its own.
    fn settle(
        &mut self,
        mut nodes: Vec<LoopNode>,
        site: &Site,
        x: Option<Var>,
        copies: bool,
    ) -> Result<Vec<LoopNode>> {
        if nodes.is_empty() || !self.plan.asks(site.parts, site.level..=site.level, &Kind::ALL) {
            return Ok(nodes);
        }
        for need in self.plan.needs(site)? {
            match need {
                Need::Fixed if copies => {}
                Need::Fixed => proof::fixed(&mut nodes, site.context)?,
                Need::Plain => proof::plain(&mut nodes, site.context, copies)?,
            }
        }
        if copies {
            // A loop with one iteration has these forms already.
            self.plan.form(site, Kind::Separation)?;
            self.plan.form(site, Kind::Copies)?;
        }
        if let Some(Form::Mark(name)) = self.plan.form(site, Kind::Mark)? {
            return self.marked(name, nodes, site, x);
        }
        Ok(nodes)
    }

    /// The call of a statement whose coordinates all have a value.
    fn call(&mut self, part: &Part, context: &Context) -> Result<Vec<LoopNode>> {
        let (tests, parts) = (Formula::all([]), std::slice::from_ref(part));
        let &Part { name, arity, .. } = part;
        let own = self.plan.lookups(name, false).filter(|lookup| lookup.arity == arity);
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
        let own = self.plan.lookups(name, true);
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
