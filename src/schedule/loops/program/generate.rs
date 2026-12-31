//! The nodes that run parts in the order of their levels.
//!
//! `lower` runs one level and calls itself for the next one. A level with one value is `once`. A
//! level that varies is a `scan`: regions and separation cut the values of its index into cells,
//! and each cell becomes a [`Run`]. `unroll` and `flat` replace a run by copies. `settle` then
//! proves the needs of the finished loops and adds their mark.
use super::context::Context;
use super::copies::{Blocks, Flat, Fresh};
use super::cuts::{self, Cell, Cut};
use super::parts::{Part, groups, joined, present};
use super::proof::Extent;
use super::request::{Copies, Kind, Plan, Prefix, Site};
use super::{Indices, LoopIndex, LoopNode, LoopRange, index, point, union, whole};
use crate::algebra::{Floor, Side};
use crate::name::Var;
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
    /// The run over the ranges of `cell`, if one of them has a value in `context`.
    fn run(&self, cell: Cell, context: &Context) -> Result<Option<Run>> {
        let ranges = context.distinct(self.x, cell.iter().map(|(_, range)| range.clone()))?;
        let own = cell.chunk_by(|a, b| a.0 == b.0).map(|own| self.parts[own[0].0].clone());
        let (x, level, parts) = (self.x, self.level, own.collect());
        Ok((!ranges.is_empty()).then_some(Run { x, level, cell, ranges, parts }))
    }
}

/// The values of an index between two cuts and the statements that run there.
struct Run {
    x: Var,
    level: usize,
    cell: Cell,
    /// The ranges of the cell, each value once if possible.
    ranges: Vec<LoopRange>,
    parts: Vec<Part>,
}

impl Run {
    fn site<'a>(&'a self, tests: Formula, scope: &'a Scope) -> Site<'a> {
        let &Self { x, level, ref parts, .. } = self;
        let prefix = scope.at(level, &Affine::variable(x)).prefix;
        Site { parts, level, x: Some(x), tests, context: &scope.context, prefix }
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
        self.afford(more)?;
        self.spent += more;
        Ok(())
    }

    /// Check that `more` calls or cells are within the limit.
    fn afford(&self, more: usize) -> Result<()> {
        if self.spent.saturating_add(more) > self.limit {
            return Err(Error::cap(Cap::LoopCopies));
        }
        Ok(())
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
            let (context, prefix) = (&scope.context, scope.prefix.clone());
            let site = Site { parts, level, x: None, tests: Formula::all([]), context, prefix };
            nodes = self.marked(name, nodes, &site)?;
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
        self.single(body, parts, level, None, &Scope { prefix: inner.prefix, ..scope.clone() })
    }

    /// Finish `body` for the only value of a level, where `scope` is around it.
    fn single(
        &mut self,
        body: Vec<LoopNode>,
        parts: &[Part],
        level: usize,
        x: Option<Var>,
        scope: &Scope,
    ) -> Result<Vec<LoopNode>> {
        let (context, prefix) = (&scope.context, scope.prefix.clone());
        let site = Site { parts, level, x, tests: Formula::all([]), context, prefix };
        if !body.is_empty() && self.plan.asks(parts, level..=level, &Kind::ALL) {
            self.plan.meet(&site)?;
        }
        self.settle(body, &site, &Extent::Single)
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
            let around = Scope { prefix: inner.prefix, ..scope.clone() };
            return self.single(node.into_iter().collect(), &parts, level, Some(x), &around);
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

    /// Cut each cell. A cell stays whole if `cut` holds none or all of its values.
    fn refine(
        &mut self,
        cells: Vec<Cell>,
        cut: &Cut,
        x: Var,
        context: &Context,
    ) -> Result<Vec<Cell>> {
        let mut refined = Vec::with_capacity(cells.len());
        for cell in cells {
            let [before, during, after] = apart(&cell, cut, x, context)?;
            if during.is_empty() || before.is_empty() && after.is_empty() {
                refined.push(cell);
                continue;
            }
            let sides = [before, during, after].into_iter().filter(|side| !side.is_empty());
            let start = refined.len();
            refined.extend(sides);
            self.spend(refined.len() - start - 1)?;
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
        let mut separate = None;
        if self.plan.asks(scan.parts, scan.level..=scan.level, &[Kind::Separation]) {
            let Some(run) = scan.run(cell.clone(), &scope.context)? else { return Ok(vec![]) };
            let site = run.site(union(&run.ranges, run.x), scope);
            separate = self.plan.separation(&site)?;
        }
        match separate {
            Some(true) => self.separate(cell, scan.x, &scope.context),
            None if scope.outermost && scan.varies => Ok(cuts::constant(cell, scan.parts.len())),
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
            let Some(run) = scan.run(cell, &scope.context)? else { continue };
            if requested {
                nodes.extend(self.requested(scan, &run, scope)?);
                continue;
            }
            let body = self.inside(&run, scope)?;
            let next = Loop { ranges: run.ranges, body };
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

    /// The later levels of the parts in `run`.
    fn inside(&mut self, run: &Run, scope: &Scope) -> Result<Vec<LoopNode>> {
        let inner = scope.bind(run.level, run.x, &run.ranges, point(run.ranges.iter()))?;
        self.lower(&run.parts, run.level + 1, &inner)
    }

    /// The loop of `run` without copies.
    fn plain(&mut self, run: &Run, scope: &Scope) -> Result<Vec<LoopNode>> {
        let body = self.inside(run, scope)?;
        if body.is_empty() {
            return Ok(body);
        }
        bind(run.x, run.level, run.ranges.clone(), body, &scope.context)
    }

    /// The loops of `run` where a request can ask for copies, a mark or a proof.
    fn requested(&mut self, scan: &Scan, run: &Run, scope: &Scope) -> Result<Vec<LoopNode>> {
        let site = run.site(union(&run.ranges, run.x), scope);
        let Some(copies) = self.plan.copies(&site)? else {
            let nodes = self.plain(run, scope)?;
            return self.settle(nodes, &site, &Extent::Loop(run.x));
        };
        let names = self.names;
        let mut nodes = Vec::new();
        for cell in self.even(run.cell.clone(), run.x, &scope.context)? {
            let Some(run) = scan.run(cell, &scope.context)? else { continue };
            nodes.extend(match copies {
                Copies::Blocks { by, aligned } => self.unroll(scan, &run, (by, aligned), scope)?,
                Copies::All => self.flat(&run, scope)?,
            });
            self.names = names;
        }
        Ok(nodes)
    }

    /// A loop over blocks of iterations, with a copy of the body for each iteration of a block.
    fn unroll(
        &mut self,
        scan: &Scan,
        run: &Run,
        (by, aligned): (u32, bool),
        scope: &Scope,
    ) -> Result<Vec<LoopNode>> {
        let &Run { x, level, .. } = run;
        let all = Blocks::new(x, &run.ranges, (by, aligned), &scope.context, &mut self.names)?;
        let scope = scope.clone().inside(all.names.define(&scope.context)?);
        let context = &scope.context;
        let (q, numbers) = &all.number;
        let (q, blocks) = (*q, std::slice::from_ref(numbers));
        if !context.allows(&union(blocks, q))? {
            // The loop is shorter than a block.
            let nodes = self.plain(run, &scope)?;
            let site = run.site(union(&run.ranges, x), &scope);
            return Ok(all.names.bind(self.settle(nodes, &site, &Extent::Loop(x))?));
        }
        let [before, _, after] = apart(&run.cell, &all.cut, x, context)?;
        let mut nodes = Vec::new();
        if let Some(before) = scan.run(before, context)? {
            nodes = self.plain(&before, &scope)?;
        }
        let around = scope.clone().inside(context.within(q, blocks, point(blocks.iter()))?);
        let mut copies = Vec::new();
        for c in 0..by {
            let value = all.first.clone() + Affine::constant(&all.range.step * Int::from(c));
            let inner = around.bind(level, x, std::slice::from_ref(&all.range), Some(&value))?;
            copies.extend(self.copy(run, value, &inner)?);
        }
        if !copies.is_empty() {
            let loops = bind(q, level, blocks.to_vec(), copies, context)?;
            let Cut { lower, upper, .. } = all.cut;
            let inside = LoopRange { lower, upper, ..all.range };
            let site = run.site(inside.tests(&Affine::variable(x)), &scope);
            nodes.extend(self.settle(loops, &site, &Extent::Loop(q))?);
        }
        if let Some(after) = scan.run(after, context)? {
            nodes.extend(self.plain(&after, &scope)?);
        }
        Ok(all.names.bind(nodes))
    }

    /// A copy of the body for each value of the index.
    fn flat(&mut self, run: &Run, scope: &Scope) -> Result<Vec<LoopNode>> {
        let &Run { x, level, ref ranges, .. } = run;
        let all = Flat::new(x, ranges, &scope.context, &mut self.names)?;
        self.afford(all.count)?;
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
            if let Some(copy) = self.copy(run, value, &inner)? {
                nodes.extend(context.guarded(here, copy)?);
            }
        }
        let site = run.site(union(ranges, x), &scope);
        let nodes = self.settle(nodes, &site, &Extent::Copies(ranges))?;
        Ok(all.names.bind(nodes))
    }

    /// The body where the index has the value `value`, if something runs there.
    fn copy(&mut self, run: &Run, value: Affine, scope: &Scope) -> Result<Option<LoopNode>> {
        let body = self.lower(&run.parts, run.level + 1, scope)?;
        let (index, value) = (LoopIndex::of(run.x), whole(value));
        Ok((!body.is_empty()).then(|| LoopNode::Let { index, value, body }))
    }

    /// Prove the needs of finished loops and add their mark.
    fn settle(
        &mut self,
        mut nodes: Vec<LoopNode>,
        site: &Site,
        extent: &Extent,
    ) -> Result<Vec<LoopNode>> {
        if nodes.is_empty() || !self.plan.asks(site.parts, site.level..=site.level, &[Kind::Mark]) {
            return Ok(nodes);
        }
        for need in self.plan.needs(site)? {
            need.prove(&mut nodes, site, extent)?;
        }
        match self.plan.mark(site)? {
            Some(name) => self.marked(name, nodes, site),
            None => Ok(nodes),
        }
    }

    /// The call of a statement whose coordinates all have a value.
    fn call(&mut self, part: &Part, context: &Context) -> Result<Vec<LoopNode>> {
        let tests = Formula::all([]);
        let &Part { name, arity, .. } = part;
        let own = self.plan.lookups(name, false).filter(|lookup| lookup.arity == arity);
        let present = || part.present(&tests, None);
        let Some((indices, slots)) = index::indices(own, present, None, context)? else {
            return Ok(vec![]);
        };
        self.spend(1 + further(&indices))?;
        context
            .guarded(part.runs(&tests, None)?, slots.bind(LoopNode::Call { name, arity, indices }))
    }

    /// `nodes` inside a mark, which runs only if one of the parts has an instance where the index
    /// passes the tests of `site`.
    fn marked(&mut self, name: Name, nodes: Vec<LoopNode>, site: &Site) -> Result<Vec<LoopNode>> {
        if nodes.is_empty() {
            return Ok(nodes);
        }
        let Site { parts, level, x, tests, context, prefix } = site;
        let mut any = Vec::new();
        for part in *parts {
            any.extend(part.runs(tests, *x)?);
        }
        let own = self.plan.lookups(name, true);
        if let Some(lookup) = own.clone().find(|lookup| lookup.arity != *level) {
            let arity = lookup.arity;
            return Err(invalid(format!("mark {name} has {level} levels around it, not {arity}")));
        }
        let (values, present) = (Some(&prefix.values), || present(parts, tests, *x));
        let Some((indices, slots)) = index::indices(own, present, values, context)? else {
            return Ok(vec![]);
        };
        self.spend(further(&indices))?;
        let node = LoopNode::Mark { name, level: *level, indices, body: nodes };
        context.guarded(any, slots.bind(node))
    }
}

/// The cases beyond one for each index.
fn further(indices: &[Indices]) -> usize {
    indices.iter().map(|index| index.cases.len().saturating_sub(1)).sum()
}
