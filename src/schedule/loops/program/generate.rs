//! The nodes that run parts in the order of their levels.
//!
//! `lower` runs one level and calls itself for the next one. A level with one value is `once`. A
//! level that varies is a `scan`: regions and separation cut the values of its index into cells,
//! and each cell becomes a [`Segment`]. `unroll` and `flat` replace a segment by copies. `settled`
//! proves the needs of the finished loops and puts them inside their mark.
use super::context::Context;
use super::copies::{Blocks, Flat, Fresh};
use super::cuts::{self, Cell, Cut};
use super::parts::{Part, groups, joined, present};
use super::proof::Extent;
use super::request::{Copies, Plan, Prefix, Separation, Site};
use super::{Indices, LoopIndex, LoopNode, LoopRange, index, point, union};
use crate::algebra::{Floor, Side};
use crate::name::Var;
use crate::solver::{Clause, Formula};
use crate::{Affine, Cap, Error, Name, Result, invalid};
use std::borrow::Cow;
use std::collections::BTreeSet;
use std::rc::Rc;

/// The calls and cells of one program beyond one per statement.
const EXTRA: usize = 16384;

/// The alternatives of one statement in the condition of a mark.
const ALTERNATIVES: usize = 32;

/// What the enclosing nodes prove, and what they leave to do.
#[derive(Clone)]
struct Scope {
    context: Rc<Context>,
    prefix: Rc<Prefix>,
    /// Whether the next scan that varies is cut at constants.
    outermost: bool,
    /// The names that copies can take here.
    fresh: Fresh,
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
        let context = equal.map(|value| self.context.equals(x, value));
        let context = context.as_ref().unwrap_or(&self.context).within(x, ranges)?;
        Ok(self.at(level, &Affine::variable(x)).under(context))
    }

    fn at(&self, level: usize, value: &Affine) -> Self {
        if !self.prefix.reads(level) {
            return self.clone();
        }
        Self { prefix: self.prefix.at(level, value).into(), ..self.clone() }
    }

    fn under(self, context: Context) -> Self {
        Self { context: context.into(), ..self }
    }
}

/// One index and the statements inside it.
struct Axis<'a> {
    x: Var,
    level: usize,
    parts: &'a [Part],
    /// Whether the index can have several values.
    varies: bool,
}

impl<'a> Axis<'a> {
    /// The segment over the ranges of `cell`, if one of them has a value in `context`.
    fn segment(&self, cell: Cell, context: &Context) -> Result<Option<Segment<'a>>> {
        let ranges = context.distinct(self.x, cell.iter().map(|(_, range)| range.clone()))?;
        let ranges = context.connected(self.x, ranges)?;
        let own = cell.chunk_by(|a, b| a.0 == b.0).map(|own| &self.parts[own[0].0]);
        let is_whole = own.clone().count() == self.parts.len();
        let parts = if is_whole { self.parts.into() } else { own.cloned().collect() };
        let &Self { x, level, .. } = self;
        Ok((!ranges.is_empty()).then_some(Segment { x, level, cell, ranges, parts }))
    }

    /// `cells`, where neighbours are one cell if one loop can run both without a new test.
    fn joined(&self, cells: Vec<Cell>, context: &Context) -> Result<Vec<Cell>> {
        let mut joined: Vec<Cell> = Vec::with_capacity(cells.len());
        for cell in cells {
            if let Some(last) = joined.last_mut()
                && self.agree(last, &cell, context)?
            {
                let mut both: Cell = last.iter().chain(&cell).cloned().collect();
                both.sort_by_key(|(part, _)| *part);
                let segment = self.segment(both, context)?;
                if let Some(Segment { cell, ranges, .. }) = segment
                    && ranges.len() == 1
                {
                    *last = cell;
                    continue;
                }
            }
            joined.push(cell);
        }
        Ok(joined)
    }

    /// Whether the same statements run in both cells, with the same tests in the body.
    fn agree(&self, a: &Cell, b: &Cell, context: &Context) -> Result<bool> {
        let of = |cell: &Cell, twin: &Part| -> Vec<_> {
            let part = |(i, range): &(usize, LoopRange)| (&self.parts[*i], range.clone());
            cell.iter().map(part).filter(|(part, _)| part.is_twin(twin, self.level + 1)).collect()
        };
        let later = |own: Vec<(&Part, LoopRange)>| {
            let mut later = BTreeSet::new();
            for (part, range) in own {
                later.extend(part.later(&range.tests_of(self.x), context)?);
            }
            let covers = |a: &Clause, b: &Clause| a != b && a.iter().all(|atom| b.contains(atom));
            let all = later.clone();
            later.retain(|row| !all.iter().any(|other| covers(other, row)));
            Ok::<_, Error>(later)
        };
        let twins: Vec<_> = a.iter().chain(b).map(|(i, _)| &self.parts[*i]).collect();
        if twins.iter().any(|twin| of(a, twin).is_empty() || of(b, twin).is_empty()) {
            return Ok(false);
        }
        for twin in twins {
            if later(of(a, twin))? != later(of(b, twin))? {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

/// The values of an index between two cuts and the statements that run there.
struct Segment<'a> {
    x: Var,
    level: usize,
    cell: Cell,
    /// The ranges of the cell, each value once if possible.
    ranges: Vec<LoopRange>,
    parts: Cow<'a, [Part]>,
}

impl Segment<'_> {
    fn site<'s>(&'s self, tests: Formula, scope: &'s Scope) -> Site<'s> {
        let &Self { x, level, ref parts, .. } = self;
        let prefix = scope.at(level, &Affine::variable(x)).prefix;
        Site { parts, level, x: Some(x), tests, prefix }
    }
}

struct Generator {
    plan: Plan,
    spent: usize,
    limit: usize,
}

/// The nodes that run `parts` in the order of their levels.
pub(super) fn lower(parts: &[Part], plan: Plan, context: &Context) -> Result<Vec<LoopNode>> {
    plan.check(parts)?;
    let width = parts.iter().map(|part| part.levels.len()).max().unwrap_or_default();
    let mut generator = Generator { plan, spent: 0, limit: parts.len() + EXTRA };
    let prefix = generator.plan.prefix().into();
    let fresh = Fresh(width);
    let scope = Scope { context: context.clone().into(), prefix, outermost: true, fresh };
    let nodes = generator.lower(parts, 0, &scope)?;
    generator.plan.finish(parts, context)?;
    Ok(nodes)
}

/// `body` where `x` has the value `value`.
fn let_node(x: Var, value: impl Into<Floor>, body: Vec<LoopNode>) -> Vec<LoopNode> {
    if body.is_empty() {
        return body;
    }
    vec![LoopNode::Let { index: LoopIndex::of(x), value: value.into(), body }]
}

/// The nodes that run `body` for each value of `x` in `ranges`.
fn looped(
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
    context.guarded(any, let_node(x, value, body))
}

/// The ranges of `cell` before `cut`, in it and after it, without those that hold no value.
fn apart(cell: &Cell, cut: &Cut, x: Var, context: &Context) -> Result<[Cell; 3]> {
    let mut sides = [Cell::new(), Cell::new(), Cell::new()];
    for own in cell.chunk_by(|a, b| a.0 == b.0) {
        let mut ranges = [vec![], vec![], vec![]];
        for (_, range) in own {
            for (all, more) in ranges.iter_mut().zip(cut.split(range)) {
                all.extend(more);
            }
        }
        for (side, ranges) in sides.iter_mut().zip(ranges) {
            side.extend(context.distinct(x, ranges)?.into_iter().map(|range| (own[0].0, range)));
        }
    }
    Ok(sides)
}

impl Generator {
    /// Count `more` calls or ranges.
    fn spend(&mut self, more: usize) -> Result<()> {
        self.afford(more)?;
        self.spent += more;
        Ok(())
    }

    /// Check that `more` calls or ranges are within the limit.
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
        if names.is_empty() {
            return self.nodes(parts, level, scope);
        }
        let prefix = scope.prefix.clone();
        let site = Site { parts, level, x: None, tests: Formula::all([]), prefix };
        self.marked(&names, &site, scope, |generator, scope| generator.nodes(parts, level, scope))
    }

    fn nodes(&mut self, parts: &[Part], level: usize, scope: &Scope) -> Result<Vec<LoopNode>> {
        if let [part] = parts {
            let (closed, width) = (!part.is_open(), part.levels.len());
            let is_quiet = closed
                && part.marks.iter().all(|&(at, _)| at < level)
                && !self.plan.touches(parts, level..width);
            if is_quiet {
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
        // Where a request reads the value, it needs an affine form or a name.
        let mut around = scope.clone();
        let mut binding = None;
        if scope.prefix.reads(level) && parts[0].is_fixed(level) {
            let floor = Floor { numerator: value.value.clone(), divisor: value.divisor.clone() };
            if let Some(value) = floor.exact() {
                around = scope.at(level, &value);
            } else {
                let x = Side::Temporary.var(level);
                around = scope.at(level, &Affine::variable(x));
                binding = Some((x, floor));
            }
        }
        self.single(parts, level, None, &around, |generator, scope| {
            let Some((x, value)) = binding else { return generator.lower(parts, level + 1, scope) };
            let inner = scope.clone().under(scope.context.bound(x, &value)?);
            Ok(let_node(x, value, generator.lower(parts, level + 1, &inner)?))
        })
    }

    /// The nodes of `body` for the only value of a level, which the prefix of `scope` has.
    fn single(
        &mut self,
        parts: &[Part],
        level: usize,
        x: Option<Var>,
        scope: &Scope,
        body: impl FnOnce(&mut Self, &Scope) -> Result<Vec<LoopNode>>,
    ) -> Result<Vec<LoopNode>> {
        let prefix = scope.prefix.clone();
        let site = Site { parts, level, x, tests: Formula::all([]), prefix };
        self.plan.meet(&site, &scope.context)?;
        self.settled(&site, &Extent::Single, scope, body)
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
            let around = scope.at(level, &Affine::variable(x));
            return self.single(&parts, level, Some(x), &around, |generator, scope| {
                // The call tests what the last binding leaves open.
                let inner = scope.at(level, &Affine::variable(x));
                let inner = inner.under(scope.context.equals(x, value));
                Ok(let_node(x, value.clone(), generator.lower(&parts, level + 1, &inner)?))
            });
        }
        let axis = Axis { x, level, parts: &parts, varies: value.is_none() };
        let mut cells = vec![ranges];
        for region in &scope.prefix.regions {
            for cut in region.cuts(x, level)? {
                cells = self.refine(cells, &cut, x, &scope.context)?;
            }
        }
        let mut nodes = Vec::new();
        for cell in cells {
            nodes.extend(self.loops(&axis, cell, scope)?);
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
            let sides = [before, during, after];
            let ranges: usize = sides.iter().map(Vec::len).sum();
            self.spend(ranges.saturating_sub(cell.len()))?;
            refined.extend(sides.into_iter().filter(|side| !side.is_empty()));
        }
        Ok(refined)
    }

    /// Cells where the values of all parts have the same bounds and guard, so that they only differ in
    /// their remainders.
    fn even(&mut self, cell: Cell, x: Var, context: &Context) -> Result<Vec<Cell>> {
        let mut ranges = Vec::new();
        for own in cell.chunk_by(|a, b| a.0 == b.0) {
            let own = own.iter().map(|(_, range)| range.clone()).collect();
            ranges.extend(context.connected(x, own)?);
        }
        for range in context.distinct(x, ranges)? {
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
    fn separated(&mut self, axis: &Axis, cell: Cell, scope: &Scope) -> Result<Vec<Cell>> {
        let mut separation = Separation::Constant;
        if self.plan.separates(axis.parts, axis.level) {
            let Some(segment) = axis.segment(cell.clone(), &scope.context)? else {
                return Ok(vec![]);
            };
            let site = segment.site(union(&segment.ranges, segment.x), scope);
            separation = self.plan.separation(&site, &scope.context)?;
        }
        match separation {
            Separation::Full => self.separate(cell, axis.x, &scope.context),
            Separation::Constant if scope.outermost && axis.varies => {
                axis.joined(cuts::constant(cell, axis.parts.len()), &scope.context)
            }
            _ => Ok(vec![cell]),
        }
    }

    /// The loops of one cell of the regions.
    fn loops(&mut self, axis: &Axis, cell: Cell, scope: &Scope) -> Result<Vec<LoopNode>> {
        let &Axis { level, parts, varies, .. } = axis;
        let cells = self.separated(axis, cell, scope)?;
        let scope = &Scope { outermost: scope.outermost && !varies, ..scope.clone() };
        let requested = self.plan.changes(parts, level);
        let mut nodes = Vec::new();
        for cell in cells {
            let Some(segment) = axis.segment(cell, &scope.context)? else { continue };
            nodes.extend(if requested {
                self.requested(axis, &segment, scope)?
            } else {
                self.rolled(&segment, scope)?
            });
        }
        Ok(nodes)
    }

    /// The later levels of the parts in `segment`.
    fn inside(&mut self, segment: &Segment, scope: &Scope) -> Result<Vec<LoopNode>> {
        let inner =
            scope.bind(segment.level, segment.x, &segment.ranges, point(segment.ranges.iter()))?;
        self.lower(&segment.parts, segment.level + 1, &inner)
    }

    /// The loop of `segment` without copies.
    fn rolled(&mut self, segment: &Segment, scope: &Scope) -> Result<Vec<LoopNode>> {
        let body = self.inside(segment, scope)?;
        if body.is_empty() {
            return Ok(body);
        }
        looped(segment.x, segment.level, segment.ranges.clone(), body, &scope.context)
    }

    /// The loops of `segment` where a request can ask for copies, a mark or a proof.
    fn requested(
        &mut self,
        axis: &Axis,
        segment: &Segment,
        scope: &Scope,
    ) -> Result<Vec<LoopNode>> {
        let site = segment.site(union(&segment.ranges, segment.x), scope);
        let Some(copies) = self.plan.copies(&site, &scope.context)? else {
            return self.settled_loop(&site, segment, scope);
        };
        let mut nodes = Vec::new();
        for cell in self.even(segment.cell.clone(), segment.x, &scope.context)? {
            let Some(segment) = axis.segment(cell, &scope.context)? else { continue };
            nodes.extend(match copies {
                Copies::Blocks { by, aligned } => {
                    self.unroll(axis, &segment, (by, aligned), scope)?
                }
                Copies::All => self.flat(&segment, scope)?,
            });
        }
        Ok(nodes)
    }

    /// A loop over blocks of iterations, with a copy of the body for each iteration of a block.
    fn unroll(
        &mut self,
        axis: &Axis,
        segment: &Segment,
        (by, aligned): (u32, bool),
        scope: &Scope,
    ) -> Result<Vec<LoopNode>> {
        let &Segment { x, level, .. } = segment;
        let mut fresh = scope.fresh;
        let (names, all) =
            Blocks::new(x, &segment.ranges, (by, aligned), &scope.context, &mut fresh)?;
        let scope = &Scope { fresh, ..scope.clone() }.under(names.define()?);
        let context = &scope.context;
        let (q, blocks) = all.numbers();
        if !context.allows(&union(blocks, q))? {
            // The loop is shorter than a block.
            let site = segment.site(union(&segment.ranges, x), scope);
            return Ok(names.bind(self.settled_loop(&site, segment, scope)?));
        }
        let [before, _, after] = apart(&segment.cell, all.cut(), x, context)?;
        let mut nodes = Vec::new();
        if let Some(before) = axis.segment(before, context)? {
            nodes = self.rolled(&before, scope)?;
        }
        let site = segment.site(all.covered().tests_of(x), scope);
        nodes.extend(self.settled(&site, &Extent::Loop(q), scope, |generator, scope| {
            let context = point(blocks.iter()).map(|value| scope.context.equals(q, value));
            let context = context.as_ref().unwrap_or(&scope.context).within(q, blocks)?;
            let around = scope.clone().under(context);
            let mut copies = Vec::new();
            for c in 0..by {
                copies.extend(generator.copy(segment, all.values(), &all.value(c), &around)?);
            }
            if copies.is_empty() {
                return Ok(copies);
            }
            looped(q, level, blocks.to_vec(), copies, &scope.context)
        })?);
        if let Some(after) = axis.segment(after, context)? {
            nodes.extend(self.rolled(&after, scope)?);
        }
        Ok(names.bind(nodes))
    }

    /// A copy of the body for each value of the index.
    fn flat(&mut self, segment: &Segment, scope: &Scope) -> Result<Vec<LoopNode>> {
        let &Segment { x, ref ranges, .. } = segment;
        let mut fresh = scope.fresh;
        let (names, all) = Flat::new(x, ranges, &scope.context, &mut fresh)?;
        self.afford(all.values().len())?;
        let scope = &Scope { fresh, ..scope.clone() }.under(names.define()?);
        let site = segment.site(union(ranges, x), scope);
        let nodes =
            self.settled(&site, &Extent::Copies(x, ranges), scope, |generator, scope| {
                let mut nodes = Vec::new();
                for value in all.values() {
                    let mut here = Vec::with_capacity(ranges.len());
                    for range in ranges {
                        let tests = range.tests(&value);
                        if scope.context.allows(&tests)? {
                            here.push((vec![], tests));
                        }
                    }
                    if here.is_empty() {
                        continue;
                    }
                    let copy = generator.copy(segment, ranges, &value, scope)?;
                    if !copy.is_empty() {
                        nodes.extend(scope.context.guarded(here, copy)?);
                    }
                }
                Ok(nodes)
            })?;
        Ok(names.bind(nodes))
    }

    /// The body of `segment` where the index, one of `values`, is `value`.
    fn copy(
        &mut self,
        segment: &Segment,
        values: &[LoopRange],
        value: &Affine,
        scope: &Scope,
    ) -> Result<Vec<LoopNode>> {
        let &Segment { x, level, .. } = segment;
        let inner = scope.bind(level, x, values, Some(value))?;
        Ok(let_node(x, value.clone(), self.lower(&segment.parts, level + 1, &inner)?))
    }

    /// The loop of `segment` without copies, with its needs and its mark.
    fn settled_loop(
        &mut self,
        site: &Site,
        segment: &Segment,
        scope: &Scope,
    ) -> Result<Vec<LoopNode>> {
        let extent = Extent::Loop(segment.x);
        self.settled(site, &extent, scope, |generator, scope| generator.rolled(segment, scope))
    }

    /// The nodes of `body`, which are the loops of `site`, with their needs proved and inside
    /// their mark.
    fn settled(
        &mut self,
        site: &Site,
        extent: &Extent,
        scope: &Scope,
        body: impl FnOnce(&mut Self, &Scope) -> Result<Vec<LoopNode>>,
    ) -> Result<Vec<LoopNode>> {
        let mark = self.plan.mark(site, &scope.context)?;
        self.marked(mark.as_slice(), site, scope, |generator, scope| {
            let mut nodes = body(generator, scope)?;
            if !nodes.is_empty() {
                for need in generator.plan.needs(site, &scope.context)? {
                    need.prove(&mut nodes, site, extent, &scope.context)?;
                }
            }
            Ok(nodes)
        })
    }

    /// The call of a statement whose coordinates all have a value.
    fn call(&mut self, part: &Part, context: &Context) -> Result<Vec<LoopNode>> {
        let tests = Formula::all([]);
        let &Part { name, arity, .. } = part;
        let own = self.plan.lookups(name, false).filter(|lookup| lookup.arity == arity);
        let present = || part.present(&tests, None).map(Cow::into_owned);
        let Some((indices, slots)) = index::indices(own, present, None, context)? else {
            return Ok(vec![]);
        };
        self.spend(1 + further(&indices))?;
        context.guarded(
            part.runs(&tests, None)?,
            vec![slots.bind(LoopNode::Call { name, arity, indices })],
        )
    }

    /// The nodes of `body` inside the marks `names`. They run only if one of the parts has an
    /// instance where the index passes the tests of `site`, so `body` need not test that.
    fn marked(
        &mut self,
        names: &[Name],
        site: &Site,
        scope: &Scope,
        body: impl FnOnce(&mut Self, &Scope) -> Result<Vec<LoopNode>>,
    ) -> Result<Vec<LoopNode>> {
        if names.is_empty() {
            return body(self, scope);
        }
        let Site { parts, level, x, tests, prefix, .. } = site;
        let present = present(parts, tests, *x)?;
        if !scope.context.allows(&present)? {
            return Ok(vec![]);
        }
        let inner = scope.clone().under(scope.context.given_also(&present)?);
        let mut nodes = body(self, &inner)?;
        if nodes.is_empty() {
            return Ok(nodes);
        }
        for &name in names.iter().rev() {
            let own = self.plan.lookups(name, true);
            if let Some(lookup) = own.clone().find(|lookup| lookup.arity != *level) {
                let arity = lookup.arity;
                let text = format!("mark {name} has {level} levels around it, not {arity}");
                return Err(invalid(text));
            }
            let (values, present) = (Some(&prefix.values), || Ok(present.clone()));
            let Some((indices, slots)) = index::indices(own, present, values, &inner.context)?
            else {
                return Ok(vec![]);
            };
            self.spend(further(&indices))?;
            nodes = vec![slots.bind(LoopNode::Mark { name, level: *level, indices, body: nodes })];
        }
        let mut any = Vec::new();
        for part in *parts {
            let own = part.runs(tests, *x)?;
            if own.len() > ALTERNATIVES {
                return Err(Error::cap(Cap::MarkTests));
            }
            any.extend(own);
        }
        scope.context.guarded(any, nodes)
    }
}

/// The cases beyond one for each index.
fn further(indices: &[Indices]) -> usize {
    indices.iter().map(|index| index.cases.len().saturating_sub(1)).sum()
}
