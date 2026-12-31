//! Prints a loop program as one Rust function.
use super::program::{Indices, LoopIndex, LoopNode, LoopRange, grouped};
use super::shape::Shape;
use crate::algebra::{Condition, Floor};
use crate::schedule::Schedule;
use crate::{Affine, Cap, Error, Int, Name, Result, Set, Test};
use num_integer::Integer;
use num_traits::{One, Signed, Zero};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;
use std::iter;

/// The callbacks of a program.
#[derive(Clone, Copy)]
struct Callbacks {
    /// Each call gives a second array, with the index values.
    values: bool,
    /// Kernels have a callback of their own.
    launches: bool,
}

impl Callbacks {
    fn of(nodes: &[LoopNode]) -> Self {
        let mut found = Self { values: false, launches: false };
        for node in nodes {
            let inner = Self::of(node.body());
            let (values, launch) = match node {
                LoopNode::Call { indices, .. } => (!indices.is_empty(), false),
                LoopNode::Launch { indices, .. } => (!indices.is_empty(), true),
                _ => (false, false),
            };
            found.values |= inner.values || values;
            found.launches |= inner.launches || launch;
        }
        found
    }

    /// The name of each callback and the types of its arguments.
    fn all(self) -> impl Iterator<Item = (&'static str, String)> {
        let values = if self.values { ", &[i128]" } else { "" };
        let launch = self.launches.then(|| ("launch", format!("usize, &[i128]{values}")));
        iter::once(("emit", format!("&str, &[i128]{values}"))).chain(launch)
    }

    /// Arguments that pass on each callback.
    fn passed(self) -> Vec<String> {
        self.all().map(|(name, _)| format!("&mut {name}")).collect()
    }

    /// Arguments that do nothing.
    fn quiet(self) -> Vec<String> {
        let ignored = |types: String| {
            types.split(", ").map(|ty| format!("_: {ty}")).collect::<Vec<_>>().join(", ")
        };
        self.all().map(|(_, types)| format!("&mut |{}| {{}}", ignored(types))).collect()
    }
}

/// Visits the union of closed intervals in order, without the holes between them.
const INTERVALS: &str = "
        fn intervals<const N: usize>(mut ranges: [(I, I); N]) -> impl Iterator<Item = I> {
            ranges.sort_unstable();
            let mut previous = None;
            let next = move |(lo, hi): (I, I)| {
                if lo > hi || previous.is_some_and(|x| x >= hi) {
                    return None;
                }
                let start = previous.map_or(lo, |x: I| lo.max(x + 1));
                previous = Some(hi);
                Some(start..=hi)
            };
            ranges.into_iter().filter_map(next).flatten()
        }
";
const STRIDE: &str = "
        fn stride(lo: I, hi: I, phase: I, step: I) -> impl Iterator<Item = I> {
            let delta = phase.rem_euclid(step) - lo.rem_euclid(step);
            let first = lo.checked_add(if delta < 0 { delta + step } else { delta });
            let next = move |x: &I| x.checked_add(step).filter(|x| *x <= hi);
            std::iter::successors(first.filter(|x| *x <= hi), next)
        }
";
const MERGE: &str = "
        fn merge<const N: usize>(ranges: [impl Iterator<Item = I>; N]) -> impl Iterator<Item = I> {
            let mut cursors = ranges.map(Iterator::peekable);
            std::iter::from_fn(move || {
                let x = cursors.iter_mut().filter_map(|c| c.peek().copied()).min()?;
                for c in &mut cursors {
                    c.next_if_eq(&x);
                }
                Some(x)
            })
        }
";
const CEIL: &str = "
        fn ceil(x: I, d: I) -> I {
            x.div_euclid(d) + I::from(x.rem_euclid(d) != 0)
        }
";

fn value(x: &Int) -> Result<i128> {
    i128::try_from(x).map_err(|_| Error::cap(Cap::GeneratedI128Constant))
}

/// Prints the scan in `i64` with plain operators, or in `i128` with checked ones.
struct Emitter<'a> {
    params: &'a BTreeMap<Name, usize>,
    wide: bool,
    helpers: BTreeSet<&'static str>,
    /// The checked operations that the text calls.
    operations: BTreeSet<&'static str>,
    callbacks: Callbacks,
    depth: usize,
    body: String,
}

impl Emitter<'_> {
    fn line(&mut self, text: &str) {
        self.body.push_str(&"    ".repeat(self.depth));
        self.body.push_str(text);
        self.body.push('\n');
    }

    fn open(&mut self, head: &str) {
        self.line(&format!("{head} {{"));
        self.depth += 1;
    }

    fn close(&mut self) {
        self.depth -= 1;
        self.line("}");
    }

    /// `items` on one line, or on one line each inside brackets.
    fn array(&self, items: &[String]) -> String {
        let pad = "    ".repeat(self.depth);
        match items {
            [item] => format!("[{item}]"),
            _ => format!("[\n{pad}    {},\n{pad}]", items.join(&format!(",\n{pad}    "))),
        }
    }

    fn variable(&self, x: LoopIndex) -> String {
        match x {
            LoopIndex::Outer(k) => format!("t{k}"),
            LoopIndex::Coordinate(k) => format!("x{k}"),
            LoopIndex::Floor(k) => format!("q{k}"),
            LoopIndex::Parameter(name) => format!("p{}", self.params[&name]),
        }
    }

    fn integer(&self) -> &'static str {
        if self.wide { "i128" } else { "i64" }
    }

    fn literal(&self, x: i128) -> String {
        format!("{x}_{}", self.integer())
    }

    /// `text` with a type if it is a literal.
    fn typed(&self, text: String) -> String {
        text.parse().map_or(text, |x| self.literal(x))
    }

    fn call(&mut self, operation: &'static str, left: &str, right: &str) -> String {
        self.operations.insert(operation);
        format!("{operation}({left}, {right})?")
    }

    /// `text` plus the product of `factor` and a variable, or plus the factor alone.
    fn add(&mut self, text: Option<String>, x: Option<&str>, factor: &Int) -> Result<String> {
        // The magnitude of the least `i128` has no literal.
        let (operation, size) = match i128::try_from(&factor.abs()) {
            Ok(size) if factor.is_negative() && (text.is_some() || x.is_some()) => ("sub", size),
            _ => ("add", value(factor)?),
        };
        let term = match x {
            None => size.to_string(),
            Some(x) if size == 1 => x.to_owned(),
            Some(x) => self.call("mul", x, &size.to_string()),
        };
        Ok(match text {
            None if operation == "add" => term,
            text => self.call(operation, text.as_deref().unwrap_or("0"), &term),
        })
    }

    fn expression(&mut self, form: &Affine) -> Result<String> {
        if !self.wide {
            return Ok(LoopIndex::sum(form, |x| self.variable(x)));
        }
        let mut text = None;
        for (x, c) in LoopIndex::terms(form) {
            let x = self.variable(x);
            text = Some(self.add(text, Some(&x), c)?);
        }
        match text {
            Some(text) if form.intercept().is_zero() => Ok(text),
            text => self.add(text, None, form.intercept()),
        }
    }

    /// The form as the receiver of a method.
    fn receiver(&mut self, form: &Affine) -> Result<String> {
        let text = self.expression(form)?;
        Ok(if form.value().is_some() {
            format!("({})", self.typed(text))
        } else if self.wide {
            text
        } else {
            grouped(text)
        })
    }

    fn condition(&mut self, condition: &Condition) -> Result<String> {
        let (left, operator, right) = condition.sides();
        let right = self.expression(&right)?;
        if let Test::Divisible(d, _) = &condition.test {
            let left = self.receiver(&left)?;
            return Ok(format!("{left}.rem_euclid({}) {operator} {right}", value(d)?));
        }
        Ok(format!("{} {operator} {right}", self.expression(&left)?))
    }

    fn clause(&mut self, tests: &[Condition]) -> Result<String> {
        Ok(tests.iter().map(|t| self.condition(t)).collect::<Result<Vec<_>>>()?.join(" && "))
    }

    /// The numerator over the divisor, rounded down, or up for a lower bound.
    fn quotient(&mut self, Floor { numerator, divisor }: &Floor, up: bool) -> Result<String> {
        if divisor.is_one() {
            return self.expression(numerator);
        }
        let d = value(divisor)?;
        if up {
            self.helpers.insert(CEIL);
            return Ok(format!("ceil({}, {d})", self.expression(numerator)?));
        }
        Ok(format!("{}.div_euclid({d})", self.receiver(numerator)?))
    }

    /// The greatest lower or the least upper bound. The constants become one literal.
    fn bound(&mut self, bounds: &[Floor], lower: bool) -> Result<String> {
        let (constants, symbolic): (Vec<_>, Vec<_>) =
            bounds.iter().partition(|b| b.numerator.value().is_some());
        let constants = constants.into_iter().map(|Floor { numerator, divisor }| {
            let n = numerator.intercept();
            if lower { n.div_ceil(divisor) } else { n.div_floor(divisor) }
        });
        let constant = if lower { constants.max() } else { constants.min() };
        let Some((first, rest)) = symbolic.split_first() else {
            return Ok(value(&constant.expect("a range has bounds on each side"))?.to_string());
        };
        let mut text = self.quotient(first, lower)?;
        if bounds.len() > 1 && first.divisor.is_one() {
            text = self.receiver(&first.numerator)?;
        }
        let choice = if lower { "max" } else { "min" };
        for bound in rest {
            write!(text, ".{choice}({})", self.quotient(bound, lower)?).unwrap();
        }
        if let Some(constant) = constant {
            write!(text, ".{choice}({})", value(&constant)?).unwrap();
        }
        Ok(text)
    }

    /// An element of the argument of `intervals`, or a cursor.
    fn member(&mut self, range: &LoopRange, dense: bool) -> Result<String> {
        let (lo, hi) = (self.bound(&range.lower, true)?, self.bound(&range.upper, false)?);
        let (member, empty) = if dense {
            (format!("({lo}, {hi})"), "(1, 0)")
        } else {
            self.helpers.insert(STRIDE);
            let (phase, step) = (self.expression(&range.phase)?, value(&range.step)?);
            (format!("stride({lo}, {hi}, {phase}, {step})"), "stride(1, 0, 0, 1)")
        };
        if range.guard.is_empty() {
            return Ok(member);
        }
        Ok(format!("if {} {{ {member} }} else {{ {empty} }}", self.clause(&range.guard)?))
    }

    /// Visit a small, constant union in order, including shared endpoints once.
    fn ticks(&self, spans: &[(i128, i128, &LoopRange)]) -> Option<String> {
        let mut ticks = BTreeSet::new();
        for &(first, last, r) in spans {
            if !r.guard.is_empty() || r.phase.value().is_none() {
                return None;
            }
            let step = value(&r.step).ok()?;
            let values = iter::successors(Some(first), |x| x.checked_add(step));
            ticks.extend(values.take(9).take_while(|&x| x <= last));
            if ticks.len() > 8 {
                return None;
            }
        }
        let values: Vec<_> = ticks.into_iter().map(|x| self.literal(x)).collect();
        Some(format!("[{}]", values.join(", ")))
    }

    /// Chain disjoint spans. At most one range may evaluate fallible expressions,
    /// so sorting cannot change which error is observed first.
    fn counted(&mut self, ranges: &[LoopRange]) -> Option<String> {
        fn span(r: &LoopRange) -> Option<(i128, i128, &LoopRange)> {
            let ([lo], [hi]) = (r.lower.as_slice(), r.upper.as_slice()) else { return None };
            let mut lo = lo.numerator.value()?.div_ceil(&lo.divisor);
            let mut hi = hi.numerator.value()?.div_floor(&hi.divisor);
            if let Some(phase) = r.phase.value() {
                lo += (phase - &lo).mod_floor(&r.step);
                hi -= (&hi - &lo).mod_floor(&r.step);
            }
            (lo <= hi).then_some((value(&lo).ok()?, value(&hi).ok()?, r))
        }
        let dynamic = |r: &LoopRange| !r.guard.is_empty() || r.phase.value().is_none();
        if ranges.len() > 8 || ranges.iter().filter(|r| dynamic(r)).count() > 1 {
            return None;
        }
        let mut spans = ranges.iter().map(span).collect::<Option<Vec<_>>>()?;
        spans.sort_unstable_by_key(|s| s.0);
        let dense = |r: &LoopRange| r.step.is_one() && !dynamic(r);
        spans.dedup_by(|(lo, hi, r), (_, end, prev)| {
            let join = *lo <= *end && dense(r) && dense(prev);
            if join {
                *end = (*end).max(*hi);
            }
            join
        });
        if spans.windows(2).any(|w| w[0].1 >= w[1].0) {
            return self.ticks(&spans);
        }
        let mut parts = spans.into_iter().map(|(a, b, r)| self.progression(a, b, r));
        let mut text = parts.next()??;
        for iter in parts {
            write!(text, ".chain({})", iter?).unwrap();
        }
        Some(text)
    }

    fn progression(&mut self, first: i128, last: i128, r: &LoopRange) -> Option<String> {
        if r.phase.value().is_none() {
            return self.member(r, false).ok();
        }
        if first == last && r.guard.is_empty() {
            return Some(format!("std::iter::once({})", self.literal(first)));
        }
        // The trip count and every k * step must fit the narrow scan.
        let step = i64::try_from(&r.step).ok()?;
        let width = i64::try_from(last.checked_sub(first)?).ok()?;
        let count = (width / step).checked_add(1)?;
        let limit = if r.guard.is_empty() {
            count.to_string()
        } else {
            format!("if {} {{ {count} }} else {{ 0 }}", self.clause(&r.guard).ok()?)
        };
        Some(format!("(0..{limit}).map(|k: {}| {first} + {step} * k)", self.integer()))
    }

    /// An iterator over a union of ranges in increasing order.
    fn union(&mut self, ranges: &[LoopRange]) -> Result<String> {
        let dense = ranges.iter().all(|range| range.step.is_one());
        if !dense && let Some(iter) = self.counted(ranges) {
            return Ok(iter);
        }
        let members = ranges.iter().map(|range| self.member(range, dense));
        let members = members.collect::<Result<Vec<_>>>()?;
        let merge = match members.as_slice() {
            _ if dense => "intervals",
            [member] => return Ok(member.clone()),
            _ => "merge",
        };
        self.helpers.insert(if dense { INTERVALS } else { MERGE });
        Ok(format!("{merge}({})", self.array(&members)))
    }

    fn scan(&mut self, index: LoopIndex, ranges: &[LoopRange], body: &[LoopNode]) -> Result<()> {
        let x = self.variable(index);
        let mut guarded = false;
        let iter = match ranges {
            [range] if range.step.is_one() => {
                guarded = !range.guard.is_empty();
                if guarded {
                    let guard = self.clause(&range.guard)?;
                    self.open(&format!("if {guard}"));
                }
                let (lo, hi) = (self.bound(&range.lower, true)?, self.bound(&range.upper, false)?);
                format!("{lo}..={}", self.typed(hi))
            }
            _ => self.union(ranges)?,
        };
        self.open(&format!("for {x} in {iter}"));
        self.render(body)?;
        self.close();
        if guarded {
            self.close();
        }
        Ok(())
    }

    /// `text`, which is not a literal, as an element of an array for a callback.
    fn argument(&self, text: String) -> String {
        if self.wide { text } else { format!("{text} as i128") }
    }

    /// The last argument of a call with these index values. Where they have several cases, new
    /// lines choose one first.
    fn values(&mut self, indices: &[Indices]) -> Result<String> {
        if !self.callbacks.values {
            return Ok(String::new());
        }
        let mut items = Vec::new();
        for (k, Indices { cases, .. }) in indices.iter().enumerate() {
            let mut arrays = Vec::with_capacity(cases.len());
            for (_, values) in cases {
                let mut array = Vec::with_capacity(values.len());
                for form in values {
                    let text = self.expression(form)?;
                    array.push(match form.value() {
                        Some(_) => text,
                        None => self.argument(grouped(text)),
                    });
                }
                arrays.push(array);
            }
            if let [array] = arrays.as_mut_slice() {
                items.append(array);
                continue;
            }
            let mut choice = String::new();
            for ((tests, _), array) in cases.iter().zip(&arrays) {
                if !tests.is_empty() {
                    write!(choice, "if {} ", self.clause(tests)?).unwrap();
                }
                let end = if tests.is_empty() { "" } else { " else " };
                write!(choice, "{{ [{}] }}{end}", array.join(", ")).unwrap();
            }
            let arity = cases.first().map_or(0, |(_, values)| values.len());
            self.line(&format!("let v{k}: [i128; {arity}] = {choice};"));
            items.extend((0..arity).map(|i| format!("v{k}[{i}]")));
        }
        Ok(format!(", &[{}]", items.join(", ")))
    }

    fn render(&mut self, nodes: &[LoopNode]) -> Result<()> {
        for (i, node) in nodes.iter().enumerate() {
            match node {
                LoopNode::Let { index, value, body } => {
                    let value = self.quotient(value, false)?;
                    let binding = format!("let {} = {};", self.variable(*index), self.typed(value));
                    // The binding must not reach a later node.
                    let last = i + 1 == nodes.len();
                    if !last {
                        self.line("{");
                        self.depth += 1;
                    }
                    self.line(&binding);
                    self.render(body)?;
                    if !last {
                        self.close();
                    }
                }
                LoopNode::If { any, body } => {
                    let any = any.iter().map(|all| self.clause(all)).collect::<Result<Vec<_>>>()?;
                    let or = format!("\n{}|| ", "    ".repeat(self.depth + 1));
                    self.open(&format!("if {}", any.join(&or)));
                    self.render(body)?;
                    self.close();
                }
                LoopNode::Scan { index, ranges, body, .. } => self.scan(*index, ranges, body)?,
                LoopNode::Assume { any, body } => {
                    let any = any.iter().map(|all| self.clause(all)).collect::<Result<Vec<_>>>()?;
                    self.open(&format!("if !({})", any.join(" || ")));
                    self.line("return Err(\"the parameters are outside the context\");");
                    self.close();
                    self.render(body)?;
                }
                LoopNode::Mark { name, body, .. } => {
                    self.line(&format!("// {name}"));
                    self.render(body)?;
                }
                LoopNode::Call { name, arity, indices } => {
                    let values = self.values(indices)?;
                    let coordinates = (0..*arity).map(|k| self.argument(format!("x{k}")));
                    let coordinates = coordinates.collect::<Vec<_>>().join(", ");
                    let name = name.to_string();
                    self.line(&format!("emit({name:?}, &[{coordinates}]{values});"));
                }
                LoopNode::Launch { kernel, arguments, indices } => {
                    let values = self.values(indices)?;
                    let arguments = arguments.iter().map(|&x| self.argument(self.variable(x)));
                    let arguments = arguments.collect::<Vec<_>>().join(", ");
                    self.line(&format!("launch({kernel}, &[{arguments}]{values});"));
                }
            }
        }
        Ok(())
    }
}

/// The outermost assumption of `nodes` without its body, and the nodes that it covers.
fn assumed(nodes: &[LoopNode]) -> Option<(Vec<LoopNode>, &[LoopNode])> {
    match nodes {
        [LoopNode::Assume { any, body }] => {
            Some((vec![LoopNode::Assume { any: any.clone(), body: vec![] }], body))
        }
        [LoopNode::Let { index, value, body }] => {
            let (context, rest) = assumed(body)?;
            let (index, value) = (*index, value.clone());
            Some((vec![LoopNode::Let { index, value, body: context }], rest))
        }
        _ => None,
    }
}

/// The scan of `nodes` as the function `name` inside `run`, and whether it can fail.
fn function(
    name: &str,
    nodes: &[LoopNode],
    params: &BTreeMap<Name, usize>,
    wide: bool,
    callbacks: Callbacks,
) -> Result<(String, bool)> {
    let (helpers, operations, body) = (BTreeSet::new(), BTreeSet::new(), String::new());
    let mut emitter = Emitter { params, wide, helpers, operations, callbacks, depth: 2, body };
    emitter.render(nodes)?;
    let integer = emitter.integer();
    let mut text = format!("    fn {name}(");
    text.extend(params.values().map(|slot| format!("p{slot}: {integer}, ")));
    let callbacks = callbacks.all().filter(|_| name != "context");
    let callbacks = callbacks.map(|(name, types)| format!("{name}: &mut impl FnMut({types})"));
    text.push_str(&callbacks.collect::<Vec<_>>().join(", "));
    text.push(')');
    text.push_str(if wide { " -> Result<(), &'static str> {\n" } else { " {\n" });
    if !emitter.helpers.is_empty() {
        writeln!(text, "        type I = {integer};").unwrap();
    }
    for operation in &emitter.operations {
        writeln!(
            text,
            "        fn {operation}(a: i128, b: i128) -> Result<i128, &'static str> {{
            a.checked_{operation}(b).ok_or(\"overflow\")
        }}"
        )
        .unwrap();
    }
    text.extend(emitter.helpers);
    text.push_str(&emitter.body);
    text.push_str(if wide { "        Ok(())\n    }\n" } else { "    }\n" });
    Ok((text, !emitter.operations.is_empty()))
}

/// One self-contained Rust function `run` that gives `emit` the name and the `i128` coordinates
/// of each call. With index values in the program, `emit` also gets those of the call in one
/// array. With launches, a second function `launch` gets the number of the kernel, the arguments
/// and the index values.
///
/// The scan uses plain `i64` arithmetic for the parameters that [`LoopNode::parameter_limit`]
/// proves safe. For others it uses checked `i128` arithmetic and runs once without calls first.
/// So `run` returns an error for a missing parameter, an overflow or parameters outside the
/// context before the first call.
pub fn rust(nodes: &[LoopNode]) -> Result<String> {
    let callbacks = Callbacks::of(nodes);
    let mut text = String::from("pub fn run(\n");
    text.push_str("    params: &std::collections::BTreeMap<String, i128>,\n");
    for (name, types) in callbacks.all() {
        writeln!(text, "    mut {name}: impl FnMut({types}),").unwrap();
    }
    text.push_str(") -> Result<(), &'static str> {\n");
    if nodes.is_empty() {
        text.push_str("    let _ = (params, &mut emit);\n    Ok(())\n}\n");
        return Ok(text);
    }
    let params: BTreeMap<Name, usize> = LoopNode::parameters(nodes).into_iter().zip(0..).collect();
    let (context, nodes) = assumed(nodes).unwrap_or((vec![], nodes));
    let print = |name, nodes, wide| function(name, nodes, &params, wide, callbacks);
    if !context.is_empty() {
        text.push_str(&print("context", &context, true)?.0);
    }
    let limit = LoopNode::parameter_limit(nodes);
    if limit.is_some() {
        text.push_str(&print("narrow", nodes, false)?.0);
    }
    let checked = limit.is_none() || !params.is_empty();
    let mut fallible = false;
    if checked {
        let (wide, can_fail) = print("wide", nodes, true)?;
        text.push_str(&wide);
        fallible = can_fail;
    }
    for (name, slot) in &params {
        let name = name.to_string();
        let read = format!("*params.get({name:?}).ok_or(\"missing parameter\")?");
        writeln!(text, "    let p{slot} = {read};").unwrap();
    }
    if params.is_empty() {
        text.push_str("    let _ = params;\n");
    }
    let slots: Vec<_> = params.values().map(|slot| format!("p{slot}")).collect();
    let arguments = |cast: &str, callbacks: Vec<String>| {
        let slots = slots.iter().map(|slot| format!("{slot}{cast}"));
        slots.chain(callbacks).collect::<Vec<_>>().join(", ")
    };
    if !context.is_empty() {
        writeln!(text, "    context({})?;", arguments("", vec![])).unwrap();
    }
    if let Some(limit) = limit {
        let narrow = format!("narrow({});", arguments(" as i64", callbacks.passed()));
        if !checked {
            writeln!(text, "    {narrow}\n    Ok(())\n}}").unwrap();
            return Ok(text);
        }
        writeln!(
            text,
            "    if [{}].iter().all(|p| (-{limit}..={limit}).contains(p)) {{
        {narrow}
        return Ok(());
    }}",
            slots.join(", ")
        )
        .unwrap();
    }
    if fallible {
        writeln!(text, "    wide({})?;", arguments("", callbacks.quiet())).unwrap();
    }
    writeln!(text, "    wide({})\n}}", arguments("", callbacks.passed())).unwrap();
    Ok(text)
}

impl Schedule {
    /// [`Self::lower`] without facts or requests, printed by [`rust`].
    pub fn rust(&self) -> Result<String> {
        rust(&self.lower(&Set::universe(), &Shape::default())?)
    }
}
