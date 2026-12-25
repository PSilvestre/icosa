//! Prints a loop program as one Rust function.
mod width;
use super::program::{LoopIndex, LoopNode, LoopRange, Split};
use crate::algebra::{Condition, Floor};
use crate::schedule::Schedule;
use crate::{Affine, Error, Int, LimitReason, Name, Result, Test, Values};
use num_integer::Integer;
use num_traits::{One, Zero};
use std::{
    collections::{BTreeMap, BTreeSet},
    fmt::Write,
};

const HEADER: &str = r"pub fn run(params: &std::collections::BTreeMap<String,i128>,
    mut emit: impl FnMut(&str, &[i128])) -> Result<(), &'static str> {
let _=(params,&mut emit);
";
/// Visits the union of closed intervals in order, without the holes between them.
const INTERVALS: &str = r"    fn intervals<const N:usize>(mut ranges:[(I,I);N])->impl Iterator<Item=I> {
        ranges.sort_unstable();
        let mut previous=None;
        ranges.into_iter().filter_map(move |(lo,hi)| {
            if lo>hi || previous.is_some_and(|x|x>=hi) {return None;}
            let start=previous.map_or(lo,|x:I|lo.max(x+1));
            previous=Some(hi);
            Some(start..=hi)
        }).flatten()
    }
";
const STRIDE: &str = r"    fn stride(lo:I,hi:I,r:I,d:I)->impl Iterator<Item=I> {
        let delta=r.rem_euclid(d)-lo.rem_euclid(d);
        let first=lo.checked_add(if delta<0 {delta+d} else {delta}).filter(|&x|x<=hi);
        std::iter::successors(first,move |&x|x.checked_add(d).filter(|&v|v<=hi))
    }
";
const MERGE: &str = r"    fn merge<const N:usize>(ranges:[impl Iterator<Item=I>;N])->impl Iterator<Item=I> {
        let mut cursors=ranges.map(Iterator::peekable);
        std::iter::from_fn(move || {
            let x=cursors.iter_mut().filter_map(|c|c.peek().copied()).min()?;
            for c in &mut cursors {if c.peek()==Some(&x) {c.next();}}
            Some(x)
        })
    }
";
const CEIL: &str = r"    fn ceil(x:I,d:I)->I {x.div_euclid(d)+I::from(x.rem_euclid(d)!=0)}
";

fn value(x: &Int) -> Result<i128> {
    i128::try_from(x).map_err(|_| Error::Limit(LimitReason::GeneratedI128Constant))
}

#[derive(Default)]
struct Emitter {
    params: BTreeMap<Name, usize>,
    helpers: BTreeSet<&'static str>,
    /// The suffix of each checked method and its operator.
    operations: BTreeSet<(&'static str, char)>,
    body: String,
}

impl Emitter {
    fn variable(&mut self, x: LoopIndex) -> String {
        match x {
            LoopIndex::Outer(k) => format!("t{k}"),
            LoopIndex::Coordinate(k) => format!("x{k}"),
            LoopIndex::Floor(k) => format!("q{k}"),
            LoopIndex::Parameter(name) => {
                let index = self.params.len();
                format!("p{}", self.params.entry(name).or_insert(index))
            }
        }
    }

    fn expression(&mut self, f: &Affine) -> Result<String> {
        let mut text = String::new();
        let mut sums = Vec::new();
        if !f.intercept().is_zero() || f.value().is_some() {
            write!(text, "({} as I)", value(f.intercept())?).unwrap();
        }
        for (x, c) in LoopIndex::terms(f) {
            let mut term = self.variable(x);
            let subtract = !text.is_empty() && c == &Int::from(-1);
            if !subtract && !c.is_one() {
                self.operations.insert(("mul", '*'));
                term = format!("poly_mul({term},{})?", value(c)?);
            }
            if text.is_empty() {
                text = term;
                continue;
            }
            let op = if subtract { ("sub", '-') } else { ("add", '+') };
            self.operations.insert(op);
            sums.push(format!("poly_{}(", op.0));
            write!(text, ",{term})?").unwrap();
        }
        // Prefix the calls in reverse to keep left association without
        // copying the accumulated expression for every coefficient.
        sums.reverse();
        sums.push(text);
        Ok(sums.concat())
    }

    fn condition(&mut self, Condition { form, test }: &Condition) -> Result<String> {
        let op = match test {
            Test::Equal => "==",
            Test::Unequal => "!=",
            Test::Nonnegative => ">=",
            Test::Divisible(d, yes) => {
                // Keep the intercept on the right. Even x + 1 can overflow at
                // a valid endpoint when testing x == -1 (mod d).
                let (offset, terms) = form.clone().into_linear();
                let target = (-offset).mod_floor(d);
                let op = if *yes { "==" } else { "!=" };
                return Ok(format!(
                    "{}.rem_euclid({}) {op} {target}",
                    self.expression(&terms)?,
                    value(d)?
                ));
            }
        };
        // Compare the coordinate directly instead of forming a difference
        // that can overflow near either endpoint of the i128 range.
        if let Some((var, root, decreasing)) = form.unit_root()
            && let Ok(rhs) = value(&root)
        {
            let op = if *test == Test::Nonnegative && decreasing { "<=" } else { op };
            return Ok(format!("{} {op} {rhs}", self.variable(LoopIndex::of(var))));
        }
        Ok(format!("{} {op} 0", self.expression(form)?))
    }

    fn clause(&mut self, tests: &[Condition]) -> Result<String> {
        Ok(tests.iter().map(|t| self.condition(t)).collect::<Result<Vec<_>>>()?.join(" && "))
    }

    /// The numerator over the divisor, rounded down, or up for a lower bound.
    fn quotient(&mut self, bound: &Floor, up: bool) -> Result<String> {
        let x = self.expression(&bound.numerator)?;
        if bound.divisor.is_one() {
            return Ok(x);
        }
        let d = value(&bound.divisor)?;
        if up {
            self.helpers.insert(CEIL);
            return Ok(format!("ceil({x},{d})"));
        }
        Ok(format!("{x}.div_euclid({d})"))
    }

    fn bound(&mut self, bounds: &[Floor], lower: bool) -> Result<String> {
        let terms = bounds.iter().map(|b| self.quotient(b, lower)).collect::<Result<Vec<_>>>()?;
        let op = if lower { "max" } else { "min" };
        terms.into_iter().reduce(|x, y| format!("{x}.{op}({y})")).ok_or(Error::Unbounded)
    }

    /// An element of the argument of `intervals`, or of a cursor.
    fn member(&mut self, range: &LoopRange, dense: bool) -> Result<String> {
        let (lo, hi) = (self.bound(&range.lower, true)?, self.bound(&range.upper, false)?);
        let (member, empty) = if dense {
            (format!("({lo},{hi})"), "(1,0)")
        } else {
            let (phase, step) = (self.expression(&range.phase)?, value(&range.step)?);
            (format!("stride({lo},{hi},{phase},{step})"), "stride(1,0,0,1)")
        };
        if range.guard.is_empty() {
            return Ok(member);
        }
        Ok(format!("if {} {{{member}}} else {{{empty}}}", self.clause(&range.guard)?))
    }

    /// Visit a small, constant union in order, including shared endpoints once.
    fn ticks(spans: &[(i128, i128, &LoopRange)]) -> Option<String> {
        let mut ticks = BTreeSet::new();
        for &(first, last, r) in spans {
            if !r.guard.is_empty() || r.phase.value().is_none() {
                return None;
            }
            let step = value(&r.step).ok()?;
            let values = std::iter::successors(Some(first), |x| x.checked_add(step));
            ticks.extend(values.take(9).take_while(|&x| x <= last));
            if ticks.len() > 8 {
                return None;
            }
        }
        let values = ticks.iter().map(|x| format!("{x} as I")).collect::<Vec<_>>();
        Some(format!("[{}]", values.join(",")))
    }

    /// Chain disjoint spans. At most one range may evaluate fallible expressions,
    /// so sorting cannot change which error is observed first.
    fn counted(&mut self, ranges: &[LoopRange]) -> Option<String> {
        fn span(r: &LoopRange) -> Option<(i128, i128, &LoopRange)> {
            let ([lo], [hi]) = (r.lower.as_slice(), r.upper.as_slice()) else { return None };
            let mut lo = lo.numerator.value()?.div_ceil(&lo.divisor);
            let mut hi = hi.numerator.value()?.div_floor(&hi.divisor);
            if r.step <= Int::zero() {
                return None;
            }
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
            return Self::ticks(&spans);
        }
        let mut parts = spans.into_iter().map(|(a, b, r)| self.progression(a, b, r));
        let mut text = parts.next()??;
        for iter in parts {
            write!(text, ".chain({})", iter?).unwrap();
        }
        Some(text)
    }

    fn progression(&mut self, first: i128, last: i128, r: &LoopRange) -> Option<String> {
        Some(if r.phase.value().is_none() {
            self.helpers.insert(STRIDE);
            self.member(r, false).ok()?
        } else if first == last && r.guard.is_empty() {
            format!("std::iter::once({first} as I)")
        } else {
            // The trip count and every k * step must fit the narrow expansion.
            let step = i64::try_from(&r.step).ok()?;
            let width = i64::try_from(last.checked_sub(first)?).ok()?;
            let count = (width / step).checked_add(1)?;
            let limit = if r.guard.is_empty() {
                count.to_string()
            } else {
                format!("if {} {{{count}}} else {{0}}", self.clause(&r.guard).ok()?)
            };
            format!("(0..{limit}).map(|k:I|{first}+{step}*k)")
        })
    }

    /// Open the loop of `x` over a union of ranges.
    fn union(&mut self, x: &str, ranges: &[LoopRange]) -> Result<()> {
        let dense = ranges.iter().all(|range| range.step.is_one());
        if !dense && let Some(iter) = self.counted(ranges) {
            writeln!(self.body, "for {x} in {iter} {{").unwrap();
            return Ok(());
        }
        let members = ranges.iter().map(|range| self.member(range, dense));
        let members = members.collect::<Result<Vec<_>>>()?.join(",");
        let iter = if dense {
            self.helpers.insert(INTERVALS);
            format!("intervals([{members}])")
        } else {
            self.helpers.insert(STRIDE);
            if ranges.len() == 1 {
                members
            } else {
                self.helpers.insert(MERGE);
                format!("merge([{members}])")
            }
        };
        writeln!(self.body, "for {x} in {iter} {{").unwrap();
        Ok(())
    }

    fn scan(&mut self, index: LoopIndex, ranges: &[LoopRange], body: &[LoopNode]) -> Result<()> {
        let x = self.variable(index);
        let mut close = "}\n";
        match ranges {
            [range] if range.step.is_one() => {
                if !range.guard.is_empty() {
                    let guard = self.clause(&range.guard)?;
                    writeln!(self.body, "if {guard} {{").unwrap();
                    close = "}}\n";
                }
                let (lo, hi) = (self.bound(&range.lower, true)?, self.bound(&range.upper, false)?);
                writeln!(self.body, "for {x} in {lo}..={hi} {{").unwrap();
            }
            _ => self.union(&x, ranges)?,
        }
        self.render(body)?;
        self.body.push_str(close);
        Ok(())
    }

    fn render(&mut self, nodes: &[LoopNode]) -> Result<()> {
        for node in nodes {
            match node {
                LoopNode::Let { index, value, body } => {
                    let (x, value) = (self.variable(*index), self.quotient(value, false)?);
                    writeln!(self.body, "{{ let {x} = {value};").unwrap();
                    self.render(body)?;
                    self.body.push_str("}\n");
                }
                LoopNode::If { any, body } => {
                    let any = any.iter().map(|all| self.clause(all)).collect::<Result<Vec<_>>>()?;
                    writeln!(self.body, "if {} {{", any.join(" || ")).unwrap();
                    self.render(body)?;
                    self.body.push_str("}\n");
                }
                LoopNode::Scan { index, ranges, body } => self.scan(*index, ranges, body)?,
                LoopNode::Call { name, arity } => {
                    let coordinates: Vec<_> =
                        (0..*arity).map(|k| format!("x{k} as i128")).collect();
                    let (name, coordinates) = (name.to_string(), coordinates.join(","));
                    writeln!(self.body, "emit({name:?}, &[{coordinates}]);").unwrap();
                }
            }
        }
        Ok(())
    }
}

/// One self-contained Rust function that runs `nodes` with checked arithmetic and gives `emit`
/// the name and the `i128` coordinates of each call. It reads every parameter before the first
/// call.
pub fn rust(nodes: &[LoopNode]) -> Result<String> {
    let mut emitter = Emitter::default();
    emitter.render(nodes)?;
    Ok(width::finish(nodes, emitter))
}

impl Schedule {
    /// [`Self::lower`] without known parameters and with [`Split::Ordered`], printed by [`rust`].
    pub fn rust(&self) -> Result<String> {
        rust(&self.lower(&Values::new(), Split::Ordered)?)
    }
}
