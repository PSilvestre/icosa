//! A conservative bound for the entire scan, before any callback can run.
use super::{Affine, Condition, Emitter, Floor, HEADER, LoopNode, LoopRange, Test};
use std::fmt::Write;

// With |x| <= limit for every live variable, this bounds each product
// and every partial sum, including sums evaluated without the intercept.
fn magnitude(f: &Affine, limit: i64) -> Option<i64> {
    let constant = i64::try_from(f.intercept()).ok()?.checked_abs()?;
    f.iter().try_fold(constant, |sum, (_, c)| {
        let scale = i64::try_from(c).ok()?.checked_abs()?;
        sum.checked_add(scale.checked_mul(limit)?)
    })
}

fn check(tests: &[Condition], limit: i64) -> Option<()> {
    for Condition { form, test } in tests {
        magnitude(form, limit)?;
        if let Test::Divisible(d, _) = test {
            i64::try_from(d).ok()?;
        }
    }
    Some(())
}

// A positive divisor cannot increase the magnitude of an integer.
fn bound(floor: &Floor, limit: i64) -> Option<i64> {
    i64::try_from(&floor.divisor).ok()?;
    magnitude(&floor.numerator, limit)
}

// Only points inside a range reach the body, so its bounds limit the index.
fn range(range: &LoopRange, limit: i64) -> Option<i64> {
    check(&range.guard, limit)?;
    i64::try_from(&range.step).ok()?;
    magnitude(&range.phase, limit)?;
    let mut bounds = range.lower.iter().chain(&range.upper);
    bounds.try_fold(limit, |inner, form| Some(inner.max(bound(form, limit)?)))
}

fn visit(nodes: &[LoopNode], limit: i64) -> Option<()> {
    for node in nodes {
        match node {
            LoopNode::Let { value, body, .. } => visit(body, limit.max(bound(value, limit)?))?,
            LoopNode::If { any, body } => {
                any.iter().try_for_each(|all| check(all, limit))?;
                visit(body, limit)?;
            }
            LoopNode::Scan { ranges, body, .. } => {
                let mut ranges = ranges.iter();
                let inner = ranges.try_fold(limit, |inner, r| Some(inner.max(range(r, limit)?)));
                visit(body, inner?)?;
            }
            LoopNode::Call { .. } => {}
        }
    }
    Some(())
}

// Choose once. A retry after the first emit would duplicate caller side effects.
// The runtime i32 check must cover the same input range as the proof above.
pub(super) fn finish(nodes: &[LoopNode], emitter: Emitter) -> String {
    let narrow = visit(nodes, i64::from(i32::MIN).abs()).is_some();
    let dispatch = narrow && !emitter.params.is_empty();
    let mut text = HEADER.to_owned();
    for (name, slot) in &emitter.params {
        let name = name.to_string();
        writeln!(text, "let p{slot}=*params.get({name:?}).ok_or(\"missing parameter\")?;").unwrap();
    }
    if dispatch {
        text.push_str("macro_rules! scan {($i:ty)=>{{type I=$i;\n");
        for slot in emitter.params.values() {
            writeln!(text, "let p{slot}=p{slot} as I;").unwrap();
        }
    } else {
        text.push_str(if narrow { "type I=i64;\n" } else { "type I=i128;\n" });
    }
    // The magnitude proof covers every intermediate in the i64 expansion.
    // Keep the same left-to-right, fallible calls for the checked i128 path.
    for (op, sign) in emitter.operations {
        write!(text, "fn poly_{op}(a:I,b:I)->Result<I,&'static str>{{").unwrap();
        if narrow {
            write!(text, "if I::BITS==64 {{return Ok(a{sign}b)}}").unwrap();
        }
        writeln!(text, "a.checked_{op}(b).ok_or(\"overflow\")}}").unwrap();
    }
    text.extend(emitter.helpers);
    text.push_str(&emitter.body);
    if dispatch {
        let slots = emitter.params.values();
        let checks: Vec<_> = slots.map(|slot| format!("i32::try_from(p{slot}).is_ok()")).collect();
        text.push_str("}}}\nif ");
        text.push_str(&checks.join("&&"));
        text.push_str(" {scan!(i64)}else{scan!(i128)}\n");
    }
    text.push_str("Ok(())\n}\n");
    text
}
