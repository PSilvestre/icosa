//! Emit a checked C11 scan from Icosa's structured loops.
use icosa::{Affine, Condition, Floor, Int, LoopIndex, LoopNode, LoopRange, Name, Test};
use std::collections::BTreeMap;
use std::fmt::Write;

type Result<T> = std::result::Result<T, &'static str>;

fn literal(n: &Int) -> Result<String> {
    let n = i64::try_from(n).map_err(|_| "loop constant outside int64_t")?;
    Ok(match n {
        i64::MIN => "INT64_MIN".into(),
        n if n < 0 => format!("(-INT64_C({}))", -n),
        n => format!("INT64_C({n})"),
    })
}

fn quoted(name: Name) -> Result<String> {
    let mut out = String::from("\"");
    for b in name.to_string().bytes() {
        match b {
            0 => return Err("C names cannot contain a null byte"),
            b'a'..=b'z' | b'A'..=b'Z' | b'0'..=b'9' | b'_' => out.push(char::from(b)),
            _ => write!(out, "\\{b:03o}").unwrap(),
        }
    }
    out.push('"');
    Ok(out)
}

#[derive(Default)]
struct Writer {
    body: String,
    parameters: BTreeMap<Name, usize>,
    next: usize,
    scans: bool,
}

impl Writer {
    fn index(&mut self, index: LoopIndex) -> String {
        match index {
            LoopIndex::Outer(i) => format!("t{i}"),
            LoopIndex::Coordinate(i) => format!("x{i}"),
            LoopIndex::Floor(i) => format!("q{i}"),
            LoopIndex::Parameter(name) => {
                let slot = self.parameters.len();
                format!("p{}", self.parameters.entry(name).or_insert(slot))
            }
        }
    }

    fn affine(&mut self, f: &Affine) -> Result<String> {
        let c = literal(f.intercept())?;
        if LoopIndex::terms(f).next().is_none() {
            return Ok(c);
        }
        let sum = format!("a{}", self.next);
        self.next += 1;
        writeln!(self.body, "int64_t {sum} = {c};").unwrap();
        for (index, k) in LoopIndex::terms(f) {
            let x = self.index(index);
            let k = literal(k)?;
            writeln!(self.body, "if (icosa_term(&{sum}, {x}, {k})) return 2;").unwrap();
        }
        Ok(sum)
    }

    // Each conjunction lives in a do-while block. Stop at the first false test.
    fn guard(&mut self, tests: &[Condition]) -> Result<()> {
        for Condition { form, test } in tests {
            let x = self.affine(form)?;
            let reject = match test {
                Test::Nonnegative => format!("{x} < 0"),
                Test::Equal => format!("{x} != 0"),
                Test::Unequal => format!("{x} == 0"),
                Test::Divisible(d, yes) => {
                    let op = if *yes { "!=" } else { "==" };
                    format!("{x} % {} {op} 0", literal(d)?)
                }
            };
            writeln!(self.body, "if ({reject}) break;").unwrap();
        }
        Ok(())
    }

    // The numerator over the divisor, rounded up for a lower bound and down otherwise.
    fn quotient(&mut self, Floor { numerator, divisor }: &Floor, lower: bool) -> Result<String> {
        self.scans = true;
        let x = self.affine(numerator)?;
        Ok(format!("icosa_bound({x}, {}, {})", literal(divisor)?, i32::from(lower)))
    }

    fn range(&mut self, i: usize, range: &LoopRange) -> Result<()> {
        self.body.push_str("do {\n");
        self.guard(&range.guard)?;
        for (bounds, var, op, lower) in
            [(&range.lower, "lo", ">", true), (&range.upper, "hi", "<", false)]
        {
            if bounds.is_empty() {
                return Err("unbounded scan");
            }
            for (j, bound) in bounds.iter().enumerate() {
                let bound = self.quotient(bound, lower)?;
                if j == 0 {
                    writeln!(self.body, "int64_t {var} = {bound};").unwrap();
                } else {
                    writeln!(self.body, "if ({bound} {op} {var}) {var} = {bound};").unwrap();
                }
            }
        }
        let r = self.affine(&range.phase)?;
        let d = literal(&range.step)?;
        writeln!(self.body, "spans[{i}] = icosa_start(lo, hi, {r}, {d});\n}} while (0);").unwrap();
        Ok(())
    }

    fn scan(&mut self, index: LoopIndex, ranges: &[LoopRange], body: &[LoopNode]) -> Result<()> {
        self.scans = true;
        let n = ranges.len();
        if n == 0 {
            return Err("empty scan");
        }
        writeln!(self.body, "icosa_span spans[{n}] = {{0}};").unwrap();
        for (i, range) in ranges.iter().enumerate() {
            self.range(i, range)?;
        }
        let x = self.index(index);
        writeln!(self.body, "int64_t {x};\nwhile (icosa_next(spans, {n}, &{x})) {{").unwrap();
        self.nodes(body)?;
        self.body.push_str("}\n");
        Ok(())
    }

    fn call(&mut self, name: Name, arity: usize) -> Result<()> {
        let coords = if arity == 0 {
            "NULL".to_string()
        } else {
            let xs = (0..arity).map(|i| format!("x{i}")).collect::<Vec<_>>();
            format!("(const int64_t[]){{{}}}", xs.join(", "))
        };
        writeln!(self.body, "emit(ctx, {}, {coords}, {arity});", quoted(name)?).unwrap();
        Ok(())
    }

    fn nodes(&mut self, nodes: &[LoopNode]) -> Result<()> {
        for node in nodes {
            self.body.push_str("{\n");
            match node {
                LoopNode::Let { index, value, body } => {
                    let value = self.quotient(value, false)?;
                    let x = self.index(*index);
                    writeln!(self.body, "int64_t {x} = {value};\n(void){x};").unwrap();
                    self.nodes(body)?;
                }
                LoopNode::If { any, body } => {
                    self.body.push_str("int take = 0;\n");
                    for all in any {
                        self.body.push_str("if (!take) do {\n");
                        self.guard(all)?;
                        self.body.push_str("take = 1;\n} while (0);\n");
                    }
                    self.body.push_str("if (take) {\n");
                    self.nodes(body)?;
                    self.body.push_str("}\n");
                }
                LoopNode::Scan { index, ranges, body } => self.scan(*index, ranges, body)?,
                LoopNode::Call { name, arity } => self.call(*name, *arity)?,
            }
            self.body.push_str("}\n");
        }
        Ok(())
    }
}

/// Emit a self-contained C11 function for GCC or Clang. Each referenced
/// parameter must fit in int64_t. A nonzero lookup result means success.
pub fn emit(nodes: &[LoopNode]) -> Result<String> {
    let mut writer = Writer::default();
    writer.nodes(nodes)?;
    let mut code = String::from("#include <stdint.h>\n#include <stddef.h>\n\n");
    if writer.next > 0 {
        code.push_str(
            r"static inline int icosa_term(int64_t *sum, int64_t x, int64_t coefficient) {
    int64_t product;
    return __builtin_mul_overflow(x, coefficient, &product)
        || __builtin_add_overflow(*sum, product, sum);
}

",
        );
    }
    if writer.scans {
        code.push_str(include_str!("scan.h"));
    }
    code.push_str(
        r"int icosa_run(void *ctx, int (*lookup)(void *, const char *, int64_t *),
              void (*emit)(void *, const char *, const int64_t *, size_t)) {
    (void)ctx;
    (void)lookup;
    (void)emit;
",
    );
    for (name, i) in writer.parameters {
        let name = quoted(name)?;
        writeln!(code, "int64_t p{i};\nif (!lookup || !lookup(ctx, {name}, &p{i})) return 1;")
            .unwrap();
    }
    code.push_str(&writer.body);
    code.push_str("return 0;\n}\n");
    Ok(code)
}
