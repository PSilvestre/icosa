//! Emit a C11 scan from Icosa's structured loops.
mod helpers;
use icosa::{
    Affine, Int, Name,
    algebra::{Condition, Floor, Test},
    schedule::{LoopIndex, LoopNode, LoopRange},
};
use std::collections::BTreeMap;
use std::fmt::Write;

type Result<T> = std::result::Result<T, &'static str>;

const KEYWORDS: [&str; 36] = [
    "asm", "auto", "break", "case", "char", "const", "continue", "default", "do", "double", "else",
    "enum", "extern", "float", "for", "goto", "if", "inline", "int", "long", "register",
    "restrict", "return", "short", "signed", "sizeof", "static", "struct", "switch", "typedef",
    "typeof", "union", "unsigned", "void", "volatile", "while",
];
/// The first parts of the macro names in `<stdint.h>`.
const LIMITS: [&str; 7] = ["INT", "UINT", "SIZE_", "PTRDIFF_", "SIG_ATOMIC_", "WCHAR_", "WINT_"];
const INCLUDES: &str = "#include <stddef.h>\n#include <stdint.h>\n\n";
const EMIT: &str = "void (*emit)(void *, const char *, const int64_t *, size_t)";

/// How to print the function.
#[derive(Clone, Copy, Debug)]
pub struct Options<'a> {
    /// The name of the function: a C identifier that starts with a letter.
    pub name: &'a str,
    /// Put an `OpenMP` pragma on the outermost loops that [`icosa::Schedule::mark_parallel`]
    /// marked. The `emit` callback must then allow concurrent calls.
    pub openmp: bool,
}

impl Default for Options<'_> {
    fn default() -> Self {
        Self { name: "icosa_run", openmp: false }
    }
}

impl Options<'_> {
    fn check(&self) -> Result<()> {
        let word = |b: u8| b.is_ascii_alphanumeric() || b == b'_';
        let identifier = self.name.starts_with(|c: char| c.is_ascii_alphabetic())
            && self.name.bytes().all(word)
            && !KEYWORDS.contains(&self.name);
        if !identifier {
            return Err("the function name is not a C identifier that starts with a letter");
        }
        let header = ["NULL", "offsetof"].contains(&self.name)
            || self.name.ends_with("_t")
            || LIMITS.iter().any(|prefix| self.name.starts_with(prefix));
        if header || helpers::is_helper(self.name) {
            return Err("the generated code or its headers use the function name");
        }
        Ok(())
    }
}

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

/// Prints the scan with plain arithmetic, or as statements that check each operation.
struct Writer<'a> {
    parameters: &'a BTreeMap<Name, usize>,
    checked: bool,
    /// Whether a marked loop gets a pragma.
    openmp: bool,
    /// The number of checked sums.
    sums: usize,
    depth: usize,
    body: String,
}

impl Writer<'_> {
    fn line(&mut self, text: &str) {
        self.body.push_str(&"    ".repeat(self.depth));
        self.body.push_str(text);
        self.body.push('\n');
    }

    fn open(&mut self, head: &str) {
        self.line(&format!("{head}{{"));
        self.depth += 1;
    }

    fn close(&mut self, tail: &str) {
        self.depth -= 1;
        self.line(&format!("}}{tail}"));
    }

    fn index(&self, index: LoopIndex) -> String {
        match index {
            LoopIndex::Outer(i) => format!("t{i}"),
            LoopIndex::Coordinate(i) => format!("x{i}"),
            LoopIndex::Floor(i) => format!("q{i}"),
            LoopIndex::Parameter(name) => format!("p{}", self.parameters[&name]),
        }
    }

    fn constant(&self, n: &Int) -> Result<String> {
        let literal = literal(n)?;
        Ok(if self.checked { literal } else { n.to_string() })
    }

    /// An expression for the form. The checked scan computes a sum in statements before it.
    fn affine(&mut self, form: &Affine) -> Result<String> {
        if !self.checked {
            return Ok(LoopIndex::sum(form, |x| self.index(x)));
        }
        let start = literal(form.intercept())?;
        let terms: Vec<_> = LoopIndex::terms(form).collect();
        match terms.as_slice() {
            [] => return Ok(start),
            [(x, c)] if **c == Int::ONE && *form.intercept() == Int::ZERO => {
                return Ok(self.index(*x));
            }
            _ => {}
        }
        let sum = format!("a{}", self.sums);
        self.sums += 1;
        self.line(&format!("int64_t {sum} = {start};"));
        for (x, c) in terms {
            let (x, c) = (self.index(x), literal(c)?);
            self.line(&format!("if (icosa_term(&{sum}, {x}, {c})) return 2;"));
        }
        Ok(sum)
    }

    fn condition(&mut self, condition: &Condition) -> Result<String> {
        let (left, operator, right) = condition.sides();
        let (mut left, right) = (self.affine(&left)?, self.affine(&right)?);
        if let Test::Divisible(d, _) = &condition.test {
            left = format!("icosa_mod({left}, {})", self.constant(d)?);
        }
        Ok(format!("{left} {operator} {right}"))
    }

    fn clause(&mut self, tests: &[Condition]) -> Result<String> {
        let tests: Vec<_> = tests.iter().map(|t| self.condition(t)).collect::<Result<_>>()?;
        Ok(tests.join(" && "))
    }

    /// Leave the enclosing `do` block at the first test that is false.
    fn guard(&mut self, tests: &[Condition]) -> Result<()> {
        for test in tests {
            let test = self.condition(test)?;
            self.line(&format!("if (!({test})) break;"));
        }
        Ok(())
    }

    /// The numerator over the divisor, rounded up for a lower bound and down otherwise.
    fn quotient(&mut self, Floor { numerator, divisor }: &Floor, lower: bool) -> Result<String> {
        let x = self.affine(numerator)?;
        if *divisor == Int::ONE {
            return Ok(x);
        }
        let round = if lower { "icosa_ceil" } else { "icosa_floor" };
        Ok(format!("{round}({x}, {})", self.constant(divisor)?))
    }

    fn bound(&mut self, bounds: &[Floor], lower: bool) -> Result<String> {
        let choice = if lower { "icosa_max" } else { "icosa_min" };
        let bounds = bounds.iter().map(|b| self.quotient(b, lower));
        let bounds = bounds.collect::<Result<Vec<_>>>()?.into_iter();
        let bound = bounds.reduce(|a, b| format!("{choice}({a}, {b})"));
        Ok(bound.expect("a range has bounds on each side"))
    }

    fn span(&mut self, range: &LoopRange) -> Result<String> {
        let (lo, hi) = (self.bound(&range.lower, true)?, self.bound(&range.upper, false)?);
        let (phase, step) = (self.affine(&range.phase)?, self.constant(&range.step)?);
        Ok(format!("icosa_start({lo}, {hi}, {phase}, {step})"))
    }

    /// One loop over a single range with plain arithmetic.
    fn count(&mut self, x: &str, range: &LoopRange, body: &[LoopNode], pragma: bool) -> Result<()> {
        if !range.guard.is_empty() {
            let guard = self.clause(&range.guard)?;
            self.open(&format!("if ({guard}) "));
        }
        let (mut lo, hi) = (self.bound(&range.lower, true)?, self.bound(&range.upper, false)?);
        let mut next = format!("++{x}");
        if range.step != Int::ONE {
            let (phase, step) = (self.affine(&range.phase)?, self.constant(&range.step)?);
            lo = format!("icosa_first({lo}, {phase}, {step})");
            next = format!("{x} += {step}");
        }
        if pragma {
            self.body.push_str("#pragma omp parallel for\n");
        }
        self.open(&format!("for (int64_t {x} = {lo}; {x} <= {hi}; {next}) "));
        self.nodes(body)?;
        self.close("");
        if !range.guard.is_empty() {
            self.close("");
        }
        Ok(())
    }

    /// One loop over the union of the ranges.
    fn merge(&mut self, x: &str, ranges: &[LoopRange], body: &[LoopNode]) -> Result<()> {
        let n = ranges.len();
        self.open("");
        self.line(&format!("icosa_span spans[{n}] = {{0}};"));
        for (i, range) in ranges.iter().enumerate() {
            self.open("do ");
            self.guard(&range.guard)?;
            let span = self.span(range)?;
            self.line(&format!("spans[{i}] = {span};"));
            self.close(" while (0);");
        }
        self.line(&format!("int64_t {x};"));
        self.open(&format!("while (icosa_next(spans, {n}, &{x})) "));
        self.nodes(body)?;
        self.close("");
        self.close("");
        Ok(())
    }

    fn choose(&mut self, any: &[Vec<Condition>], body: &[LoopNode]) -> Result<()> {
        if self.checked {
            self.open("");
            self.line("int take = 0;");
            for all in any {
                self.open("if (!take) do ");
                self.guard(all)?;
                self.line("take = 1;");
                self.close(" while (0);");
            }
            self.open("if (take) ");
        } else {
            let any = any.iter().map(|all| self.clause(all)).collect::<Result<Vec<_>>>()?;
            let any = if let [all] = any.as_slice() {
                all.clone()
            } else {
                format!("({})", any.join(") || ("))
            };
            self.open(&format!("if ({any}) "));
        }
        self.nodes(body)?;
        self.close("");
        if self.checked {
            self.close("");
        }
        Ok(())
    }

    fn call(&mut self, name: Name, arity: usize) -> Result<()> {
        let xs: Vec<_> = (0..arity).map(|i| format!("x{i}")).collect();
        let xs = if arity == 0 {
            "NULL".into()
        } else {
            format!("(const int64_t[]){{{}}}", xs.join(", "))
        };
        let test = if self.checked { "if (emit) " } else { "" };
        self.line(&format!("{test}emit(ctx, {}, {xs}, {arity});", quoted(name)?));
        Ok(())
    }

    fn nodes(&mut self, nodes: &[LoopNode]) -> Result<()> {
        for node in nodes {
            match node {
                LoopNode::Let { index, value, body } => {
                    self.open("");
                    let (x, value) = (self.index(*index), self.quotient(value, false)?);
                    self.line(&format!("int64_t {x} = {value};"));
                    self.nodes(body)?;
                    self.close("");
                }
                LoopNode::If { any, body } => self.choose(any, body)?,
                LoopNode::Scan { index, parallel, ranges, body, .. } => {
                    let x = self.index(*index);
                    match ranges.as_slice() {
                        [range] if !self.checked => {
                            // Only one level of a nest gets a team of threads.
                            let openmp = self.openmp;
                            let pragma = openmp && *parallel;
                            self.openmp = openmp && !pragma;
                            self.count(&x, range, body, pragma)?;
                            self.openmp = openmp;
                        }
                        _ => self.merge(&x, ranges, body)?,
                    }
                }
                LoopNode::Call { name, arity } => self.call(*name, *arity)?,
            }
        }
        Ok(())
    }
}

/// The scan as a static function, and whether it can fail.
fn function(
    nodes: &[LoopNode],
    options: &Options<'_>,
    parameters: &BTreeMap<Name, usize>,
    checked: bool,
) -> Result<(String, bool)> {
    let openmp = options.openmp && !checked;
    let mut writer = Writer { parameters, checked, openmp, sums: 0, depth: 1, body: String::new() };
    writer.nodes(nodes)?;
    if checked {
        writer.line("return 0;");
    }
    let (result, suffix) = if checked { ("int", "checked") } else { ("void", "plain") };
    let slots: Vec<_> = parameters.values().map(|slot| format!(", int64_t p{slot}")).collect();
    let slots = slots.concat();
    let head = format!("static {result} {}_{suffix}(void *ctx, {EMIT}{slots}) {{\n", options.name);
    Ok((head + &writer.body + "}\n\n", writer.sums > 0))
}

/// Emit a self-contained C11 function for GCC or Clang:
/// ```c
/// int name(void *ctx, int (*lookup)(void *, const char *, int64_t *),
///          void (*emit)(void *, const char *, const int64_t *, size_t));
/// ```
/// `lookup` writes the value of a parameter and returns nonzero on success. The function returns
/// 0 on success, 1 for a missing parameter and 2 for an overflow. An error comes before the
/// first call of `emit`.
///
/// The scan uses plain arithmetic for the parameters that [`LoopNode::parameter_limit`] proves
/// safe. For others it checks each operation and runs once without calls first.
pub fn emit(nodes: &[LoopNode], options: &Options<'_>) -> Result<String> {
    options.check()?;
    let name = options.name;
    let parameters: BTreeMap<Name, usize> =
        LoopNode::parameters(nodes).into_iter().zip(0..).collect();
    let arguments: Vec<_> = parameters.values().map(|slot| format!(", p{slot}")).collect();
    let arguments = arguments.concat();
    let limit = LoopNode::parameter_limit(nodes);

    let mut functions = String::new();
    let mut run = format!(
        "int {name}(void *ctx, int (*lookup)(void *, const char *, int64_t *),\n    {EMIT}) {{\n"
    );
    if parameters.is_empty() {
        run.push_str("    (void)lookup;\n");
    }
    for (parameter, slot) in &parameters {
        let parameter = quoted(*parameter)?;
        writeln!(run, "    int64_t p{slot};").unwrap();
        writeln!(run, "    if (!lookup || !lookup(ctx, {parameter}, &p{slot})) return 1;").unwrap();
    }
    if nodes.is_empty() {
        run.push_str("    (void)ctx;\n    (void)emit;\n    return 0;\n}\n");
        return Ok(format!("{INCLUDES}{run}"));
    }
    if let Some(limit) = limit {
        functions.push_str(&function(nodes, options, &parameters, false)?.0);
        let within = |p: &usize| format!("p{p} >= -INT64_C({limit}) && p{p} <= INT64_C({limit})");
        let tests: Vec<_> = parameters.values().map(within).collect();
        let head = match tests.as_slice() {
            [] => String::new(),
            _ => format!("if ({}) ", tests.join(" && ")),
        };
        writeln!(run, "    {head}{{\n        {name}_plain(ctx, emit{arguments});").unwrap();
        run.push_str("        return 0;\n    }\n");
    }
    if limit.is_none() || !parameters.is_empty() {
        let (checked, can_fail) = function(nodes, options, &parameters, true)?;
        functions.push_str(&checked);
        if can_fail {
            writeln!(run, "    if ({name}_checked(ctx, NULL{arguments})) return 2;").unwrap();
        }
        writeln!(run, "    return {name}_checked(ctx, emit{arguments});").unwrap();
    }
    run.push_str("}\n");
    functions.push_str(&run);
    let helpers = helpers::used(&functions);
    Ok(format!("{INCLUDES}{helpers}\n{functions}"))
}
