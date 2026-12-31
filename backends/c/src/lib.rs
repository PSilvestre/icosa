//! Emit a C11 scan from Icosa's structured loops.
mod helpers;
use icosa::{
    Affine, Int, Name,
    algebra::{Condition, Floor, Test},
    schedule::{Indices, LoopIndex, LoopNode, LoopRange},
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
/// The arguments for one array.
const ARRAY: &str = ", const int64_t *, size_t";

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

/// The functions that the caller supplies.
#[derive(Clone, Copy)]
struct Callbacks {
    /// Some statement runs outside the kernels.
    calls: bool,
    /// Each gets a second array, with the index values.
    values: bool,
    /// Kernels have a function of their own.
    launches: bool,
}

impl Callbacks {
    fn of(nodes: &[LoopNode]) -> Self {
        let call = |node: &LoopNode| matches!(node, LoopNode::Call { .. });
        let launch = |node: &LoopNode| matches!(node, LoopNode::Launch { .. });
        let valued = |node: &LoopNode| match node {
            LoopNode::Call { indices, .. } | LoopNode::Launch { indices, .. } => {
                !indices.is_empty()
            }
            _ => false,
        };
        Self {
            calls: LoopNode::walk(nodes).any(call),
            values: LoopNode::walk(nodes).any(valued),
            launches: LoopNode::walk(nodes).any(launch),
        }
    }

    fn names(self) -> impl Iterator<Item = &'static str> {
        std::iter::once("emit").chain(self.launches.then_some("launch"))
    }

    /// The parameters of a function that calls them.
    fn declared(self) -> String {
        let values = if self.values { ARRAY } else { "" };
        let first = |name| if name == "emit" { "const char *" } else { "size_t" };
        let declare = |name| format!("void (*{name})(void *, {}{ARRAY}{values})", first(name));
        self.names().map(declare).collect::<Vec<_>>().join(",\n    ")
    }
}

/// An array literal and its length, as arguments.
fn array(items: &[String]) -> String {
    match items {
        [] => ", NULL, 0".into(),
        _ => format!(", (const int64_t[]){{{}}}, {}", items.join(", "), items.len()),
    }
}

/// Prints the scan with plain arithmetic, or as statements that check each operation.
struct Writer<'a> {
    parameters: &'a BTreeMap<Name, usize>,
    checked: bool,
    /// Whether a marked loop gets a pragma.
    openmp: bool,
    callbacks: Callbacks,
    /// The number of checked sums.
    sums: usize,
    /// The number of values with several cases.
    choices: usize,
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

    /// Set `take` after `then`, if no earlier attempt did and all `tests` hold.
    fn attempt(
        &mut self,
        tests: &[Condition],
        then: impl FnOnce(&mut Self) -> Result<()>,
    ) -> Result<()> {
        self.open("if (!take) do ");
        self.guard(tests)?;
        then(self)?;
        self.line("take = 1;");
        self.close(" while (0);");
        Ok(())
    }

    /// Set `take` if some clause of `any` holds.
    fn take(&mut self, any: &[Vec<Condition>]) -> Result<()> {
        self.line("int take = 0;");
        any.iter().try_for_each(|all| self.attempt(all, |_| Ok(())))
    }

    fn choose(&mut self, any: &[Vec<Condition>], body: &[LoopNode]) -> Result<()> {
        if self.checked {
            self.open("");
            self.take(any)?;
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

    /// The arguments with these index values. The first case that holds gives them.
    fn values(&mut self, indices: &[Indices]) -> Result<String> {
        if !self.callbacks.values {
            return Ok(String::new());
        }
        let mut items = Vec::new();
        for Indices { cases, .. } in indices {
            if let [(_, values)] = cases.as_slice() {
                for value in values {
                    items.push(self.affine(value)?);
                }
                continue;
            }
            let arity = cases.first().map_or(0, |(_, values)| values.len());
            if arity == 0 {
                continue;
            }
            let choice = self.choices;
            self.choices += 1;
            self.line(&format!("int64_t v{choice}[{arity}] = {{0}};"));
            self.open("");
            self.line("int take = 0;");
            for (tests, values) in cases {
                self.attempt(tests, |writer| {
                    for (i, value) in values.iter().enumerate() {
                        let value = writer.affine(value)?;
                        writer.line(&format!("v{choice}[{i}] = {value};"));
                    }
                    Ok(())
                })?;
            }
            self.close("");
            items.extend((0..arity).map(|i| format!("v{choice}[{i}]")));
        }
        Ok(array(&items))
    }

    /// Call `callback` with its first argument, coordinates and index values.
    fn call(&mut self, callback: &str, first: &str, xs: &[String], more: &[Indices]) -> Result<()> {
        let values = self.values(more)?;
        let test = if self.checked { format!("if ({callback}) ") } else { String::new() };
        self.line(&format!("{test}{callback}(ctx, {first}{}{values});", array(xs)));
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
                LoopNode::Assume { any, body } => {
                    if !body.is_empty() {
                        return Err("an assumption holds in the whole program");
                    }
                    self.open("");
                    self.take(any)?;
                    self.line("if (!take) return 3;");
                    self.close("");
                }
                LoopNode::Mark { name, body, .. } => {
                    self.line(&format!("// {}", quoted(*name)?));
                    self.nodes(body)?;
                }
                LoopNode::Call { name, arity, indices } => {
                    let xs: Vec<_> = (0..*arity).map(|i| format!("x{i}")).collect();
                    self.call("emit", &quoted(*name)?, &xs, indices)?;
                }
                LoopNode::Launch { kernel, arguments, indices } => {
                    let xs: Vec<_> = arguments.iter().map(|&x| self.index(x)).collect();
                    self.call("launch", &kernel.to_string(), &xs, indices)?;
                }
            }
        }
        Ok(())
    }
}

/// What a static function does.
#[derive(Clone, Copy, PartialEq)]
enum Role {
    /// Check the facts about the parameters.
    Context,
    /// Run the scan with plain arithmetic.
    Plain,
    /// Run the scan and check each operation.
    Checked,
}

/// The nodes as a static function, and whether it can overflow.
fn function(
    role: Role,
    nodes: &[LoopNode],
    options: &Options<'_>,
    parameters: &BTreeMap<Name, usize>,
    callbacks: Callbacks,
) -> Result<(String, bool)> {
    let checked = role != Role::Plain;
    let openmp = options.openmp && !checked;
    let (sums, choices, depth, body) = (0, 0, 1, String::new());
    let mut writer = Writer { parameters, checked, openmp, callbacks, sums, choices, depth, body };
    writer.nodes(nodes)?;
    if checked {
        writer.line("return 0;");
    }
    let (result, suffix) = match role {
        Role::Context => ("int", "context"),
        Role::Plain => ("void", "plain"),
        Role::Checked => ("int", "checked"),
    };
    let mut arguments: Vec<_> =
        parameters.values().map(|slot| format!("int64_t p{slot}")).collect();
    if role != Role::Context {
        arguments.splice(0..0, ["void *ctx".into(), callbacks.declared()]);
    }
    let arguments = arguments.join(", ");
    let mut head = format!("static {result} {}_{suffix}({arguments}) {{\n", options.name);
    if role != Role::Context && !callbacks.calls {
        head.push_str("    (void)emit;\n");
    }
    Ok((head + &writer.body + "}\n\n", writer.sums > 0))
}

/// Emit a self-contained C11 function for GCC or Clang:
/// ```c
/// int name(void *ctx, int (*lookup)(void *, const char *, int64_t *),
///          void (*emit)(void *, const char *, const int64_t *, size_t));
/// ```
/// `lookup` writes the value of a parameter and returns nonzero on success. The function returns
/// 0 on success, 1 for a missing parameter, 2 for an overflow and 3 for parameters outside the
/// context of the loops. An error comes before the first call of `emit`.
///
/// If the program has index values, `emit` gets those of the call as one more array and its
/// length. If it has launches, one more function follows `emit`:
/// ```c
/// void (*launch)(void *, size_t kernel, const int64_t *, size_t)
/// ```
/// It gets the arguments of the kernel, and the index values as `emit` does.
///
/// The scan uses plain arithmetic for the parameters that [`LoopNode::parameter_limit`] proves
/// safe. For others it checks each operation and runs once without calls first.
pub fn emit(nodes: &[LoopNode], options: &Options<'_>) -> Result<String> {
    options.check()?;
    let name = options.name;
    let parameters: BTreeMap<Name, usize> =
        LoopNode::parameters(nodes).into_iter().zip(0..).collect();
    let callbacks = Callbacks::of(nodes);
    let slots: Vec<_> = parameters.values().map(|slot| format!("p{slot}")).collect();
    let call = |suffix: &str, functions: Vec<&str>| {
        let slots = slots.iter().map(String::as_str);
        let arguments: Vec<_> = functions.into_iter().chain(slots).collect();
        format!("{name}_{suffix}({})", arguments.join(", "))
    };
    let run_with = |suffix| call(suffix, std::iter::once("ctx").chain(callbacks.names()).collect());

    let mut functions = String::new();
    let mut run = format!(
        "int {name}(void *ctx, int (*lookup)(void *, const char *, int64_t *),\n    {}) {{\n",
        callbacks.declared()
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
    let (context, nodes) = LoopNode::context(nodes);
    let limit = LoopNode::parameter_limit(nodes);
    let print = |role, nodes| function(role, nodes, options, &parameters, callbacks);
    if !context.is_empty() {
        functions.push_str(&print(Role::Context, &context)?.0);
        writeln!(run, "    int outside = {};", call("context", vec![])).unwrap();
        run.push_str("    if (outside) return outside;\n");
    }
    if let Some(limit) = limit {
        functions.push_str(&print(Role::Plain, nodes)?.0);
        let within = |p: &usize| format!("p{p} >= -INT64_C({limit}) && p{p} <= INT64_C({limit})");
        let tests: Vec<_> = parameters.values().map(within).collect();
        let head = match tests.as_slice() {
            [] => String::new(),
            _ => format!("if ({}) ", tests.join(" && ")),
        };
        writeln!(run, "    {head}{{\n        {};", run_with("plain")).unwrap();
        run.push_str("        return 0;\n    }\n");
    }
    if limit.is_none() || !parameters.is_empty() {
        let (checked, can_fail) = print(Role::Checked, nodes)?;
        functions.push_str(&checked);
        if can_fail {
            let quiet = std::iter::once("ctx").chain(callbacks.names().map(|_| "NULL"));
            writeln!(run, "    if ({}) return 2;", call("checked", quiet.collect())).unwrap();
        }
        writeln!(run, "    return {};", run_with("checked")).unwrap();
    }
    run.push_str("}\n");
    functions.push_str(&run);
    let helpers = helpers::used(&functions);
    Ok(format!("{INCLUDES}{helpers}\n{functions}"))
}
