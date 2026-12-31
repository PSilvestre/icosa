//! Run loop nodes without a compiler.
use icosa::algebra::{Condition, Floor, Test};
use icosa::schedule::{Indices, Kernel, LoopIndex, LoopNode, LoopRange};
use icosa::{Affine, Int, Values};
use num_integer::Integer;
use num_traits::{Signed, Zero};
use std::collections::{BTreeMap, BTreeSet};

/// A run of loop nodes for fixed parameters.
pub(crate) struct Machine<'a> {
    params: &'a Values,
    kernels: &'a [Kernel],
    values: BTreeMap<LoopIndex, Int>,
    pub(crate) calls: Vec<String>,
    /// The values of each mark and launch.
    pub(crate) sizes: Vec<String>,
    /// The level inside whose loops no test may fail.
    pub(crate) plain: Option<usize>,
    /// Whether the run is inside such a loop.
    inside: bool,
    /// The first node that broke a promise.
    pub(crate) broken: Option<String>,
}

impl<'a> Machine<'a> {
    pub(crate) fn new(params: &'a Values, kernels: &'a [Kernel]) -> Self {
        Self {
            params,
            kernels,
            values: BTreeMap::new(),
            calls: Vec::new(),
            sizes: Vec::new(),
            plain: None,
            inside: false,
            broken: None,
        }
    }

    fn form(&self, form: &Affine) -> Int {
        LoopIndex::terms(form).fold(form.intercept().clone(), |sum, (x, c)| {
            sum + c * match x {
                LoopIndex::Parameter(name) => &self.params[&name],
                _ => self.values.get(&x).unwrap_or_else(|| panic!("no value for {x:?}")),
            }
        })
    }

    fn holds(&self, tests: &[Condition]) -> bool {
        tests.iter().all(|Condition { form, test }| {
            let value = self.form(form);
            match test {
                Test::Nonnegative => !value.is_negative(),
                Test::Equal => value.is_zero(),
                Test::Unequal => !value.is_zero(),
                Test::Divisible(d, yes) => value.is_multiple_of(d) == *yes,
            }
        })
    }

    fn values_of(&self, range: &LoopRange) -> Vec<Int> {
        if !self.holds(&range.guard) {
            return Vec::new();
        }
        let up = |b: &Floor| self.form(&b.numerator).div_ceil(&b.divisor);
        let down = |b: &Floor| self.form(&b.numerator).div_floor(&b.divisor);
        let mut x = range.lower.iter().map(up).max().unwrap();
        let last = range.upper.iter().map(down).min().unwrap();
        x += (self.form(&range.phase) - &x).mod_floor(&range.step);
        let mut values = Vec::new();
        while x <= last {
            values.push(x.clone());
            x += &range.step;
        }
        values
    }

    fn bind(&mut self, x: LoopIndex, value: Int, body: &[LoopNode]) {
        let outer = self.values.insert(x, value);
        self.run(body);
        match outer {
            Some(value) => self.values.insert(x, value),
            None => self.values.remove(&x),
        };
    }

    fn promise(&mut self, kept: bool, node: &LoopNode) {
        if !kept && self.broken.is_none() {
            self.broken = Some(format!("{:?} {node}", self.values));
        }
    }

    /// The index values, each list after a space.
    fn indices(&self, indices: &[Indices]) -> String {
        let mut out = String::new();
        for Indices { cases, .. } in indices {
            let (_, values) = cases.iter().find(|(tests, _)| self.holds(tests)).unwrap();
            let values: Vec<_> = values.iter().map(|form| self.form(form).to_string()).collect();
            out.push(' ');
            out.push_str(&values.join(","));
        }
        out
    }

    /// Record the calls and check the count of a scan and that no mark is empty.
    pub(crate) fn run(&mut self, nodes: &[LoopNode]) {
        for node in nodes {
            match node {
                LoopNode::Let { index, value, body } => {
                    // In C, `int64_t q0 = q0;` reads the new variable.
                    let own = LoopIndex::terms(&value.numerator).any(|(x, _)| x == *index);
                    self.promise(!own, node);
                    let value = self.form(&value.numerator).div_floor(&value.divisor);
                    self.bind(*index, value, body);
                }
                LoopNode::If { any, body } => {
                    let holds = any.iter().any(|tests| self.holds(tests));
                    self.promise(holds || !self.inside, node);
                    if holds {
                        self.run(body);
                    }
                }
                LoopNode::Assume { any, body } => {
                    assert!(any.iter().any(|tests| self.holds(tests)), "outside the context");
                    self.run(body);
                }
                LoopNode::Scan { index, level, ranges, count, body, .. } => {
                    let runs = ranges.iter().all(|range| self.holds(&range.guard));
                    self.promise(runs || !self.inside, node);
                    let values: BTreeSet<_> =
                        ranges.iter().flat_map(|range| self.values_of(range)).collect();
                    self.promise(count.is_none_or(|count| count == values.len() as u64), node);
                    let around = self.inside;
                    self.inside |= self.plain == Some(*level);
                    for value in values {
                        self.bind(*index, value, body);
                    }
                    self.inside = around;
                }
                LoopNode::Mark { indices, body, .. } => {
                    self.sizes.push(self.indices(indices));
                    let before = self.calls.len();
                    self.run(body);
                    self.promise(self.calls.len() > before, node);
                }
                LoopNode::Call { name, arity, indices } => {
                    let x = |(k, _)| self.values[&LoopIndex::Coordinate(k)].to_string();
                    let point: Vec<_> = (0..).zip(0..*arity).map(x).collect();
                    let values = self.indices(indices);
                    self.calls.push(format!("{name}[{}]{values}", point.join(",")));
                }
                LoopNode::Launch { kernel, arguments, indices } => {
                    self.sizes.push(self.indices(indices));
                    let Kernel { parameters, body } = &self.kernels[*kernel];
                    let mut params = self.params.clone();
                    for ((_, name), x) in parameters.iter().zip(arguments) {
                        params.insert(*name, self.values[x].clone());
                    }
                    let mut inner = Machine::new(&params, self.kernels);
                    inner.run(body);
                    self.promise(!inner.calls.is_empty(), node);
                    self.calls.append(&mut inner.calls);
                    self.sizes.append(&mut inner.sizes);
                    self.broken = self.broken.take().or(inner.broken);
                }
            }
        }
    }
}
