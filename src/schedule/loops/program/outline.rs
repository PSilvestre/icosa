//! Kernels from marked nodes.
use super::forms::outer;
use super::{LoopIndex, LoopNode};
use crate::{Affine, Name};
use std::collections::BTreeSet;

/// The body of a mark as a program of its own. It relies on the facts that the host checks in its
/// [`LoopNode::Assume`], and on the levels around the mark. Run it only from a launch.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Kernel {
    /// The outer indices that the body reads, each with the parameter that holds its value.
    pub parameters: Vec<(LoopIndex, Name)>,
    /// It starts with a [`LoopNode::Let`] for each parameter.
    pub body: Vec<LoopNode>,
}

/// Move the body of each mark `name` into a kernel, and put a [`LoopNode::Launch`] in its place.
/// Equal bodies share a kernel. A mark inside another one with this name stays in its body.
///
/// ```
/// use icosa::schedule::{Form, Loops, Shape, outline};
/// use icosa::{Problem, Set, Solver};
/// let problem: Problem = "domain = [N] -> { S[i, j] : 0 <= i < N and 0 <= j <= i }".parse()?;
/// let schedule = problem.solve(&Solver::default())?;
/// let shape = Shape::default().form(Loops::at(1), Form::Mark("row".into()));
/// let (host, kernels) = outline(schedule.lower(&Set::universe(), &shape)?, "row");
/// assert_eq!(host[0].to_string(), "for x0 in [0, $N - 1]:\n    launch 0(x0)");
/// assert_eq!(kernels[0].parameters[0].1.to_string(), "x0");
/// # Ok::<(), icosa::Error>(())
/// ```
pub fn outline(nodes: Vec<LoopNode>, name: impl Into<Name>) -> (Vec<LoopNode>, Vec<Kernel>) {
    let used = LoopNode::parameters(&nodes);
    let mut outliner = Outliner { name: name.into(), used, kernels: Vec::new() };
    let nodes = outliner.nodes(nodes);
    (nodes, outliner.kernels)
}

struct Outliner {
    name: Name,
    /// The parameters of the program.
    used: BTreeSet<Name>,
    kernels: Vec<Kernel>,
}

impl Outliner {
    fn nodes(&mut self, nodes: Vec<LoopNode>) -> Vec<LoopNode> {
        let mut out = Vec::with_capacity(nodes.len());
        for mut node in nodes {
            node = match node {
                LoopNode::Mark { name, indices, body, .. } if name == self.name => {
                    let arguments: Vec<_> = outer(&body).into_iter().collect();
                    let kernel = self.kernel(&arguments, body);
                    LoopNode::Launch { kernel, arguments, indices }
                }
                _ => {
                    if let Some(body) = node.body_mut() {
                        *body = self.nodes(std::mem::take(body));
                    }
                    node
                }
            };
            out.push(node);
        }
        out
    }

    /// The position of the kernel that runs `body`.
    fn kernel(&mut self, arguments: &[LoopIndex], mut body: Vec<LoopNode>) -> usize {
        let mut parameters = Vec::with_capacity(arguments.len());
        for &index in arguments {
            let mut name = index.to_string();
            while self.used.contains(&Name::from(name.as_str())) {
                name.push('_');
            }
            parameters.push((index, Name::from(name.as_str())));
        }
        for &(index, name) in parameters.iter().rev() {
            body = vec![LoopNode::Let { index, value: Affine::parameter(name).into(), body }];
        }
        let kernel = Kernel { parameters, body };
        let known = self.kernels.iter().position(|old| *old == kernel);
        known.unwrap_or_else(|| {
            self.kernels.push(kernel);
            self.kernels.len() - 1
        })
    }
}
