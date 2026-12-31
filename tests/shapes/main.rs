//! Loops in the form that a shape requests.
#[path = "../support/compile.rs"]
mod compile;
mod compiled;
mod kernels;
mod loops;
#[path = "../support/nodes.rs"]
mod nodes;
mod printed;
mod random;
mod refused;
mod regions;
use icosa::schedule::{LoopNode, Loops, Need, Shape, Step, outline};
use icosa::{Edit, Point, Problem, Relation, Schedule, Set, Values};
use nodes::Machine;

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

fn mapped(problem: &str, map: &str) -> icosa::Result<Schedule> {
    let problem: Problem = problem.parse()?;
    let times = map.parse::<Relation>()?.restrict_domain(problem.domain())?;
    Schedule::from_map(problem, &times)
}

/// The number of calls in the program.
fn calls(nodes: &[LoopNode]) -> usize {
    LoopNode::walk(nodes).filter(|node| matches!(node, LoopNode::Call { .. })).count()
}

fn tile(sizes: &[u32]) -> Edit {
    Edit::Tile { path: vec![], sizes: sizes.to_vec() }
}

/// The parameter N.
fn params(n: i64) -> Values {
    Values::from([("N".into(), n.into())])
}

/// The text of nodes.
fn text(nodes: &[LoopNode]) -> String {
    nodes.iter().map(ToString::to_string).collect::<Vec<_>>().join("\n")
}

/// Check that the loops run the instances of the schedule in order, where `call` gives the text
/// of one call, and that a host with its kernels runs the same calls. Return the loops.
fn check(
    schedule: &Schedule,
    shape: &Shape,
    inputs: impl Iterator<Item = i64>,
    call: impl Fn(&Point, i64) -> String,
) -> Result<Vec<LoopNode>> {
    checked(schedule, &Set::universe(), shape, inputs, call)
}

/// The same for the parameters in `context`, which has each of `inputs`.
fn checked(
    schedule: &Schedule,
    context: &Set,
    shape: &Shape,
    inputs: impl Iterator<Item = i64>,
    call: impl Fn(&Point, i64) -> String,
) -> Result<Vec<LoopNode>> {
    let nodes = schedule.lower(context, shape)?;
    let (host, kernels) = outline(nodes.clone(), "mark");
    for n in inputs {
        let params = params(n);
        let plan = schedule.instantiate(&params, 1 << 14)?;
        let points = plan.plan().0.iter().flat_map(Step::points);
        let expected: Vec<_> = points.map(|point| call(point, n)).collect();
        let mut sizes = None;
        for nodes in [&nodes, &host] {
            let mut machine = Machine::new(&params, &kernels);
            machine.run(nodes);
            if machine.calls != expected || machine.broken.is_some() {
                let (map, broken) = (schedule.map()?, machine.broken.unwrap_or_default());
                let (found, text) = (machine.calls, text(nodes));
                let error = format!("N = {n}\n{map}\n{text}\n{broken}\n{found:?}\n{expected:?}");
                return Err(error.into());
            }
            assert_eq!(*sizes.get_or_insert_with(|| machine.sizes.clone()), machine.sizes);
        }
    }
    Ok(nodes)
}

/// The text of a call without values.
fn plain(point: &Point, _: i64) -> String {
    point.to_string()
}

#[test]
fn whole_tiles_of_a_skewed_cube_have_constant_bounds() -> Result<()> {
    let map = "{A[i,j,k]->[i,i+j,i+k]}";
    let small = mapped("domain=[N]->{A[i,j,k]:0<=i,j,k<N}", map)?.edit(&[tile(&[3, 2, 2])])?;
    let large = mapped("domain=[N]->{A[i,j,k]:0<=i,j,k<N}", map)?.edit(&[tile(&[32, 32, 32])])?;
    let shape = Shape::default().cut(small.whole(3)?);
    check(&small, &shape, -1..10, plain)?;
    let full = large.whole(3)?;
    let mut shape = Shape::default().cut(full.clone());
    for level in 3..6 {
        let inner = Loops::at(level).within(full.clone());
        shape = shape.need(inner.clone(), Need::Fixed).need(inner, Need::Plain);
    }
    large.lower(&Set::universe(), &shape)?;
    Ok(())
}
