//! Compare compiled loops with checked schedules.
use super::compile::{compile, run};
use icosa::schedule::{Form, Loops, Shape, Step, rust};
use icosa::{Schedule, Set, Values};
use std::error::Error;
use std::fmt::Write;

/// Compile the loops of several shapes together, with the values of `known` in place of these
/// parameters. For each value of N in `inputs` the calls must equal the instances of the
/// schedule in order, including how often each one runs.
pub(crate) fn check_known(
    schedule: &Schedule,
    tag: &str,
    known: &Values,
    inputs: &[i128],
) -> Result<(), Box<dyn Error>> {
    let mut expected = String::new();
    for &n in inputs {
        let mut params = known.clone();
        params.insert("N".into(), n.into());
        let plan = schedule.instantiate(&params, 4096)?;
        for point in plan.plan().0.iter().flat_map(Step::points) {
            writeln!(expected, "{n} {}{:?}", point.space.name(), point.coordinates)?;
        }
    }
    let shape = |form| Shape::default().form(Loops::all(), form);
    let mut shapes = vec![Shape::default(), shape(Form::Whole), shape(Form::Separate)];
    // A schedule without loops has nothing to copy.
    let copied = [(3, false), (4, true)].map(|(by, aligned)| shape(Form::Unroll { by, aligned }));
    let lowers = |shape: &Shape| schedule.lower(&Set::from(known), shape).is_ok();
    shapes.extend(copied.into_iter().filter(lowers));
    let mut source = String::from("fn main() {\n");
    for shape in &shapes {
        let code = rust(&schedule.lower(&Set::from(known), shape)?)?;
        writeln!(source, "{{ {code} for n in {inputs:?} {{")?;
        source.push_str(
            r#"
            let params = std::collections::BTreeMap::from([("N".into(), n)]);
            run(&params, |name, x| println!("{n} {name}{x:?}")).unwrap();
            }
            println!("---");
            }
            "#,
        );
    }
    source.push_str("}\n");
    let output = run(&compile(tag, &source)?, &[])?;
    let mut traces = output.split_terminator("---\n");
    for shape in &shapes {
        assert_eq!(traces.next(), Some(expected.as_str()), "{tag} with {shape:?}");
    }
    assert_eq!(traces.next(), None);
    Ok(())
}

/// [`check_known`] for loops that keep every parameter.
pub(crate) fn check_traces(
    schedule: &Schedule,
    tag: &str,
    inputs: &[i128],
) -> Result<(), Box<dyn Error>> {
    check_known(schedule, tag, &Values::new(), inputs)
}
