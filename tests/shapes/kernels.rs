//! Kernels, and facts about the parameters.
use super::{Result, check, mapped, params, plain, text, tile};
use crate::nodes::Machine;
use icosa::schedule::{Form, Kernel, LoopIndex, Loops, Need, Shape, outline};
use icosa::{Edit, Set};

fn kernel_shape(level: usize) -> Shape {
    Shape::default().form(Loops::at(level), Form::Mark("mark".into()))
}

#[test]
fn a_kernel_reads_the_indices_around_it_as_parameters() -> Result<()> {
    let square = mapped("domain=[N]->{A[i,j]:0<=i,j<N}", "{A[i,j]->[i,j]}")?;
    let nodes = check(&square, &kernel_shape(1), -1..9, plain)?;
    let (host, kernels) = outline(nodes, "mark");
    assert_eq!(text(&host).trim_end(), "for x0 in [0, $N - 1] if $N >= 1:\n    launch 0(x0)");
    let [Kernel { parameters, body }] = kernels.as_slice() else { panic!("{kernels:?}") };
    let [(LoopIndex::Coordinate(0), _)] = parameters[..] else { panic!("{parameters:?}") };
    let expected = "x0 = $x0\nfor x1 in [0, $N - 1]:\n    emit A[x0, x1]";
    assert_eq!(text(body).trim_end(), expected);
    Ok(())
}

#[test]
fn equal_bodies_share_a_kernel_and_others_do_not() -> Result<()> {
    let passes = |second: &str| {
        let domain = format!("domain=[N]->{{A[t,i]:0<=t<4 and 0<=i<N;B[t,i]:0<=t<4 and {second}}}");
        mapped(&domain, "{A[t,i]->[t,0,i];B[t,i]->[t,1,i]}")
    };
    let nodes = check(&passes("0<=i<2N")?, &kernel_shape(2), -1..9, plain)?;
    let (host, kernels) = outline(nodes, "mark");
    assert_eq!(kernels.len(), 2);
    let text = text(&host);
    assert!(text.contains("launch 0") && text.contains("launch 1"), "{text}");

    let twice = mapped("domain=[N]->{A[t,i]:0<=t<9 and 0<=i<N}", "{A[t,i]->[t,i]}")?;
    let shape = kernel_shape(1).cut("{[t]:t=4}".parse()?);
    let (_, kernels) = outline(check(&twice, &shape, -1..9, plain)?, "mark");
    assert_eq!(kernels.len(), 1);
    Ok(())
}

/// A mark of the schedule holds the cells of a cut, so they are one kernel.
#[test]
fn a_mark_of_the_schedule_holds_every_cell() -> Result<()> {
    let line = mapped("domain=[N]->{A[i]:0<=i<N}", "{A[i]->[i]}")?;
    let mark = Edit::Mark { path: vec![], level: None, name: "mark".into() };
    let marked = line.edit(&[mark, tile(&[4])])?;
    let shape = Shape::default().cut(marked.whole(1)?);
    let (host, kernels) = outline(check(&marked, &shape, -1..19, plain)?, "mark");
    assert_eq!(kernels.len(), 1, "{}", text(&host));
    let inside = Loops::marked("mark", 0);
    let shape = Shape::default().cut(marked.whole(1)?).need(inside, Need::Fixed);
    assert!(marked.lower(&Set::universe(), &shape).is_err());
    Ok(())
}

#[test]
fn without_marks_the_program_stays() -> Result<()> {
    let line = mapped("domain=[N]->{A[i]:0<=i<N}", "{A[i]->[i]}")?;
    let nodes = line.lower(&Set::universe(), &Shape::default())?;
    assert_eq!(outline(nodes.clone(), "mark"), (nodes, vec![]));
    Ok(())
}

#[test]
fn facts_about_parameters_remove_loops_and_stay_as_an_assumption() -> Result<()> {
    let line = mapped("domain=[N]->{A[i]:0<=i<N}", "{A[i]->[i]}")?;
    let by_four = Form::Unroll { by: 4, aligned: false };
    let shape = Shape::default().form(Loops::all(), by_four).need(Loops::at(0), Need::Plain);
    let nodes = line.lower(&"[N]->{:N%4=0 and N>=4}".parse()?, &shape)?;
    let expected = "\
assume $N % 4 == 0 and $N >= 4
for t2 in [0, floor(($N - 4) / 4)]:
    x0 = 4 * t2
    emit A[x0]
    x0 = 4 * t2 + 1
    emit A[x0]
    x0 = 4 * t2 + 2
    emit A[x0]
    x0 = 4 * t2 + 3
    emit A[x0]";
    assert_eq!(text(&nodes).trim_end(), expected);
    let values = params(8);
    let mut machine = Machine::new(&values, &[]);
    machine.run(&nodes);
    assert_eq!((machine.calls.len(), machine.broken), (8, None));
    Ok(())
}

#[test]
fn a_fixed_parameter_becomes_its_value() -> Result<()> {
    let line = mapped("domain=[N]->{A[i]:0<=i<N}", "{A[i]->[i]}")?;
    let shape = Shape::default().need(Loops::all(), Need::Fixed);
    let nodes = line.lower(&Set::from(&params(6)), &shape)?;
    assert_eq!(text(&nodes).trim_end(), "for x0 in [0, 5]:\n    emit A[x0]");
    let equal = line.lower(&"[N]->{:N=6}".parse()?, &shape)?;
    assert_eq!(nodes, equal);
    Ok(())
}
