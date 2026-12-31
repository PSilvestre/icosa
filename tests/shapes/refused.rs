//! Shapes that `lower` refuses, each with the reason.
use super::{Result, mapped, tile};
use icosa::schedule::{Form, Loops, Need, Shape};
use icosa::{Schedule, Set};

/// Check that `lower` fails and that the text of the error has every part.
fn refuses(schedule: &Schedule, context: &str, shape: &Shape, parts: &[&str]) -> Result<()> {
    let context: Set = if context.is_empty() { Set::universe() } else { context.parse()? };
    let error = schedule.lower(&context, shape).expect_err(parts[0]).to_string();
    assert!(parts.iter().all(|part| error.contains(part)), "{error}");
    Ok(())
}

fn line() -> icosa::Result<Schedule> {
    mapped("domain=[N]->{A[i]:0<=i<N}", "{A[i]->[i]}")
}

#[test]
fn requests_that_select_nothing_are_errors() -> Result<()> {
    let line = line()?;
    let shape = Shape::default;
    refuses(&line, "", &shape().form(Loops::at(3), Form::Whole), &["no level", "level 3"])?;
    refuses(&line, "", &shape().form(Loops::marked("x", 0), Form::Whole), &["mark", "x"])?;
    refuses(&line, "", &shape().cut("{T[i]}".parse()?), &["unknown statement T"])?;
    refuses(&line, "", &shape().cut("{A[i,j]}".parse()?), &["region"])?;
    refuses(&line, "", &shape().cut("{[i]:i<0}".parse()?), &["region"])?;
    let within = Loops::at(0).within("{[i]:i<4}".parse()?);
    refuses(&line, "", &shape().form(within, Form::Flat), &["selects none", "level 0"])?;
    let order = mapped("domain=[N]->{A[i]:0<=i<N}", "{A[i]->[3,i]}")?;
    let unroll = Form::Unroll { by: 2, aligned: false };
    refuses(&order, "", &shape().form(Loops::at(0), unroll), &["nothing to copy"])?;
    Ok(())
}

#[test]
fn a_region_that_is_empty_for_some_sizes_is_no_error() -> Result<()> {
    let tiles = line()?.edit(&[tile(&[8])])?;
    let full = tiles.whole(1)?;
    let inner = Loops::at(1).within(full.clone());
    let shape = Shape::default().cut(full).need(inner, Need::Fixed);
    tiles.lower(&"[N]->{:0<N<8}".parse()?, &shape)?;
    Ok(())
}

#[test]
fn a_need_fails_with_an_example() -> Result<()> {
    let need = |need| Shape::default().need(Loops::at(0), need);
    refuses(&line()?, "", &need(Need::Fixed), &["no fixed count", "N = 1"])?;
    let holes = mapped("domain=[N]->{A[i]:0<=i<N and i!=9}", "{A[i]->[i]}")?;
    refuses(&holes, "", &need(Need::Plain), &["x0 = 9"])?;
    Ok(())
}

#[test]
fn a_loop_without_a_constant_bound_has_no_flat_form() -> Result<()> {
    let shape = Shape::default().form(Loops::at(0), Form::Flat);
    refuses(&line()?, "", &shape, &["no constant bounds", "$N - 1"])
}

#[test]
fn an_index_has_one_value_for_each_call() -> Result<()> {
    let index = |text: &str| Ok::<_, icosa::Error>(Shape::default().index("v", text.parse()?));
    refuses(&line()?, "", &index("{A[i]->[j]:0<=j<2}")?, &["several values", "A["])?;
    refuses(&line()?, "", &index("{A[i]->[i]:i>2}")?, &["no value", "A["])?;
    refuses(&line()?, "", &index("{x[i]->[i]}")?, &["no statement or mark", "x"])?;
    line()?.lower(&Set::universe(), &index("{A[i]->[i]:i>=0}")?)?;
    Ok(())
}

#[test]
fn marks_and_statements_have_different_names() -> Result<()> {
    let shape = Shape::default().form(Loops::at(0), Form::Mark("A".into()));
    refuses(&line()?, "", &shape, &["A"])
}

#[test]
fn facts_that_never_hold_are_an_error() -> Result<()> {
    refuses(&line()?, "[N]->{:N<0 and N>0}", &Shape::default(), &["context"])
}

#[test]
fn too_many_copies_stop_with_a_limit() -> Result<()> {
    let shape = Shape::default().form(Loops::at(0), Form::Unroll { by: 5000, aligned: false });
    let error = line()?.lower(&Set::universe(), &shape).expect_err("too large");
    assert!(matches!(error, icosa::Error::Limit(_)), "{error}");
    Ok(())
}
