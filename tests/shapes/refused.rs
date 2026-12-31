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
    refuses(
        &line,
        "",
        &shape().form(Loops::marked("x", 0), Form::Whole),
        &["no level for", "mark x"],
    )?;
    refuses(&line, "", &shape().cut("{T[i]}".parse()?), &["unknown statement T"])?;
    refuses(&line, "", &shape().cut("{A[i,j]}".parse()?), &["A has 1 coordinates, not 2"])?;
    refuses(&line, "", &shape().cut("{[i,j]}".parse()?), &["1 levels", "not 2"])?;
    refuses(
        &line,
        "",
        &shape().cut("{[i]:i<0}".parse()?),
        &["no instance has levels in the region"],
    )?;
    let within = Loops::at(0).within("{[i]:i<4}".parse()?);
    refuses(&line, "", &shape().form(within, Form::Flat), &["none", "level 0", "Cut the"])?;
    let even: Set = "{[i]:i%2=0}".parse()?;
    let even = shape().cut(even.clone()).form(Loops::at(0).within(even), Form::Flat);
    refuses(&line, "", &even, &["none", "intervals of a level, not remainders"])?;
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

/// Two statements in tiles of four, of which one can miss a point.
fn holes() -> icosa::Result<Schedule> {
    let domain = "domain=[N,M]->{S[i]:0<=i<N;T[i]:0<=i<N and i!=M}";
    mapped(domain, "{S[i]->[i,0];T[i]->[i,1]}")?.edit(&[tile(&[4])])
}

#[test]
fn a_need_holds_inside_a_single_block() -> Result<()> {
    let unroll = |need| -> icosa::Result<Shape> {
        let full: Set = "[N]->{[a]:0<=4a<=N-4}".parse()?;
        let inner = Loops::at(1).within(full.clone());
        let shape =
            Shape::default().cut(full).form(inner.clone(), Form::Unroll { by: 4, aligned: false });
        Ok(shape.need(inner, need))
    };
    let holes = holes()?;
    refuses(&holes, "", &unroll(Need::Plain)?, &["not plain", "M ="])?;
    holes.lower(&Set::universe(), &unroll(Need::Fixed)?)?;
    let triangle = mapped("domain=[N]->{S[i,j]:0<=i<N and 0<=j<=i}", "{S[i,j]->[i,j]}")?;
    let triangle = triangle.edit(&[tile(&[4])])?;
    triangle.lower(&Set::universe(), &unroll(Need::Fixed)?)?;
    Ok(())
}

#[test]
fn a_fixed_count_includes_copies_and_single_values() -> Result<()> {
    let few = mapped("domain=[N]->{A[i]:0<=i<N and i<4}", "{A[i]->[i]}")?;
    let flat = Shape::default().form(Loops::at(0), Form::Flat).need(Loops::at(0), Need::Fixed);
    refuses(&few, "", &flat, &["no fixed count", "N = "])?;
    few.lower(&"[N]->{:N>=4}".parse()?, &flat)?;
    let single = Shape::default().need(Loops::at(2), Need::Fixed);
    refuses(&holes()?, "", &single, &["no fixed count", "level 2"])?;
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
    refuses(&line()?, "", &index("{x[i]->[i]}")?, &["no statement or mark has the name x"])?;
    let twice = index("{A[i]->[i]}")?.index("v", "{A[i]->[0]}".parse()?);
    refuses(&line()?, "", &twice, &["two relations give the index v"])?;
    line()?.lower(&Set::universe(), &index("{A[i]->[i]:i>=0}")?)?;
    Ok(())
}

#[test]
fn marks_and_statements_have_different_names() -> Result<()> {
    let shape = Shape::default().form(Loops::at(0), Form::Mark("A".into()));
    refuses(&line()?, "", &shape, &["mark A has the name of a statement"])
}

#[test]
fn facts_that_never_hold_are_an_error() -> Result<()> {
    refuses(
        &line()?,
        "[N]->{:N<0 and N>0}",
        &Shape::default(),
        &["no parameters satisfy the context"],
    )
}

#[test]
fn too_many_copies_stop_with_a_limit() -> Result<()> {
    let shape = Shape::default().form(Loops::at(0), Form::Unroll { by: 50_000, aligned: false });
    let error = line()?.lower(&Set::universe(), &shape).expect_err("too large");
    assert!(matches!(error, icosa::Error::Limit(_)), "{error}");
    assert!(error.to_string().contains("copy or separate fewer loops"), "{error}");
    Ok(())
}

#[test]
fn a_block_of_copies_without_calls_also_counts() -> Result<()> {
    let sparse = mapped("domain=[N]->{S[i]:0<=i<N and i%1000<2}", "{S[i]->[i]}")?;
    let shape = Shape::default().form(Loops::at(0), Form::Unroll { by: 1 << 30, aligned: false });
    let error = sparse.lower(&Set::universe(), &shape).expect_err("too large");
    assert!(matches!(error, icosa::Error::Limit(_)), "{error}");
    Ok(())
}
