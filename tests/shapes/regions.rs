//! Loops of regions.
use super::{Result, check, checked, mapped, plain, text, tile};
use icosa::schedule::{Form, LoopNode, Loops, Shape};
use icosa::{Edit, Schedule, Set};

/// The number of calls in the text of the loops with whole tiles of the first `depth` levels.
fn calls(schedule: &Schedule, depth: usize) -> Result<usize> {
    let shape = Shape::default().cut(schedule.whole(depth)?);
    let nodes = schedule.lower(&Set::universe(), &shape)?;
    Ok(LoopNode::walk(&nodes).filter(|node| matches!(node, LoopNode::Call { .. })).count())
}

#[test]
fn a_cut_stays_within_its_region() -> Result<()> {
    let map = "{A[i,j,k]->[i,i+j,i+k]}";
    let cube = mapped("domain=[N]->{A[i,j,k]:0<=i,j,k<N}", map)?;
    assert!(calls(&cube.edit(&[tile(&[32, 32, 32])])?, 3)? <= 7);
    let hyper = "domain=[N]->{A[i,j,k,l]:0<=i,j,k,l<N}";
    let hyper = mapped(hyper, "{A[i,j,k,l]->[i,i+j,i+k,i+l]}")?;
    assert!(calls(&hyper.edit(&[tile(&[32, 32, 32, 32])])?, 4)? <= 9);
    Ok(())
}

#[test]
fn the_boundary_of_a_stencil_has_its_own_loops() -> Result<()> {
    let square = mapped("domain=[N]->{S[i,j]:0<=i,j<N}", "{S[i,j]->[i,j]}")?;
    let inner = "[N]->{S[i,j]:1<=i<N-1 and 1<=j<N-1}".parse()?;
    let nodes = check(&square, &Shape::default().cut(inner), -1..9, plain)?;
    assert_eq!(
        text(&nodes),
        "\
if $N >= 1:
    x0 = 0
    for x1 in [0, $N - 1]:
        emit S[x0, x1]
for x0 in [1, $N - 2]:
    x1 = 0
    emit S[x0, x1]
    for x1 in [1, $N - 2]:
        emit S[x0, x1]
    x1 = $N - 1
    emit S[x0, x1]
if $N >= 2:
    x0 = $N - 1
    for x1 in [0, $N - 1]:
        emit S[x0, x1]"
    );
    Ok(())
}

#[test]
fn index_values_read_the_loops_around_them() -> Result<()> {
    let line = mapped("domain=[N]->{A[i]:0<=i<N}", "{A[i]->[i]}")?.edit(&[tile(&[32])])?;
    let ring = |text: &str| Ok::<_, icosa::Error>(Shape::default().index("v", text.parse()?));
    let nodes = line.lower(&Set::universe(), &ring("{A[i]->[i mod 32,floor(i/32)]}")?)?;
    let text = text(&nodes);
    assert!(text.ends_with("emit A[x0] v=[x0 - 32 * t0, t0]"), "{text}");
    check(&line, &ring("{A[i]->[floor(i/4) mod 3]}")?, -1..70, |point, _| {
        let x: i64 = (&point.coordinates[0]).try_into().unwrap();
        format!("{point} {}", x / 4 % 3)
    })?;
    Ok(())
}

#[test]
fn a_region_reads_levels_that_the_first_ones_determine() -> Result<()> {
    let domain = "domain=[N]->{S[i,j]:0<=i<N and 0<=j<3}";
    let shape = Shape::default().cut("{[a,b]:b<8}".parse()?);
    let nodes = check(&mapped(domain, "{S[i,j]->[i,i+3,j]}")?, &shape, -1..12, plain)?;
    assert_eq!(nodes.len(), 2, "{}", text(&nodes));
    let shape = Shape::default().cut("[N]->{S[i,j]:N<8}".parse()?);
    let nodes = check(&mapped(domain, "{S[i,j]->[0,i,j]}")?, &shape, -1..12, plain)?;
    assert_eq!(nodes.len(), 2, "{}", text(&nodes));
    Ok(())
}

#[test]
fn a_context_with_two_cases_keeps_the_copies() -> Result<()> {
    let domain = "domain=[N]->{A[t,i]:0<=t<9 and 4<=i<=N-2 and i<=11-N;B[t,i]:0<=t<9 and 0<=i<3}";
    let schedule = mapped(domain, "{A[t,i]->[t,i,0];B[t,i]->[t,i,1]}")?;
    let shape = Shape::default().form(Loops::at(1), Form::Flat);
    let context = "[N]->{:N=5 or N=8}".parse()?;
    checked(&schedule, &context, &shape, [5, 8].into_iter(), plain)?;
    Ok(())
}

#[test]
fn strides_of_two_axes_do_not_break_tiles() -> Result<()> {
    for domain in [
        "domain=[N]->{S[i,j]:0<=i,j<N and (i+j)%2=0 and i<j;S[i,j]:0<=i,j<N and (i+j)%2=0 and i>=j}",
        "domain=[N]->{S[i,j]:0<=i,j<N and (j-N)%2=0 and i<j;S[i,j]:0<=i,j<N and (j-N)%2=0 and i>=j}",
    ] {
        let tiled = mapped(domain, "{S[i,j]->[i,j]}")?.edit(&[tile(&[4, 4])])?;
        let full = tiled.whole(2)?;
        let expected: Set = "[N]->{[a,b]:0<=4a,4b<=N-4}".parse()?;
        assert!(full.is_equal(&expected)?, "{full}");
    }
    Ok(())
}

#[test]
fn a_mark_with_two_lines_stays_a_comment() -> Result<()> {
    let line = mapped("domain=[N]->{A[i]:0<=i<N}", "{A[i]->[i]}")?;
    let mark = Edit::Mark { path: vec![], level: None, name: "a\nb".into() };
    let nodes = line.edit(&[mark])?.lower(&Set::universe(), &Shape::default())?;
    let program = icosa::schedule::rust(&nodes)?;
    assert!(program.contains(r#"// "a\nb""#), "{program}");
    Ok(())
}
