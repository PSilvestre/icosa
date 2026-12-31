//! Loops of regions.
use super::{Result, check, checked, mapped, params, plain, text, tile};
use icosa::schedule::{Form, LoopNode, Loops, Need, Shape, outline};
use icosa::{Edit, Schedule, Set};

/// The number of calls in the text of the loops with whole tiles of the first `depth` levels.
fn calls_of_whole(schedule: &Schedule, depth: usize) -> Result<usize> {
    let shape = Shape::default().cut(schedule.whole(depth)?);
    Ok(calls(&schedule.lower(&Set::universe(), &shape)?))
}

fn calls(nodes: &[LoopNode]) -> usize {
    LoopNode::walk(nodes).filter(|node| matches!(node, LoopNode::Call { .. })).count()
}

#[test]
fn a_cut_stays_within_its_region() -> Result<()> {
    let map = "{A[i,j,k]->[i,i+j,i+k]}";
    let cube = mapped("domain=[N]->{A[i,j,k]:0<=i,j,k<N}", map)?;
    assert!(calls_of_whole(&cube.edit(&[tile(&[32, 32, 32])])?, 3)? <= 7);
    let hyper = "domain=[N]->{A[i,j,k,l]:0<=i,j,k,l<N}";
    let hyper = mapped(hyper, "{A[i,j,k,l]->[i,i+j,i+k,i+l]}")?;
    assert!(calls_of_whole(&hyper.edit(&[tile(&[32, 32, 32, 32])])?, 4)? <= 9);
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

#[test]
fn a_wavefront_of_tiles_has_no_test_inside() -> Result<()> {
    let map = "{S[i,j]->[floor(i/8)+floor(j/8),floor(i/8),i,j]}";
    let wave = mapped("domain=[N]->{S[i,j]:0<=i,j<N}", map)?;
    let full = wave.whole(2)?;
    let mut shape = Shape::default().cut(full.clone());
    for level in [2, 3] {
        let inner = Loops::at(level).within(full.clone());
        shape = shape.need(inner.clone(), Need::Fixed).need(inner, Need::Plain);
    }
    let nodes = check(&wave, &shape, [0, 1, 7, 8, 9, 17, 24].into_iter(), plain)?;
    let is_test = |node: &LoopNode| matches!(node, LoopNode::If { .. });
    let blocks = LoopNode::walk(&nodes).filter(|n| matches!(n, LoopNode::Scan { level: 2, .. }));
    assert!(!blocks.flat_map(LoopNode::body).any(is_test), "{}", text(&nodes));
    Ok(())
}

#[test]
fn a_union_of_ranges_keeps_the_cases_of_the_context() -> Result<()> {
    let domain = "domain=[N]->{S[i,j]:0<=i<N and N<=2j<=N+4;S[i,j]:N+2<=i<=N+3 and N<=2j<=N+4}";
    let schedule = mapped(domain, "{S[i,j]->[i,j]}")?;
    let context: Set = "[N]->{:N=4 or N=8}".parse()?;
    let shape = Shape::default().cut("{[a,b]:b<2}".parse()?).index("v", "{S[i,j]->[j]}".parse()?);
    let nodes = checked(&schedule, &context, &shape, [4, 8].into_iter(), |point, _| {
        format!("{point} {}", point.coordinates[1])
    })?;
    assert_eq!(calls(&nodes), 1, "{}", text(&nodes));
    Ok(())
}

#[test]
fn ranges_with_one_length_have_a_fixed_count() -> Result<()> {
    let domain = "domain=[N]->{A[i,j]:0<=i<N and 0<=j<=2;A[i,j]:N+3<=i<=N+5 and 0<=j<=2}";
    let shape = Shape::default().need(Loops::at(1), Need::Fixed);
    check(&mapped(domain, "{A[i,j]->[i,j]}")?, &shape, -1..9, plain)?;
    Ok(())
}

#[test]
fn a_mark_needs_a_value_only_where_it_runs() -> Result<()> {
    let schedule = mapped("domain=[N]->{A[i]:0<=i<N}", "{A[i]->[i]}")?;
    let shape = Shape::default()
        .form(Loops::at(0), Form::Mark("pass".into()))
        .index("size", "[N]->{pass[]->[N]:N>=1}".parse()?);
    for context in ["{:}", "[N]->{:N=0 or N>=5}"] {
        let context: Set = context.parse()?;
        let nodes = schedule.lower(&context, &shape)?;
        assert!(text(&nodes).contains("mark pass size=[$N]"), "{}", text(&nodes));
    }
    Ok(())
}

#[test]
fn a_mark_decides_the_tests_inside() -> Result<()> {
    let domain = "domain=[N]->{A[i]:0<=i<N;B[i]:0<=i<N}";
    let schedule = mapped(domain, "{A[i]->[i,0];B[i]->[i+3,1]}")?;
    let shape = Shape::default()
        .form(Loops::at(1), Form::Mark("pass".into()))
        .need(Loops::at(1), Need::Plain);
    let nodes = check(&schedule, &shape, -1..9, plain)?;
    let (_, kernels) = outline(nodes, "pass");
    assert_eq!(kernels.len(), 2);
    for kernel in kernels {
        let is_test = |node: &LoopNode| matches!(node, LoopNode::If { .. });
        assert!(!LoopNode::walk(&kernel.body).any(is_test), "{}", text(&kernel.body));
    }
    Ok(())
}

#[test]
fn a_whole_tile_has_an_instance() -> Result<()> {
    let domain = "domain=[N]->{A[i]:1<=i<N and (i+N)%2=1 and i!=2}";
    let tiles = mapped(domain, "{A[i]->[i]}")?.edit(&[tile(&[4])])?;
    let whole = tiles.whole(1)?.points(&params(9), 100)?;
    let whole: Vec<_> = whole.iter().map(|tile| tile.coordinates[0].to_string()).collect();
    assert_eq!(whole, ["1"]);
    Ok(())
}

#[test]
fn copies_have_index_values_without_their_index() -> Result<()> {
    let square = mapped("domain=[N]->{S[i,j]:0<=i,j<N}", "{S[i,j]->[i,j]}")?;
    let shape = Shape::default()
        .form(Loops::at(0), Form::Unroll { by: 4, aligned: true })
        .index("slot", "{S[i,j]->[4j+(i mod 4)]}".parse()?);
    let nodes = checked(&square, &Set::universe(), &shape, -1..9, |point, _| {
        let x = |k: usize| i64::try_from(&point.coordinates[k]).unwrap();
        format!("{point} {}", 4 * x(1) + x(0).rem_euclid(4))
    })?;
    assert!(text(&nodes).contains("slot=[4 * x1 + 3]"), "{}", text(&nodes));
    Ok(())
}

/// Blocks of 16 on a grid of 4 x 4 processors.
#[test]
fn a_processor_visits_only_its_own_blocks() -> Result<()> {
    let own = "0<=i,j<N and floor(i/16) mod 4 = p and floor(j/16) mod 4 = q";
    let map = "{A[i,j]->[floor(i/16),floor(j/16),i,j]}";
    let blocks = mapped(&format!("domain=[N,p,q]->{{A[i,j]:{own}}}"), map)?;
    let full = blocks.whole(2)?;
    let point = |level| Loops::at(level).within(full.clone());
    let shape = Shape::default().cut(full.clone()).need(point(2), Need::Fixed);
    let shape = shape.need(point(3), Need::Fixed).need(point(2), Need::Plain);
    let nodes = blocks.lower(&"[p,q]->{:0<=p,q<4}".parse()?, &shape)?;
    let strides = LoopNode::walk(&nodes).filter_map(|node| match node {
        LoopNode::Scan { level: 0 | 1, ranges, .. } => Some(ranges[0].step.to_string()),
        _ => None,
    });
    assert!(strides.into_iter().all(|step| step == "4"), "{}", text(&nodes));
    Ok(())
}
