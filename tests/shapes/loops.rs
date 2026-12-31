//! Properties of loops without a region.
use super::{Result, calls, check, checked, mapped, plain, text, tile};
use icosa::schedule::{Form, LoopNode, Loops, Need, Shape, outline};
use icosa::{Edit, Set};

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
fn a_mark_with_two_lines_stays_a_comment() -> Result<()> {
    let line = mapped("domain=[N]->{A[i]:0<=i<N}", "{A[i]->[i]}")?;
    let mark = Edit::Mark { path: vec![], level: None, name: "a\nb".into() };
    let nodes = line.edit(&[mark])?.lower(&Set::universe(), &Shape::default())?;
    let program = icosa::schedule::rust(&nodes)?;
    assert!(program.contains(r#"// "a\nb""#), "{program}");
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

#[test]
fn ranges_that_touch_are_one_loop() -> Result<()> {
    let one = |nodes: &[LoopNode]| nodes.iter().flat_map(ranges).all(|ranges| ranges == 1);
    let fused = mapped(
        "domain = [N] -> { A[i] : 0 <= i < N; B[i] : 0 <= i < N }",
        "{ A[i] -> [i, 0]; B[i] -> [i + 1, 1] }",
    )?;
    let whole = Shape::default().form(Loops::all(), Form::Whole);
    assert!(one(&fused.lower(&Set::universe(), &whole)?));
    let lu = mapped(
        "domain = [N] -> { A[k, i] : 0 <= k < i < N; B[k, i, j] : 0 <= k < i < N and k < j < N }",
        "{ A[k, i] -> [floor(k/4), floor(i/4), floor(k/4), k, i, k, 0];
           B[k, i, j] -> [floor(k/4), floor(i/4), floor(j/4), k, i, j, 1] }",
    )?;
    assert!(one(&lu.lower(&Set::universe(), &Shape::default())?));
    let halves = mapped(
        "domain = { A[i] : 0 <= i < 4; B[i] : 4 <= i < 8 }",
        "{ A[i] -> [i]; B[i] -> [i] }",
    )?;
    let nodes = halves.lower(&Set::universe(), &whole.need(Loops::at(0), Need::Fixed))?;
    assert!(matches!(&nodes[..], [LoopNode::Scan { count: Some(count), .. }] if *count == 8));
    Ok(())
}

/// The number of ranges of each scan in `node`.
fn ranges(node: &LoopNode) -> Vec<usize> {
    LoopNode::walk(std::slice::from_ref(node))
        .filter_map(|node| match node {
            LoopNode::Scan { ranges, .. } => Some(ranges.len()),
            _ => None,
        })
        .collect()
}

#[test]
fn a_thread_has_one_iteration_of_each_block() -> Result<()> {
    let threads = mapped(
        "domain = [N, t] -> { S[i] : 0 <= i < N and i % 16 = t }",
        "{ S[i] -> [floor(i / 16), i] }",
    )?;
    let nodes = threads.lower(&"[N, t] -> { : 0 <= t < 16 }".parse()?, &Shape::default())?;
    let scans = LoopNode::walk(&nodes).filter(|node| matches!(node, LoopNode::Scan { .. }));
    assert_eq!(scans.count(), 1);
    Ok(())
}

#[test]
fn equal_facts_give_equal_answers_for_an_empty_domain() -> Result<()> {
    let line = mapped("domain = [N] -> { S[i] : 0 <= i < N }", "{ S[i] -> [i] }")?;
    let shape = Shape::default().form(Loops::at(0), Form::Unroll { by: 4, aligned: false });
    for facts in ["[N] -> { : N = 0 }", "[N] -> { : N <= 0 }", "[N] -> { : N = 0 or N = -1 }"] {
        assert!(
            LoopNode::walk(&line.lower(&facts.parse()?, &shape)?)
                .all(|node| { matches!(node, LoopNode::Assume { .. }) })
        );
    }
    Ok(())
}

#[test]
fn separated_loops_unroll() -> Result<()> {
    let domain = "domain=[N]->{A[i]:0<=i<N;B[i]:4<=i<N-3}";
    let pair = mapped(domain, "{A[i]->[i,0];B[i]->[i,1]}")?;
    let shape = Shape::default()
        .form(Loops::at(0), Form::Separate)
        .form(Loops::at(0), Form::Unroll { by: 2, aligned: false });
    check(&pair, &shape, -1..45, plain)?;
    Ok(())
}

#[test]
fn one_relation_gives_a_slot_and_a_block() -> Result<()> {
    let line = mapped("domain=[N]->{S[i]:0<=i<N}", "{S[i]->[i]}")?;
    let shape = Shape::default().index("slot", "{S[i]->[i%4,floor(i/4)%3,floor(i/12)%2]}".parse()?);
    check(&line, &shape, -1..60, |point, _| {
        let i = &point.coordinates[0];
        format!("{point} {},{},{}", i % 4, i / 4 % 3, i / 12 % 2)
    })?;
    Ok(())
}

#[test]
fn an_inner_loop_that_runs_once_is_a_binding() -> Result<()> {
    let plane = mapped("domain=[N]->{S[j,i]:0<=i<N and 0<=j<9}", "{S[j,i]->[j,i]}")?;
    let nodes = plane.lower(&"[N]->{:N<=1}".parse()?, &Shape::default())?;
    let scans = LoopNode::walk(&nodes).filter(|node| matches!(node, LoopNode::Scan { .. }));
    assert_eq!(scans.count(), 1);
    Ok(())
}

#[test]
fn every_case_of_the_context_removes_a_bound() -> Result<()> {
    let line = mapped("domain=[N]->{S[i]:0<=i<N}", "{S[i]->[i]}")?;
    let tiles = line.edit(&[tile(&[16])])?;
    let facts = "[N]->{:N%16=0 and (0<N<100 or N>200)}".parse()?;
    let nodes = tiles.lower(&facts, &Shape::default())?;
    let inner = LoopNode::walk(&nodes).find_map(|node| match node {
        LoopNode::Scan { level: 1, ranges, .. } => Some(ranges[0].upper.len()),
        _ => None,
    });
    assert_eq!(inner, Some(1));
    Ok(())
}

#[test]
fn a_need_or_a_mark_leaves_the_loops_as_they_are() -> Result<()> {
    let line = mapped("domain={S[i]:0<=i<4;S[i]:4<=i<8}", "{S[i]->[i]}")?;
    let every = || Loops::at(0);
    let lower = |shape: &Shape| line.lower(&Set::universe(), shape);
    let usual = lower(&Shape::default())?;
    assert_eq!(usual.len(), 1);
    assert_eq!(text(&lower(&Shape::default().need(every(), Need::Plain))?), text(&usual));
    let marked = lower(&Shape::default().form(every(), Form::Mark("mark".into())))?;
    assert_eq!(text(marked[0].body()), text(&usual));
    // Eight iterations are two blocks of four without a rest.
    let blocks = lower(&Shape::default().form(every(), Form::Unroll { by: 4, aligned: false }))?;
    assert_eq!((blocks.len(), calls(&blocks)), (1, 4));
    Ok(())
}

#[test]
fn a_loop_can_have_thousands_of_copies() -> Result<()> {
    let line = mapped("domain={S[i]:0<=i<4000}", "{S[i]->[i]}")?;
    let copies = Shape::default().form(Loops::at(0), Form::Flat);
    assert_eq!(calls(&line.lower(&Set::universe(), &copies)?), 4000);
    Ok(())
}

#[test]
fn a_condition_has_no_alternative_that_another_one_covers() -> Result<()> {
    let two = mapped("domain=[N]->{S[i]:0<=i<10 and i<N;S[i]:6<=i<20 and i<2N}", "{S[i]->[i]}")?;
    let shape = Shape::default().form(Loops::all(), Form::Mark("mark".into()));
    for node in LoopNode::walk(&two.lower(&Set::universe(), &shape)?) {
        if let LoopNode::If { any, .. } = node {
            assert_eq!(any.len(), 1, "{node}");
        }
    }
    Ok(())
}

#[test]
fn sums_of_floors_do_not_multiply_the_bounds() -> Result<()> {
    let domain = "domain=[N]->{A[i,j]:-3<=i and 2i<=N-2 and 0<=j<5 and floor((i+N)/3)%2=1}";
    let map = "{A[i,j]->[floor((-i-j)/4)+floor((j%3)/2),floor((-i-j)/4),i,j]}";
    for node in LoopNode::walk(&mapped(domain, map)?.lower(&Set::universe(), &Shape::default())?) {
        if let LoopNode::Scan { ranges, .. } = node {
            assert!(ranges.iter().all(|range| range.lower.len() + range.upper.len() < 12));
        }
    }
    Ok(())
}

#[test]
fn a_fixed_count_leaves_a_loop_that_runs_once_as_a_value() -> Result<()> {
    let sparse = mapped("domain=[N]->{S[i,k]:0<=i<N and 4k<=i+3 and i<=4k}", "{S[i,k]->[i,k]}")?;
    let shape = Shape::default().need(Loops::at(1), Need::Fixed);
    let usual = sparse.lower(&Set::universe(), &Shape::default())?;
    assert_eq!(text(&sparse.lower(&Set::universe(), &shape)?), text(&usual));
    Ok(())
}

#[test]
fn a_mark_is_around_levels_and_not_around_the_search_of_a_coordinate() -> Result<()> {
    let sum = mapped("domain=[N]->{S[i,j]:0<=i<5 and 0<=j<N}", "{S[i,j]->[3i+5j]}")?;
    let shape = Shape::default().form(Loops::all(), Form::Mark("mark".into()));
    let nodes = sum.lower(&Set::universe(), &shape)?;
    let marks = LoopNode::walk(&nodes).filter(|node| matches!(node, LoopNode::Mark { .. }));
    assert_eq!(marks.count(), 1);
    Ok(())
}

#[test]
fn a_mark_can_read_a_level_that_a_later_one_repeats() -> Result<()> {
    let line = mapped("domain=[N]->{S[i]:0<=i<N}", "{S[i]->[i,i%4,i]}")?;
    let shape = Shape::default()
        .form(Loops::at(2), Form::Mark("mark".into()))
        .index("v", "{mark[a,b]->[a+b]}".parse()?);
    check(&line, &shape, -1..12, plain)?;
    Ok(())
}
