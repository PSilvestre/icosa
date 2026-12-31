//! Loops of regions.
use super::{Result, calls, check, checked, mapped, params, plain, text, tile};
use icosa::schedule::{Form, LoopNode, Loops, Need, Shape};
use icosa::{Schedule, Set};

/// The number of calls in the text of the loops with whole tiles of the first `depth` levels.
fn calls_of_whole(schedule: &Schedule, depth: usize) -> Result<usize> {
    let shape = Shape::default().cut(schedule.whole(depth)?);
    Ok(calls(&schedule.lower(&Set::universe(), &shape)?))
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
fn a_whole_tile_has_an_instance() -> Result<()> {
    let domain = "domain=[N]->{A[i]:1<=i<N and (i+N)%2=1 and i!=2}";
    let tiles = mapped(domain, "{A[i]->[i]}")?.edit(&[tile(&[4])])?;
    let whole = tiles.whole(1)?.points(&params(9), 100)?;
    let whole: Vec<_> = whole.iter().map(|tile| tile.coordinates[0].to_string()).collect();
    assert_eq!(whole, ["1"]);
    Ok(())
}

#[test]
fn whole_tiles_of_a_skewed_domain_are_one_piece() -> Result<()> {
    let domain = "domain=[N]->{A[i,j]:0<=i<=j and j<N+2 and i<N}";
    let tiles = mapped(domain, "{A[i,j]->[i+j,j]}")?.edit(&[tile(&[4, 4])])?;
    assert_eq!(tiles.whole(2)?.piece_count(), 1);
    Ok(())
}

#[test]
fn whole_tiles_of_shifted_statements_cut_their_loops() -> Result<()> {
    let domain = "domain=[N]->{A[i,j]:0<=i<N and 0<=j<N+2;B[i,j]:0<=i<=j and j<N+2 and i<N}";
    let fused = mapped(domain, "{A[i,j]->[i+j,j,0];B[i,j]->[i+j-3,j+2,1]}")?;
    let tiles = fused.edit(&[tile(&[4, 3])])?;
    let shape = Shape::default().cut(tiles.whole(2)?);
    check(&tiles, &shape, -1..14, plain)?;
    Ok(())
}

#[test]
fn a_union_of_overlapping_ranges_can_be_cut() -> Result<()> {
    let ranges: Vec<_> = (0..5).map(|k| format!("S[i]:{}<=i<=N+{}", 7 * k, 7 * k)).collect();
    let symbolic: Vec<_> = (0..5).map(|k| format!("S[i]:{k}M+{k}<=i<=N+{k}M")).collect();
    let build = |ranges: Vec<String>| -> Result<_> {
        let domain = format!("domain=[N,M]->{{{}}}", ranges.join(";"));
        let tiles = mapped(&domain, "{S[i]->[i]}")?.edit(&[tile(&[8])])?;
        let shape = Shape::default().cut(tiles.whole(1)?);
        Ok((tiles, shape))
    };
    let (tiles, shape) = build(symbolic)?;
    tiles.lower(&Set::universe(), &shape)?;
    let (tiles, shape) = build(ranges)?;
    check(&tiles, &shape, -1..30, plain)?;
    Ok(())
}

#[test]
fn whole_tiles_ignore_the_pieces_of_a_schedule() -> Result<()> {
    for map in [
        "{S[i]->[floor(i/4),0,i]:i%2=0;S[i]->[floor(i/4),1,i]:i%2=1}",
        "{S[i]->[floor(i/4),0,i]:i<6;S[i]->[floor(i/4),0,i]:i>=6}",
    ] {
        let whole = mapped("domain=[N]->{S[i]:0<=i<N}", map)?.whole(1)?;
        let expected: Set = "[N]->{[a]:0<=4a<=N-4}".parse()?;
        assert!(whole.is_equal(&expected)?, "{whole}");
    }
    // Each piece writes the tile as another floor, which only its own remainders have.
    let domain = "domain=[N]->{S[i,j]:0<=i<N and 0<=j<=i}";
    let tile = "[floor(i/2)+floor((j-i)/4),floor(i/2),i,j]";
    let one = mapped(domain, &format!("{{S[i,j]->{tile}}}"))?.whole(2)?;
    let pieces = format!("{{S[i,j]->{tile}:i%2=0;S[i,j]->{tile}:i%2=1}}");
    assert!(mapped(domain, &pieces)?.whole(2)?.is_equal(&one)?);
    // Two of three remainders share no stride, but their piece says nothing about the third.
    let domain = "domain=[N]->{S[i,j]:0<i<=N and 1-i<=j<N-i and (i-j)%3=0}";
    let map = "{S[i,j]->[floor(i/2),floor((j-i)/4),i,j]:(i+j)%3=0 or (i+j)%3=1;S[i,j]->[floor(i/2),j-i,i,j]:(i+j)%3=2}";
    let whole = mapped(domain, map)?.whole(2)?;
    assert!("[N]->{[3,-2]:N=8}".parse::<Set>()?.is_subset(&whole)?, "{whole}");
    Ok(())
}

#[test]
fn whole_tiles_of_two_levels_are_one_piece() -> Result<()> {
    let line = mapped("domain=[N]->{S[i]:0<=i<N}", "{S[i]->[i]}")?;
    let whole = line.edit(&[tile(&[4]), tile(&[4])])?.whole(1)?;
    assert_eq!(whole.piece_count(), 1);
    assert!(whole.is_equal(&"[N]->{[a]:0<=16a<=N-16}".parse()?)?, "{whole}");
    Ok(())
}

#[test]
fn a_cut_is_not_between_pieces_that_touch() -> Result<()> {
    let line = mapped("domain=[N]->{S[i]:0<=i<N}", "{S[i]->[i]}")?;
    let region = |text: &str| Ok::<_, icosa::Error>(Shape::default().cut(text.parse()?));
    let one = line.lower(&Set::universe(), &region("{[a]:4<=a<12}")?)?;
    let two = line.lower(&Set::universe(), &region("{[a]:4<=a<7;[a]:7<=a<12}")?)?;
    assert_eq!(text(&two), text(&one));
    Ok(())
}
