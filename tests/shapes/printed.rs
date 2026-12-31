//! The text of the loops for one request at a time.
use super::{Result, check, mapped, plain, text, tile};
use icosa::Edit;
use icosa::schedule::{Form, Loops, Need, Shape};

#[test]
fn a_block_loop_has_a_loop_for_the_rest() -> Result<()> {
    let schedule = mapped("domain=[N]->{A[i]:0<=i<N}", "{A[i]->[i]}")?;
    let shape = Shape::default().form(Loops::all(), Form::Unroll { by: 4, aligned: false });
    let nodes = check(&schedule, &shape, -1..45, plain)?;
    assert_eq!(
        text(&nodes).trim_end(),
        "\
t1 = floor(($N - 4) / 4)
for t2 in [0, floor(($N - 4) / 4)]:
    x0 = 4 * t2
    emit A[x0]
    x0 = 4 * t2 + 1
    emit A[x0]
    x0 = 4 * t2 + 2
    emit A[x0]
    x0 = 4 * t2 + 3
    emit A[x0]
for x0 in [max(0, 4 * t1 + 4), $N - 1]:
    emit A[x0]"
    );
    Ok(())
}

#[test]
fn copies_of_even_values_count_in_steps() -> Result<()> {
    let schedule = mapped("domain=[N]->{A[i]:0<=i<N and i%2=0}", "{A[i]->[i]}")?;
    let shape = Shape::default().form(Loops::all(), Form::Unroll { by: 2, aligned: false });
    let nodes = check(&schedule, &shape, -1..45, plain)?;
    assert_eq!(
        text(&nodes).trim_end(),
        "\
t1 = floor(($N - 3) / 4)
for t2 in [0, floor(($N - 3) / 4)]:
    x0 = 4 * t2
    emit A[x0]
    x0 = 4 * t2 + 2
    emit A[x0]
for x0 in [max(0, 4 * t1 + 4), $N - 1] where x0 ≡ 0 (mod 2):
    emit A[x0]"
    );
    Ok(())
}

#[test]
fn aligned_copies_have_constant_slots() -> Result<()> {
    let schedule = mapped("domain=[N]->{A[i]:0<=i<N}", "{A[i]->[i]}")?;
    let shape = Shape::default()
        .form(Loops::all(), Form::Unroll { by: 3, aligned: true })
        .index("ring", "{A[t]->[t mod 3]}".parse()?);
    let nodes = check(&schedule, &shape, -1..45, |p, _| format!("{p} {}", &p.coordinates[0] % 3))?;
    assert_eq!(
        text(&nodes).trim_end(),
        "\
t1 = floor(($N - 3) / 3)
for t2 in [0, floor(($N - 3) / 3)]:
    x0 = 3 * t2
    emit A[x0] ring=[0]
    x0 = 3 * t2 + 1
    emit A[x0] ring=[1]
    x0 = 3 * t2 + 2
    emit A[x0] ring=[2]
for x0 in [max(0, 3 * t1 + 3), $N - 1]:
    q0 = floor((-x0 + 2) / 3)
    emit A[x0] ring=[x0 + 3 * q0]"
    );
    Ok(())
}

#[test]
fn steps_of_two_and_three_unroll_by_six() -> Result<()> {
    let schedule = mapped(
        "domain=[N]->{A[i]:0<=i<N and i%2=0;B[i]:0<=i<N and i%3=0}",
        "{A[i]->[i,0];B[i]->[i,1]}",
    )?;
    let shape = Shape::default().form(Loops::at(0), Form::Unroll { by: 6, aligned: true });
    let nodes = check(&schedule, &shape, -1..45, plain)?;
    assert_eq!(text(&nodes).trim_end(), "\
t2 = floor(($N - 6) / 6)
for t3 in [0, floor(($N - 6) / 6)]:
    x0 = 6 * t3
    emit A[x0]
    emit B[x0]
    x0 = 6 * t3 + 2
    emit A[x0]
    x0 = 6 * t3 + 3
    emit B[x0]
    x0 = 6 * t3 + 4
    emit A[x0]
for x0 in [max(0, 6 * t2 + 6), $N - 1] where x0 ≡ 0 (mod 2) ∪ [max(0, 6 * t2 + 6), $N - 1] where x0 ≡ 0 (mod 3):
    if x0 % 2 == 0:
        emit A[x0]
    if x0 % 3 == 0:
        emit B[x0]");
    Ok(())
}

#[test]
fn separate_starts_and_stops_statements() -> Result<()> {
    let schedule = mapped("domain=[N]->{A[i]:0<=i<N;B[i]:4<=i<N-3}", "{A[i]->[i,0];B[i]->[i,1]}")?;
    let shape = Shape::default().form(Loops::at(0), Form::Separate);
    let nodes = check(&schedule, &shape, -1..45, plain)?;
    assert_eq!(
        text(&nodes).trim_end(),
        "\
for x0 in [0, min($N - 1, 3)]:
    emit A[x0]
for x0 in [4, $N - 4]:
    emit A[x0]
    emit B[x0]
for x0 in [max(4, $N - 3), $N - 1]:
    emit A[x0]"
    );
    Ok(())
}

#[test]
fn separated_loops_unroll() -> Result<()> {
    let schedule = mapped("domain=[N]->{A[i]:0<=i<N;B[i]:4<=i<N-3}", "{A[i]->[i,0];B[i]->[i,1]}")?;
    let shape = Shape::default()
        .form(Loops::at(0), Form::Separate)
        .form(Loops::at(0), Form::Unroll { by: 2, aligned: false });
    let nodes = check(&schedule, &shape, -1..45, plain)?;
    assert_eq!(
        text(&nodes).trim_end(),
        "\
t2 = floor(($N - 2) / 2)
for t3 in [0, min(floor(($N - 2) / 2), 1)]:
    x0 = 2 * t3
    emit A[x0]
    x0 = 2 * t3 + 1
    emit A[x0]
for x0 in [max(0, 2 * t2 + 2), min($N - 1, 3)]:
    emit A[x0]
t2 = floor(($N - 9) / 2)
for t3 in [0, floor(($N - 9) / 2)]:
    x0 = 2 * t3 + 4
    emit A[x0]
    emit B[x0]
    x0 = 2 * t3 + 5
    emit A[x0]
    emit B[x0]
for x0 in [max(4, 2 * t2 + 6), $N - 4]:
    emit A[x0]
    emit B[x0]
t2 = floor(($N - 2) / 2)
for x0 in [max(4, $N - 3), 2 * t2 - 1]:
    emit A[x0]
for t3 in [max(2, ceil(($N - 3) / 2)), floor(($N - 2) / 2)]:
    x0 = 2 * t3
    emit A[x0]
    x0 = 2 * t3 + 1
    emit A[x0]
for x0 in [max(4, 2 * t2 + 2), $N - 1]:
    emit A[x0]"
    );
    Ok(())
}

#[test]
fn a_region_with_a_hole_gives_a_loop_for_the_hole() -> Result<()> {
    let schedule = mapped("domain=[N]->{A[i]:0<=i<N}", "{A[i]->[i]}")?;
    let shape = Shape::default().cut("{[i]:0<=i<4;[i]:8<=i<12}".parse()?);
    let nodes = check(&schedule, &shape, -1..45, plain)?;
    assert_eq!(
        text(&nodes).trim_end(),
        "\
for x0 in [0, min($N - 1, 3)]:
    emit A[x0]
for x0 in [4, min($N - 1, 7)]:
    emit A[x0]
for x0 in [8, min($N - 1, 11)]:
    emit A[x0]
for x0 in [12, $N - 1]:
    emit A[x0]"
    );
    Ok(())
}

#[test]
fn a_missing_iteration_stays_a_test_in_the_copies() -> Result<()> {
    let schedule = mapped("domain=[N]->{A[i]:0<=i<N and i!=9}", "{A[i]->[i]}")?;
    let shape = Shape::default().form(Loops::all(), Form::Unroll { by: 4, aligned: true });
    let nodes = check(&schedule, &shape, -1..45, plain)?;
    assert_eq!(
        text(&nodes).trim_end(),
        "\
t1 = floor(($N - 4) / 4)
for t2 in [0, floor(($N - 4) / 4)]:
    x0 = 4 * t2
    emit A[x0]
    x0 = 4 * t2 + 1
    if x0 != 9:
        emit A[x0]
    x0 = 4 * t2 + 2
    emit A[x0]
    x0 = 4 * t2 + 3
    emit A[x0]
for x0 in [max(0, 4 * t1 + 4), $N - 1]:
    if x0 != 9:
        emit A[x0]"
    );
    Ok(())
}

#[test]
fn two_symbolic_ends_bound_the_blocks() -> Result<()> {
    let schedule = mapped("domain=[N]->{A[i]:0<=i<N and i<=2N-9}", "{A[i]->[i]}")?;
    let shape = Shape::default().form(Loops::all(), Form::Unroll { by: 4, aligned: false });
    let nodes = check(&schedule, &shape, -1..45, plain)?;
    assert_eq!(
        text(&nodes).trim_end(),
        "\
t1 = floor(($N - 4) / 4)
t2 = floor(($N - 6) / 2)
for t3 in [0, min(floor(($N - 4) / 4), floor(($N - 6) / 2))]:
    x0 = 4 * t3
    emit A[x0]
    x0 = 4 * t3 + 1
    emit A[x0]
    x0 = 4 * t3 + 2
    emit A[x0]
    x0 = 4 * t3 + 3
    emit A[x0]
for x0 in [4 * t1 + 4, min($N - 1, 2 * $N - 9)] ∪ [max(0, 4 * t2 + 4), min($N - 1, 2 * $N - 9)]:
    emit A[x0]"
    );
    Ok(())
}

#[test]
fn tiles_of_ten_unroll_by_four() -> Result<()> {
    let schedule = mapped("domain=[N]->{A[i]:0<=i<N}", "{A[i]->[i]}")?;
    let schedule = schedule.edit(&[tile(&[10])])?;
    let shape = {
        let full = schedule.whole(1)?;
        let inner = Loops::at(1).within(full.clone());
        Shape::default()
            .cut(full)
            .form(inner.clone(), Form::Unroll { by: 4, aligned: false })
            .need(inner, Need::Fixed)
    };
    let nodes = check(&schedule, &shape, -1..45, plain)?;
    assert_eq!(
        text(&nodes).trim_end(),
        "\
for t0 in [0, floor(($N - 10) / 10)] if $N >= 1:
    for t2 in [0, 1]:
        x0 = 10 * t0 + 4 * t2
        emit A[x0]
        x0 = 10 * t0 + 4 * t2 + 1
        emit A[x0]
        x0 = 10 * t0 + 4 * t2 + 2
        emit A[x0]
        x0 = 10 * t0 + 4 * t2 + 3
        emit A[x0]
    for x0 in [10 * t0 + 8, 10 * t0 + 9]:
        emit A[x0]
for t0 in [ceil(($N - 9) / 10), floor(($N - 1) / 10)] if $N >= 1:
    for x0 in [10 * t0, $N - 1]:
        emit A[x0]"
    );
    Ok(())
}

#[test]
fn unroll_and_jam() -> Result<()> {
    let schedule = mapped("domain=[N]->{A[i,j]:0<=i,j<N}", "{A[i,j]->[i,j]}")?;
    let schedule = schedule.edit(&[tile(&[2]), Edit::Interchange { path: vec![], a: 1, b: 2 }])?;
    let shape = {
        let full = schedule.whole(2)?;
        let inner = Loops::at(2).within(full.clone());
        Shape::default()
            .cut(full.clone())
            .form(inner, Form::Flat)
            .need(Loops::at(1).within(full), Need::Plain)
    };
    let nodes = check(&schedule, &shape, -1..45, plain)?;
    assert_eq!(
        text(&nodes).trim_end(),
        "\
for t0 in [0, floor(($N - 2) / 2)] if $N >= 1:
    for x1 in [0, $N - 1]:
        x0 = 2 * t0
        emit A[x0, x1]
        x0 = 2 * t0 + 1
        emit A[x0, x1]
for t0 in [ceil(($N - 1) / 2), floor(($N - 1) / 2)] if $N >= 1:
    for x1 in [0, $N - 1]:
        for x0 in [2 * t0, $N - 1]:
            emit A[x0, x1]"
    );
    Ok(())
}

#[test]
fn a_missing_middle_tile_makes_five_cells() -> Result<()> {
    let schedule = mapped("domain=[N]->{A[i]:0<=i<N}", "{A[i]->[i]}")?;
    let schedule = schedule.edit(&[tile(&[4])])?;
    let shape = Shape::default().cut("{[t]:t=2}".parse()?);
    let nodes = check(&schedule, &shape, -1..45, plain)?;
    assert_eq!(
        text(&nodes).trim_end(),
        "\
for t0 in [0, min(floor(($N - 1) / 4), 1)] if $N >= 1:
    for x0 in [4 * t0, min(4 * t0 + 3, $N - 1)]:
        emit A[x0]
if $N >= 9:
    for x0 in [8, min(11, $N - 1)]:
        emit A[x0]
for t0 in [3, floor(($N - 1) / 4)] if $N >= 1:
    for x0 in [4 * t0, min(4 * t0 + 3, $N - 1)]:
        emit A[x0]"
    );
    Ok(())
}

#[test]
fn a_region_of_instances_cuts_its_first_exact_level() -> Result<()> {
    let schedule = mapped("domain=[N]->{A[i]:0<=i<N}", "{A[i]->[i]}")?;
    let schedule = schedule.edit(&[tile(&[32])])?;
    let shape = Shape::default().cut("{A[i]:i<40}".parse()?);
    let nodes = check(&schedule, &shape, -1..45, plain)?;
    assert_eq!(
        text(&nodes).trim_end(),
        "\
for t0 in [0, min(floor(($N - 1) / 32), 1)] if $N >= 1:
    for x0 in [32 * t0, min(32 * t0 + 31, $N - 1, 39)]:
        emit A[x0]
    for x0 in [40, min(32 * t0 + 31, $N - 1)]:
        emit A[x0]
for t0 in [2, floor(($N - 1) / 32)] if $N >= 1:
    for x0 in [32 * t0, min(32 * t0 + 31, $N - 1)]:
        emit A[x0]"
    );
    Ok(())
}

#[test]
fn a_triangle_inside_a_whole_tile() -> Result<()> {
    let schedule = mapped("domain=[N]->{A[i,j,k]:0<=i,j<N and 0<=k<=i}", "{A[i,j,k]->[i,j,k]}")?;
    let schedule = schedule.edit(&[tile(&[4, 4])])?;
    let shape = {
        let full = schedule.whole(2)?;
        let inner = Loops::at(3).within(full.clone());
        Shape::default().cut(full).need(inner, Need::Fixed)
    };
    let nodes = check(&schedule, &shape, -1..20, plain)?;
    assert_eq!(
        text(&nodes).trim_end(),
        "\
for t0 in [0, floor(($N - 4) / 4)] if $N >= 4:
    for t1 in [0, floor(($N - 4) / 4)]:
        for x0 in [4 * t0, 4 * t0 + 3]:
            for x1 in [4 * t1, 4 * t1 + 3]:
                for x2 in [0, x0]:
                    emit A[x0, x1, x2]
    for t1 in [ceil(($N - 3) / 4), floor(($N - 1) / 4)]:
        for x0 in [4 * t0, 4 * t0 + 3]:
            for x1 in [4 * t1, $N - 1]:
                for x2 in [0, x0]:
                    emit A[x0, x1, x2]
for t0 in [ceil(($N - 3) / 4), floor(($N - 1) / 4)] if $N >= 1:
    for t1 in [0, floor(($N - 1) / 4)]:
        for x0 in [4 * t0, $N - 1]:
            for x1 in [4 * t1, min(4 * t1 + 3, $N - 1)]:
                for x2 in [0, x0]:
                    emit A[x0, x1, x2]"
    );
    Ok(())
}

#[test]
fn marks_of_siblings_stay_apart() -> Result<()> {
    let schedule = mapped("domain=[N]->{A[i]:0<=i<N;B[i]:0<=i<N}", "{A[i]->[0,i];B[i]->[1,i]}")?;
    let shape = Shape::default().form(Loops::at(1), Form::Mark("pass".into()));
    let nodes = check(&schedule, &shape, -1..45, plain)?;
    assert_eq!(
        text(&nodes).trim_end(),
        "\
if $N >= 1:
    mark pass:
        for x0 in [0, $N - 1]:
            emit A[x0]
    mark pass:
        for x0 in [0, $N - 1]:
            emit B[x0]"
    );
    Ok(())
}

#[test]
fn a_loop_with_one_iteration_has_a_mark() -> Result<()> {
    let schedule = mapped("domain=[N]->{A[i]:0<=i<N;B[i]:0<=i<N}", "{A[i]->[0,i];B[i]->[1,i]}")?;
    let shape = Shape::default().form(Loops::at(0), Form::Mark("pass".into()));
    let nodes = check(&schedule, &shape, -1..45, plain)?;
    assert_eq!(
        text(&nodes).trim_end(),
        "\
if $N >= 1:
    mark pass:
        for x0 in [0, $N - 1]:
            emit A[x0]
    mark pass:
        for x0 in [0, $N - 1]:
            emit B[x0]"
    );
    Ok(())
}

#[test]
fn a_mark_moves_with_its_level() -> Result<()> {
    let schedule = mapped("domain=[N]->{A[i,j]:0<=i,j<N}", "{A[i,j]->[i,j]}")?;
    let schedule = schedule
        .edit(&[Edit::Mark { path: vec![], level: Some(1), name: "row".into() }, tile(&[4])])?;
    let shape = Shape::default();
    let nodes = check(&schedule, &shape, -1..45, plain)?;
    assert_eq!(
        text(&nodes).trim_end(),
        "\
for t0 in [0, floor(($N - 1) / 4)] if $N >= 1:
    for x0 in [4 * t0, min(4 * t0 + 3, $N - 1)]:
        mark row:
            for x1 in [0, $N - 1]:
                emit A[x0, x1]"
    );
    Ok(())
}

#[test]
fn a_mark_of_a_group_stays_in_front() -> Result<()> {
    let schedule = mapped("domain=[N]->{A[i,j]:0<=i,j<N}", "{A[i,j]->[i,j]}")?;
    let schedule = schedule
        .edit(&[Edit::Mark { path: vec![], level: None, name: "nest".into() }, tile(&[4])])?;
    let shape = Shape::default();
    let nodes = check(&schedule, &shape, -1..45, plain)?;
    assert_eq!(
        text(&nodes).trim_end(),
        "\
if $N >= 1:
    mark nest:
        for t0 in [0, floor(($N - 1) / 4)] if $N >= 1:
            for x0 in [4 * t0, min(4 * t0 + 3, $N - 1)]:
                for x1 in [0, $N - 1]:
                    emit A[x0, x1]"
    );
    Ok(())
}

#[test]
fn a_vector_loop_has_a_mark_and_a_fixed_count() -> Result<()> {
    let schedule = mapped("domain=[N]->{A[i]:0<=i<N}", "{A[i]->[i]}")?;
    let schedule = schedule.edit(&[tile(&[8])])?;
    let shape = {
        let full = schedule.whole(1)?;
        let inner = Loops::at(1).within(full.clone());
        Shape::default()
            .cut(full)
            .form(inner.clone(), Form::Mark("simd".into()))
            .need(inner, Need::Fixed)
    };
    let nodes = check(&schedule, &shape, -1..45, plain)?;
    assert_eq!(
        text(&nodes).trim_end(),
        "\
for t0 in [0, floor(($N - 8) / 8)] if $N >= 1:
    mark simd:
        for x0 in [8 * t0, 8 * t0 + 7]:
            emit A[x0]
for t0 in [ceil(($N - 7) / 8), floor(($N - 1) / 8)] if $N >= 1:
    for x0 in [8 * t0, $N - 1]:
        emit A[x0]"
    );
    Ok(())
}

#[test]
fn a_mark_has_a_size_with_two_cases() -> Result<()> {
    let schedule = mapped("domain=[N]->{A[i]:0<=i<N}", "{A[i]->[i]}")?;
    let schedule = schedule.edit(&[tile(&[8])])?;
    let shape = Shape::default()
        .form(Loops::at(1), Form::Mark("copy".into()))
        .index("size", "[N]->{copy[t]->[N-8t]:N-8t<8;copy[t]->[8]:N-8t>=8}".parse()?);
    let nodes = check(&schedule, &shape, -1..45, plain)?;
    assert_eq!(
        text(&nodes).trim_end(),
        "\
for t0 in [0, floor(($N - 1) / 8)] if $N >= 1:
    mark copy size=[-8 * t0 + $N] if 8 * t0 >= $N - 7 else [8]:
        for x0 in [8 * t0, min(8 * t0 + 7, $N - 1)]:
            emit A[x0]"
    );
    Ok(())
}
