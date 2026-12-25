use icosa::schedule::{Clock, Mark};
use icosa::{Edit, Error, Flow, Problem, Relation};
use icosa_isl_tree::{canonical, export, import};
use std::io::Write;
use std::process::{Command, Stdio};

type Result = std::result::Result<(), Box<dyn std::error::Error>>;

fn native(mode: &str, source: &str) -> String {
    let mut child = Command::new(env!("ISL_TREE"))
        .arg(mode)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    child.stdin.take().unwrap().write_all(source.as_bytes()).unwrap();
    let output = child.wait_with_output().unwrap();
    assert!(output.status.success());
    String::from_utf8(output.stdout).unwrap()
}

fn map(text: &str) -> icosa::Result<Relation> {
    native("map", text).parse()
}

const BRANCHES: &str = include_str!("../../../tests/data/schedules/branches.st");

#[test]
fn same_flat_map_different_guarantees() -> Result {
    let problem: Problem = "domain={A[i]:0<=i<6}".parse()?;
    let sequence = BRANCHES.replace("set:", "sequence:");
    let reference = map(&sequence)?;
    assert!(reference.is_equal(&map(BRANCHES)?)?);
    let sibling = "{A[0]->A[1]}".parse()?;
    for (text, ordered) in [(BRANCHES, false), (&sequence, true)] {
        let schedule = import(&problem, text)?;
        let exported = export(&schedule)?;
        let copy = import(&problem, &exported)?;
        assert!(reference.is_equal(&map(&exported)?)?);
        assert!(schedule.order(None)?.is_equal(&copy.order(None)?)?);
        assert_eq!(copy.guarantees(&sibling)?, ordered);
        assert!(copy.guarantees(&"{A[0]->A[2]; A[5]->A[3]}".parse()?)?);
        for entry in copy.times().entries() {
            assert_eq!((entry.branches(), entry.path().len()), ([0].as_slice(), 1));
            assert_eq!(entry.levels()[0].unordered, !ordered);
        }
        assert_eq!(copy.notes().marks, [Mark { path: vec![0], depth: 1, name: "evens".into() }]);
        let bands = copy.bands()?;
        let evens = bands.iter().find(|band| band.path == [0]).expect("lost band");
        assert!(evens.levels == (1..2) && evens.permutable && evens.coincident == [true]);
        let [anchor] = copy.notes().anchors.as_slice() else { panic!("lost option") };
        assert_eq!((anchor.path.as_slice(), anchor.depth), ([0].as_slice(), 2));
        assert!(anchor.options[0].contains("unroll"));
    }
    Ok(())
}

#[test]
fn isolate_stays_at_the_same_prefix() -> Result {
    let problem = "domain={A[i,j]:0<=i<5 and 0<=j<5}".parse()?;
    let text = include_str!("../../../tests/data/schedules/anchored.st");
    let schedule = import(&problem, text)?;
    let tile = Edit::Tile { path: schedule.path("A".into())?, sizes: vec![2] };
    assert!(matches!(schedule.edit(&[tile]), Err(Error::Unsupported(_))));
    let copy = export(&schedule)?;
    assert!(map(text)?.is_equal(&map(&copy)?)?);
    let copy = import(&problem, &copy)?;
    let levels: Vec<_> = copy.notes().bands.iter().map(|band| band.levels.clone()).collect();
    assert_eq!(levels, [0..1, 1..2]);
    let [anchor] = copy.notes().anchors.as_slice() else { panic!("expected one option") };
    assert_eq!(anchor.depth, 2);
    assert!(anchor.options[0].contains("isolate"));
    Ok(())
}

#[test]
fn serial_tie_breaks_survive_export() -> Result {
    let problem: Problem = "domain={A[i]:0<=i<4; B[i]:0<=i<4}".parse()?;
    let clock = Clock { coefficients: vec![0], order: vec![("B".into(), 0), ("A".into(), 0)] };
    let schedule = problem.check_clock(clock)?;
    let serialized = export(&schedule)?;
    let times = map(&serialized)?;
    let order = schedule.order(None)?;
    assert!(order.is_equal(&times.lex_less_than(&times)?)?);
    assert!(order.is_equal(&import(&problem, &serialized)?.order(None)?)?);
    Ok(())
}

#[test]
fn native_roundtrip_retains_nodes_that_require_additional_proofs() -> Result {
    let problem = "domain={A[i]:0<=i<4}".parse()?;
    for (kind, body) in [
        ("guard", r#"guard: "{ [] : 1 = 1 }""#),
        ("context", r#"context: "{ : 1 = 1 }""#),
        ("extension", r#"extension: "{ [] -> Init[] }""#),
        (
            "expansion",
            r#"contraction: "{ B[i,j] -> A[i] }", expansion: "{ A[i] -> B[i,j] : 0<=j<2 }""#,
        ),
    ] {
        let text = format!(r#"{{ domain: "{{ A[i] : 0<=i<4 }}", child: {{ {body} }} }}"#);
        let copy = canonical(&text)?;
        assert!(copy.contains(kind));
        assert!(
            matches!(import(&problem, &copy), Err(Error::Unsupported(msg)) if msg.contains(kind))
        );
    }
    Ok(())
}

#[test]
fn imported_facts_and_partition_must_be_true() -> Result {
    let problem = "domain={A[i]:0<=i<6}\nchain={A[i]->A[i+1]}".parse()?;
    let forged = r#"{ domain: "{ A[i]:0<=i<6 }", child: {
        schedule: "[{ A[i] -> [i] }]", coincident: [ 1 ] } }"#;
    assert!(import(&problem, &forged.replace("[ 1 ]", "[ 0 ]")).is_ok());
    assert!(import(&problem, forged).is_err());
    assert!(matches!(import(&problem, BRANCHES), Err(Error::Violation { .. })));
    let unconstrained = "domain={A[i]:0<=i<6}".parse()?;
    let overlap = BRANCHES.replace("mod 2 = 1", "mod 2 = 0");
    assert!(import(&unconstrained, &overlap).is_err());
    assert!(import(&unconstrained, &BRANCHES.replace("i < 6", "i < 5")).is_err());
    Ok(())
}

#[test]
fn full_flow_matches_isl_for_serial_schedules() -> Result {
    let cases = include_str!("../../../tests/data/schedules/flow.txt");
    for case in cases.trim().split("\n\n") {
        let mut relations = case.lines().map(str::parse::<Relation>);
        let reads = relations.next().unwrap()?;
        let writes = relations.next().unwrap()?;
        let possible = relations.next().unwrap()?;
        let times = relations.next().unwrap()?;
        let flow = Flow::partial(
            &reads,
            &writes,
            &possible,
            &Relation::default(),
            &times.lex_less_than(&times)?,
        )?;
        let native = native("flow", case);
        let mut expected = native.lines().map(str::parse::<Relation>);
        for result in [flow.must, flow.may, flow.no_source, flow.may_no_source] {
            let reference = expected.next().unwrap()?;
            assert!(result.is_equal(&reference)?, "{case}: got {result}, ISL returned {reference}");
        }
        assert!(expected.next().is_none());
    }
    Ok(())
}

#[test]
fn checked_conditions_cover_every_reachable_prefix() -> Result {
    use icosa::{Split, Values};
    use icosa_isl_tree::import_checked;
    let problem: Problem = "domain={A[i]:0<=i<4}".parse()?;
    let text = r#"{ domain: "{ A[i] : 0<=i<4 }", child: { context: "{ : 1=1 }", child: {
        schedule: "[{ A[i] -> [i] }]", child: { guard: "{ [i] : i >= 0 }" } } } }"#;
    let checked = import_checked(&problem, text)?;
    assert!(icosa_isl_tree::export(checked.schedule()).is_err());
    let exported = checked.export()?;
    assert!(exported.contains("context") && exported.contains("guard"));
    assert!(!checked.schedule().lower(&Values::new(), Split::Ordered)?.is_empty());
    assert!(import_checked(&problem, &text.replace("i >= 0", "i > 0")).is_err());
    assert!(import_checked(&problem, &text.replace("1=1", "1=0")).is_err());
    Ok(())
}

#[test]
fn root_expansion_retains_original_domain_after_edit() -> Result {
    use icosa::{Accesses, Schedule, Split, Values};
    use icosa_isl_tree::import_effectful;
    let p: Problem = "domain={A[]}".parse()?;
    let q: Problem = "domain={E[i]:0<=i<2}".parse()?;
    let old = Schedule::from_map(p.clone(), &"{A[]->[0]}".parse()?)?;
    let new = Schedule::from_map(q.clone(), &"{E[i]->[i]:0<=i<2}".parse()?)?;
    let reads =
        Accesses { reads: "{A[]->M[]}".parse()?, entry: "{M[]}".parse()?, ..Accesses::default() };
    let before = reads.analyze(p.domain(), old.times())?;
    let copies = Accesses { reads: "{E[i]->M[]:0<=i<2}".parse()?, ..reads };
    let after = copies.analyze(q.domain(), new.times())?;
    let old = old.bind_effects(&before)?;
    let text = r#"{ domain: "{ A[] }", child: { contraction: "{ E[i] -> A[] }",
        expansion: "{ A[] -> E[i] : 0<=i<2 }", child: { schedule: "[{ E[i] -> [i] }]" } } }"#;
    let tree = import_effectful(&old, text, &q, &after)?;
    let tree = tree.edit(&[Edit::Mark { path: vec![], name: "copies".into() }])?;
    let copy = tree.export()?;
    assert!(copy.contains("expansion") && copy.contains("copies"));
    assert!(!tree.schedule().lower(&Values::new(), Split::Ordered)?.is_empty());
    assert!(import_effectful(&old, &copy, &q, &after)?.schedule().has_effects());
    assert!(import_effectful(&old, &text.replace("0<=i<2", "0<=i<1"), &q, &after).is_err());
    Ok(())
}

#[test]
fn root_extension_needs_the_inserted_effects_and_order() -> Result {
    use icosa::{Accesses, Schedule, Split, Values};
    use icosa_isl_tree::import_effectful;
    let p: Problem = "domain={A[]}".parse()?;
    let q: Problem = "domain={A[];S[]}\ninit={A[]->S[]}".parse()?;
    let old = Schedule::from_map(p.clone(), &"{A[]->[0]}".parse()?)?;
    let new = Schedule::from_map(q.clone(), &"{A[]->[0]; S[]->[1]}".parse()?)?;
    let before = Accesses::default().analyze(p.domain(), old.times())?;
    let extended = Accesses { must_writes: "{S[]->T[]}".parse()?, ..Accesses::default() };
    let after = extended.analyze(q.domain(), new.times())?;
    let text = r#"{ domain: "{ A[] }", child: { extension: "{ [] -> S[] }",
        child: { sequence: [ { filter: "{ A[] }" }, { filter: "{ S[] }" } ] } } }"#;
    assert!(import_effectful(&old, text, &q, &after).is_err());
    let tree = import_effectful(&old.bind_effects(&before)?, text, &q, &after)?;
    assert!(tree.export()?.contains("extension"));
    assert!(tree.schedule().guarantees(&"{A[]->S[]}".parse()?)?);
    assert!(!tree.schedule().lower(&Values::new(), Split::Ordered)?.is_empty());
    Ok(())
}

#[test]
fn expansion_in_a_set_keeps_the_original_filter_and_band() -> Result {
    use icosa::{Accesses, Schedule};
    use icosa_isl_tree::import_effectful;
    let p: Problem = "domain={A[i]:0<=i<3; B[i]:0<=i<3}".parse()?;
    let q: Problem = "domain={E[i,j]:0<=i<3 and 0<=j<2; B[i]:0<=i<3}".parse()?;
    let old = Schedule::from_map(p.clone(), &"{A[i]->[i,0]:0<=i<3;B[i]->[i,1]:0<=i<3}".parse()?)?;
    let new = Schedule::from_map(
        q.clone(),
        &"{E[i,j]->[i,0,j]:0<=i<3 and 0<=j<2;B[i]->[i,1,0]:0<=i<3}".parse()?,
    )?;
    let reads = Accesses {
        reads: "{A[i]->M[i]:0<=i<3}".parse()?,
        entry: "{M[i]:0<=i<3}".parse()?,
        ..Accesses::default()
    };
    let old = old.bind_effects(&reads.analyze(p.domain(), old.times())?)?;
    let copies = Accesses { reads: "{E[i,j]->M[i]:0<=i<3 and 0<=j<2}".parse()?, ..reads };
    let after = copies.analyze(q.domain(), new.times())?;
    let text = r#"{ domain: "{ A[i]:0<=i<3; B[i]:0<=i<3 }", child: {
        schedule: "[{ A[i]->[i]:0<=i<3; B[i]->[i] }]", child: { set: [
        { filter: "{ A[i] }", child: { contraction: "{ E[i,j]->A[i] }",
          expansion: "{ A[i]->E[i,j]:0<=j<2 }", child: { schedule: "[{ E[i,j]->[j] }]" } } },
        { filter: "{ B[i] }" } ] } } }"#;
    let tree = import_effectful(&old, text, &q, &after)?;
    assert!(!tree.schedule().guarantees(&"{E[1,0]->B[1]}".parse()?)?);
    assert!(tree.schedule().guarantees(&"{E[1,1]->B[2]}".parse()?)?);
    let copy = import_effectful(&old, &tree.export()?, &q, &after)?;
    assert!(copy.schedule().map()?.is_equal(&tree.schedule().map()?)?);
    Ok(())
}

#[test]
fn extension_after_expansion_uses_the_reachable_band_prefix() -> Result {
    use icosa::{Accesses, Schedule, Split, Values};
    use icosa_isl_tree::{import_effectful, import_staged};
    let p: Problem = "domain={A[i]:0<=i<3}".parse()?;
    let q: Problem = "domain={E[i]:0<=i<3}".parse()?;
    let r: Problem = "domain={E[i]:0<=i<3; S[i]:0<=i<3}\ninit={E[i]->S[i]:0<=i<3}".parse()?;
    let old = Schedule::from_map(p.clone(), &"{A[i]->[i]:0<=i<3}".parse()?)?;
    let mid = Schedule::from_map(q.clone(), &"{E[i]->[i]:0<=i<3}".parse()?)?;
    let new = Schedule::from_map(r.clone(), &"{E[i]->[i,0]:0<=i<3; S[i]->[i,1]:0<=i<3}".parse()?)?;
    let empty = Accesses::default();
    let old = old.bind_effects(&empty.analyze(p.domain(), old.times())?)?;
    let renamed = empty.analyze(q.domain(), mid.times())?;
    let writes = Accesses { must_writes: "{S[i]->T[i]:0<=i<3}".parse()?, ..empty };
    let after = writes.analyze(r.domain(), new.times())?;
    let text = r#"{ domain: "{ A[i]:0<=i<3 }", child: {
        schedule: "[{ A[i]->[i] }]", child: { guard: "{ [i]:i>=0 }", child: {
        contraction: "{ E[i]->A[i] }", expansion: "{ A[i]->E[i] }", child: {
        extension: "{ [i]->S[i]:0<=i<3 }", child: { sequence: [
        { filter: "{ E[i] }" }, { filter: "{ S[i] }" } ] } } } } } }"#;
    let read = |s: &str| import_staged(&old, s, &[(&mid, &renamed)], &r, &after);
    let tree = read(text)?;
    assert!(tree.schedule().guarantees(&"{E[1]->S[1]; S[1]->E[2]}".parse()?)?);
    assert!(!tree.schedule().lower(&Values::new(), Split::Ordered)?.is_empty());
    assert!(read(&tree.export()?)?.schedule().map()?.is_equal(&tree.schedule().map()?)?);
    assert!(import_effectful(&old, text, &r, &after).is_err());
    assert!(read(&text.replace("i>=0", "i>0")).is_err());
    assert!(read(&text.replace("E[i]->A[i]", "E[i]->A[i+1]")).is_err());
    assert!(read(&text.replace("[i]->S[i]:0<=i<3", "[i]->S[i]:0<=i<4")).is_err());
    Ok(())
}

#[test]
fn extension_in_a_sequence_counts_only_band_members() -> Result {
    use icosa::{Accesses, Schedule};
    use icosa_isl_tree::import_effectful;
    let p: Problem = "domain={A[]; B[]}".parse()?;
    let q: Problem = "domain={A[]; B[]; S[]}\ninit={A[]->S[]}".parse()?;
    let old = Schedule::from_map(p.clone(), &"{A[]->[0,2]; B[]->[1,0]}".parse()?)?;
    let new =
        Schedule::from_map(q.clone(), &"{A[]->[0,2,0]; S[]->[0,2,1]; B[]->[1,0,0]}".parse()?)?;
    let before = Accesses::default().analyze(p.domain(), old.times())?;
    let old = old.bind_effects(&before)?;
    let writes = Accesses { must_writes: "{S[]->T[]}".parse()?, ..Accesses::default() };
    let after = writes.analyze(q.domain(), new.times())?;
    let text = r#"{ domain: "{ A[]; B[] }", child: { sequence: [
        { filter: "{ A[] }", child: { schedule: "[{ A[]->[2] }]", child: {
          extension: "{ [2]->S[] }", child: { sequence: [
          { filter: "{ A[] }" }, { filter: "{ S[] }" } ] } } } },
        { filter: "{ B[] }" } ] } }"#;
    let read = |s: &str| import_effectful(&old, s, &q, &after);
    let tree = read(text)?;
    assert!(read(&tree.export()?)?.schedule().guarantees(&"{A[]->S[]; S[]->B[]}".parse()?)?);
    assert!(read(&text.replace("[2]->S", "[0,2]->S")).is_err());
    assert!(read(&text.replace("[2]->S", "[0]->S")).is_err());
    Ok(())
}
