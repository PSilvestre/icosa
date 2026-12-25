use icosa::{Accesses, Edit, Problem, Relation, Result, Rewrite, Schedule, Split, Values};

fn schedule(problem: &str, map: &str) -> Result<Schedule> {
    let p: Problem = problem.parse()?;
    let times = map.parse::<Relation>()?.restrict_domain(p.domain())?;
    Schedule::from_map(p, &times)
}

#[test]
fn split_and_tile_only_the_second_band() -> Result<()> {
    let plain = schedule("domain={A[i,j]:0<=i<3 and 0<=j<5}", "{A[i,j]->[i,j]}")?;
    let parts = plain.rewrite(&[
        Rewrite::SplitBand { path: vec![], band: 0, at: 1 },
        Rewrite::TileBand { path: vec![], band: 1, sizes: vec![2] },
    ])?;
    assert_eq!(
        parts.notes().bands.iter().map(|band| band.levels.clone()).collect::<Vec<_>>(),
        [0..1, 1..3]
    );
    let merged = parts.rewrite(&[Rewrite::MergeBands { path: vec![], band: 0 }])?;
    assert_eq!(merged.notes().bands[0].levels, 0..3);
    assert!(merged.map()?.is_equal(&"{A[i,j]->[i,floor(j/2),j]:0<=i<3 and 0<=j<5}".parse()?)?);
    assert!(plain.order(None)?.is_equal(&merged.order(None)?)?);
    assert!(plain.rewrite(&[Rewrite::SplitBand { path: vec![], band: 0, at: 2 }]).is_err());
    Ok(())
}

#[test]
fn children_follow_draft_paths_and_only_final_orders_commit() -> Result<()> {
    let plain = schedule("domain={A[i]:0<=i<3}\nchain={A[i]->A[i+1]}", "{A[i]->[i]}")?;
    let split = Rewrite::Legacy(Edit::Split {
        path: vec![],
        depth: 0,
        unordered: false,
        filters: vec!["{A[0]}".parse()?, "{A[1]}".parse()?, "{A[2]}".parse()?],
    });
    let fork = plain.rewrite(&[split])?;
    assert_eq!(fork.paths(), [vec![], vec![0], vec![1], vec![2]]);
    assert!(fork.filter(&[1])?.is_equal(&"{A[1]}".parse()?)?);
    assert!(fork.rewrite(&[Rewrite::Branch { path: vec![], unordered: true }]).is_err());
    let move_first = Rewrite::Graft { source: vec![0], target: vec![2], after: true };
    assert!(fork.rewrite(std::slice::from_ref(&move_first)).is_err());
    let restored = fork.rewrite(&[
        move_first,
        Rewrite::Reorder { path: vec![], children: vec![2, 0, 1] },
        Rewrite::Guard { path: vec![1], condition: "{[1]}".parse()? },
    ])?;
    assert!(restored.guarantees(&"{A[0]->A[2]}".parse()?)?);
    assert!(
        fork.rewrite(&[Rewrite::Guard { path: vec![1], condition: "{[2]}".parse()? }]).is_err()
    );
    assert!(
        fork.rewrite(&[Rewrite::Splice { path: vec![] }])?
            .order(None)?
            .is_equal(&plain.order(None)?)?
    );
    assert!(fork.rewrite(&[Rewrite::Reorder { path: vec![], children: vec![1, 1, 0] }]).is_err());
    assert!(fork.filter(&[2])?.is_equal(&"{A[2]}".parse()?)?);
    Ok(())
}

#[test]
fn replacement_keeps_the_parent_and_checks_its_scope() -> Result<()> {
    let plain = schedule("domain={A[i]:0<=i<4}", "{A[i]->[i]}")?;
    let split = plain.edit(&[Edit::Split {
        path: vec![],
        depth: 0,
        unordered: true,
        filters: vec!["{A[i]:0<=i<2}".parse()?, "{A[i]:2<=i<4}".parse()?],
    }])?;
    let subtree = schedule("domain={A[i]:0<=i<2}", "{A[i]->[-i]}")?;
    let changed =
        split.rewrite(&[Rewrite::Replace { path: vec![0], subtree: Box::new(subtree) }])?;
    assert!(changed.guarantees(&"{A[1]->A[0];A[2]->A[3]}".parse()?)?);
    assert!(!changed.guarantees(&"{A[0]->A[2]}".parse()?)?);
    assert!(
        split.rewrite(&[Rewrite::Replace { path: vec![1], subtree: Box::new(plain) }]).is_err()
    );
    Ok(())
}

#[test]
fn every_replica_obeys_the_original_edges() -> Result<()> {
    let old = schedule("domain={A[];B[]}\nrequired={A[]->B[]}", "{A[]->[0];B[]->[1]}")?;
    let reads =
        Accesses { reads: "{A[]->M[]}".parse()?, entry: "{M[]}".parse()?, ..Accesses::default() };
    let original = reads.analyze(old.problem().domain(), old.times())?;
    let old = old.bind_effects(&original)?;
    let contraction: Relation = "{X[i]->A[]:0<=i<2;B[]->B[]}".parse()?;
    let access = Accesses { reads: contraction.then(&reads.reads)?, ..reads };
    let expand = |map| -> Result<_> {
        let candidate = schedule("domain={X[i]:0<=i<2;B[]}", map)?;
        let effects = access.analyze(candidate.problem().domain(), candidate.times())?;
        old.rewrite(&[Rewrite::Expand {
            candidate: Box::new(candidate),
            contraction: contraction.clone(),
            effects: Box::new(effects),
        }])
    };
    assert!(expand("{X[i]->[2*i]; B[]->[1]}").is_err());
    let expanded = expand("{X[i]->[i]; B[]->[2]}")?;
    let partition = |second: &str| -> Result<_> {
        Ok(Edit::Split {
            path: vec![],
            depth: 0,
            unordered: false,
            filters: vec!["{X[i]:0<=i<2}".parse()?, second.parse()?],
        })
    };
    let marked = expanded
        .edit(&[partition("{B[]}")?, Edit::Mark { path: vec![0], name: "after".into() }])?;
    assert!(marked.has_effects());
    assert!(marked.guarantees(&"{X[i]->B[]:0<=i<2}".parse()?)?);
    marked.lower(&Values::new(), Split::Ordered)?;
    assert!(marked.to_json().is_err());
    let extra =
        schedule("domain={X[i]:0<=i<2;B[];S[]}\ninit={B[]->S[]}", "{X[i]->[i];B[]->[2];S[]->[3]}")?;
    let effects = access.analyze(extra.problem().domain(), extra.times())?;
    let placement: Relation = "{[]->S[]}".parse()?;
    let insert = |candidate| Rewrite::Extend {
        candidate: Box::new(candidate),
        placement: placement.clone(),
        depth: 0,
        effects: Box::new(effects.clone()),
    };
    assert!(marked.rewrite(&[insert(extra.clone())]).is_err());
    let continued = marked.rewrite(&[insert(extra.edit(&[partition("{B[];S[]}")?])?)])?;
    assert_eq!(continued.notes().marks, marked.notes().marks);
    assert!(continued.has_effects());
    assert!(continued.guarantees(&"{X[0]->B[];B[]->S[]}".parse()?)?);
    Ok(())
}

#[test]
fn insertion_cannot_be_relabelled_after_a_legacy_edit() -> Result<()> {
    let old = schedule("domain={A[]}", "{A[]->[0]}")?;
    let empty = Accesses::default().analyze(old.problem().domain(), old.times())?;
    let new = schedule("domain={A[];S[]}\ninit={A[]->S[]}", "{A[]->[0];S[]->[1]}")?;
    let scratch = Accesses { must_writes: "{S[]->T[]}".parse()?, ..Accesses::default() };
    let extended = scratch.analyze(new.problem().domain(), new.times())?;
    let inserted = old.bind_effects(&empty)?.rewrite(&[Rewrite::Extend {
        candidate: Box::new(new),
        placement: "{[]->S[]}".parse()?,
        depth: 0,
        effects: Box::new(extended),
    }])?;
    let marked = inserted.edit(&[Edit::Mark { path: vec![], name: "scratch".into() }])?;
    let forged =
        Accesses { reads: "{S[]->T[]}".parse()?, entry: "{T[]}".parse()?, ..Accesses::default() };
    let lie = forged.analyze(marked.problem().domain(), marked.times())?;
    assert!(marked.bind_effects(&lie).is_err());
    let replicas = schedule("domain={A[];C[i]:0<=i<2}", "{A[]->[0];C[i]->[i+1]}")?;
    let contraction: Relation = "{A[]->A[];C[i]->S[]:0<=i<2}".parse()?;
    let copied = Accesses { reads: contraction.then(&forged.reads)?, ..forged };
    let after = copied.analyze(replicas.problem().domain(), replicas.times())?;
    assert!(lie.expand(&marked, replicas.clone(), &contraction, &after).is_err());
    assert!(
        marked
            .rewrite(&[Rewrite::Expand {
                candidate: Box::new(replicas),
                contraction,
                effects: Box::new(after),
            }])
            .is_err()
    );
    assert!(marked.guarantees(&"{A[]->S[]}".parse()?)?);
    Ok(())
}

#[test]
fn spliced_branches_must_share_the_band_being_tiled() -> Result<()> {
    let plain = schedule("domain={A[i]:0<=i<2}", "{A[i]->[i]}")?;
    let second = schedule("domain={A[1]}", "{A[1]->[0]}")?;
    let edits = [
        Rewrite::Legacy(Edit::Split {
            path: vec![],
            depth: 1,
            unordered: false,
            filters: vec!["{A[0]}".parse()?, "{A[1]}".parse()?],
        }),
        Rewrite::Replace { path: vec![1], subtree: Box::new(second) },
        Rewrite::Splice { path: vec![] },
        Rewrite::TileBand { path: vec![], band: 1, sizes: vec![2] },
    ];
    assert!(plain.rewrite(&edits).is_err());
    Ok(())
}
