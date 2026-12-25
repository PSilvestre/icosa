use super::{names, rebuild};
use icosa::{Closure, Error, Key, Name, Relation, Result, Set, Space, Union};

/// Every shared operation must give one answer for `whole` and its subset `part`.
fn check_split<K: Key>(whole: &Union<K>, part: &Union<K>) -> Result<()> {
    let rest = whole.difference(part)?;
    assert!(rest.intersection(part)?.is_empty()?);
    assert!(rest.union(part).is_equal(whole)?);
    let mut grown = part.clone();
    let fresh = grown.try_extend(whole, 1_000)?.expect("a sufficient budget");
    assert!(fresh.is_equal(&rest)?);
    assert!(grown.is_equal(whole)?);
    let defined = whole.define_locals()?;
    assert!(defined.is_equal(whole)?);
    assert_eq!(defined.parameters(), whole.parameters());
    assert!(defined.basic_views().map(|(key, _)| key).eq(whole.basic_views().map(|(key, _)| key)));
    let copy = rebuild(whole)?;
    assert_eq!(copy.parameters(), whole.parameters());
    let (copy, whole) = (copy.prepare_comparison(100)?, whole.clone().prepare_comparison(100)?);
    assert!(copy.is_equal(&whole)?);
    Ok(())
}

#[test]
fn generic_code_takes_sets_and_relations() -> Result<()> {
    check_split::<Space>(
        &"[N] -> { A[i] : 0 <= i < N; B[]; C[i] : false }".parse()?,
        &"[N] -> { A[i] : 2 <= i < N }".parse()?,
    )?;
    check_split::<(Space, Space)>(
        &"[N] -> { A[i] -> B[i+N] : 0 <= i < N; B[] -> A[0]; C[] -> C[] : false }".parse()?,
        &"[N] -> { A[i] -> B[i+N] : 2 <= i < N }".parse()?,
    )
}

#[test]
fn parameter_guards_cannot_escape_as_tuple_names() -> Result<()> {
    let guard: Set = "[n] -> { : n >= 0 }".parse()?;
    let scalar: Set = "[n] -> { [] }".parse()?;
    for attempt in [guard.identity(), guard.product(&scalar), scalar.product(&guard)] {
        assert!(matches!(attempt, Err(Error::Invalid(_))));
    }
    let guarded = scalar.assuming(&guard)?;
    let id = guarded.identity()?;
    assert!(id.is_equal(&guarded.product(&guarded)?)?);
    assert!(id.is_equal(&id.to_string().parse()?)?);
    assert!(id.is_equal(&rebuild(&id)?)?);
    Ok(())
}

#[test]
fn collecting_owned_unions_preserves_declarations_and_order() -> Result<()> {
    let sets: [Set; 3] = [
        "[B,A]->{X[i]:i=A}".parse()?,
        "[C,B]->{X[i]:i=B;Y[]:false}".parse()?,
        "[D]->{X[i]:i=D}".parse()?,
    ];
    let expected = Set::union_all(&sets);
    let maps = sets.iter().map(Set::identity).collect::<Result<Vec<_>>>()?;
    let borrowed = Relation::union_all(&maps);
    let owned = maps.into_iter().collect::<Relation>();
    assert_eq!(owned.to_string(), borrowed.to_string());
    let actual = sets.into_iter().collect::<Set>();
    assert_eq!(actual.to_string(), expected.to_string());
    assert_eq!(actual.parameters(), names(["A", "B", "C", "D"]));
    assert!(actual.spaces().eq([&Space::tuple("X", 1)?, &Space::tuple("Y", 0)?]));
    assert!(actual.identity()?.is_equal(&owned)?);
    Ok(())
}

#[test]
fn moving_out_a_closure_preserves_its_proof_status() -> Result<()> {
    let edges = "{ [i] -> [2*i] : i > 0 }".parse::<Relation>()?;
    let (upper, exact) = Closure::compute(&edges, 2)?.into_parts();
    assert!(!exact);
    assert!(edges.is_subset(&upper)?);
    Ok(())
}

#[test]
fn concurrent_text_names_keep_their_identity_and_spelling_order() {
    let labels: Vec<_> = (0..512).map(|i| format!("stage_{i:03}")).collect();
    std::thread::scope(|scope| {
        for offset in [0, 29, 151, 371] {
            let labels = &labels;
            scope.spawn(move || {
                let rotated = labels[offset..].iter().chain(&labels[..offset]);
                let mut names: Vec<_> = rotated.map(|s| Name::text(s)).collect();
                names.sort_unstable();
                for (name, label) in names.iter().zip(labels) {
                    assert_eq!(*name, Name::text(label));
                    assert_eq!(name.to_string(), *label);
                }
            });
        }
    });
}
