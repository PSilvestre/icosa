use super::stops;
use icosa::runtime::with_budget;
use icosa::{
    Relation, Request, Result, Set,
    algebra::{Key, Union},
};

/// Prepared equality and inclusion in both directions, checked against the plain answers.
fn compare<K: Key>(left: Union<K>, right: Union<K>) -> Result<[bool; 3]> {
    let (left, right) = (left.prepare_comparison(500)?, right.prepare_comparison(500)?);
    let (a, b) = (left.as_ref(), right.as_ref());
    let answers = [left.is_equal(&right)?, left.is_subset(&right)?, right.is_subset(&left)?];
    assert_eq!(answers, [a.is_equal(b)?, a.is_subset(b)?, b.is_subset(a)?], "{a} and {b}");
    Ok(answers)
}

#[test]
fn prepared_sets_keep_symbolic_semantics_across_spaces() -> Result<()> {
    for (a, b) in [
        ("[N]->{A[i]:0<=i<=N}", "[M,N]->{A[0]:N>=0;A[i]:1<=i<=N;B[]:false}"),
        ("{A[i]:i<=3; X[]}", "{A[i]:i<=4; B[i,j]:j=0; X[]}"),
        ("{A[i]:i>=0}", "{A[i]}"),
        ("{A[i]:i<=0}", "{A[i]:i>=0}"),
        ("{A[i]:0<=i<=10 and i%2=0}", "{A[i]:0<=i<=10}"),
        ("{A[i]:2i=1}", "{B[]:false}"),
        ("[N]->{A[]:N=0}", "[N]->{A[]:N=1}"),
        ("[N]->{A[N]}", "[M]->{A[M]}"),
        ("{[A[i]->B[]]:i>=1}", "{[A[i]->C[]]:i>=1}"),
        ("{A[i]:i=1; B[]}", "{A[i]:i=1; B[]; C[i]:false}"),
    ] {
        compare(a.parse::<Set>()?, b.parse()?)?;
    }
    Ok(())
}

#[test]
fn prepared_relations_compare_whole_pairs_and_all_parameters() -> Result<()> {
    for (a, b) in [
        ("{A[i]->B[i]:0<=i<=3}", "{A[i]->B[3-i]:0<=i<=3}"),
        ("{A[i]->B[0]}", "{A[i]->B[0];A[]->B[i]}"),
        ("{A[i]->B[]:i>=1}", "{A[i]->B[]:i>=0}"),
        ("{A[]->B[]}", "{B[]->A[]}"),
        ("{A[i]->B[floor(i/3)]}", "{A[i]->B[j]:3j<=i<=3j+2}"),
        ("[N]->{A[i]->B[i+N]}", "[N]->{A[i]->B[i-N]}"),
        ("{A[i]->B[i]:i=0}", "{C[]->D[]:false;A[0]->B[0]}"),
    ] {
        compare(a.parse::<Relation>()?, b.parse()?)?;
    }
    Ok(())
}

#[test]
fn equal_objects_with_different_written_bounds_stay_equal_when_prepared() -> Result<()> {
    // A written bound that no point attains must not become the range.
    for (a, b) in [
        ("{A[i]:1<=i<=10 and i%2=0}", "{A[i]:2<=i<=10 and i%2=0}"),
        ("{A[i]:0<=i<=11 and i%2=0}", "{A[i]:0<=i<=10 and i%2=0}"),
        ("{A[i]:1<=i<=11 and i%3=0}", "{A[i]:3<=i<=9 and i%3=0}"),
        ("{A[i]:1<=i<=10 and exists (q: i=2q)}", "{A[i]:2<=i<=10 and i%2=0}"),
        ("{A[i]:1<=i<=10 and 2*floor(i/2)=i}", "{A[2];A[4];A[6];A[8];A[10]}"),
        ("{A[i]:1<=2i<=9}", "{A[i]:1<=i<=4}"),
        ("{A[i]:1<=i<=5; A[i]:4<=i<=10}", "{A[i]:1<=i<=10}"),
        ("{A[i,j]:0<=i<=3 and 1<=j<=9 and j=2i+1}", "{A[i,j]:0<=i<=3 and j=2i+1}"),
    ] {
        assert_eq!(compare(a.parse::<Set>()?, b.parse()?)?, [true; 3], "{a}");
    }
    for (a, b) in [
        ("{A[i]->B[j]:j=2i and 1<=j<=9}", "{A[i]->B[2i]:1<=i<=4}"),
        ("{A[i]->B[j]:0<=i<=3 and 3i<=j<3i+3 and j%3=1}", "{A[i]->B[3i+1]:0<=i<=3}"),
        ("{A[i]->B[floor(i/2)]:1<=i<=6}", "{A[i]->B[j]:1<=i<=6 and 2j<=i<=2j+1}"),
    ] {
        assert_eq!(compare(a.parse::<Relation>()?, b.parse()?)?, [true; 3], "{a}");
    }
    Ok(())
}

#[test]
fn exhausted_preparation_cannot_discard_spaces_or_hide_hard_limits() -> Result<()> {
    let set: Set = "{A[i]:0<=i<=2; B[i]:i>=1}".parse()?;
    let full = set.clone().prepare_comparison(100)?;
    let request = Request::new(Some(100), None);
    request.run(|| {
        let partial = set.clone().prepare_comparison(1)?;
        let skipped = set.clone().prepare_comparison(0)?;
        assert!(partial.is_equal(&full)?);
        assert!(skipped.is_subset(&partial)?);
        assert!(!partial.is_subset(&"{A[i]:0<=i<=2}".parse::<Set>()?.prepare_comparison(20)?)?);
        Ok(())
    })?;
    stops(1, || set.prepare_comparison(100));
    Ok(())
}

#[test]
fn prepared_shifts_reject_repeated_queries_without_proof_work() -> Result<()> {
    let maps = (0..32)
        .map(|shift| {
            format!("{{A[i]->B[i+{shift}]:0<=i<128}}").parse::<Relation>()?.prepare_comparison(100)
        })
        .collect::<Result<Vec<_>>>()?;
    Request::new(Some(0), None).run(|| {
        for map in &maps[1..] {
            assert!(!maps[0].is_equal(map)?);
            assert!(!maps[0].is_subset(map)?);
            assert!(!map.is_subset(&maps[0])?);
        }
        Ok(())
    })
}

/// The proof excludes one residue at a time, so its last search has a quotient per residue.
#[test]
fn block_maps_compare_without_reducing_a_basis_per_residue() -> Result<()> {
    let identity: Relation =
        "[T] -> { [a] -> [a] : exists q : 30q < a <= 30q + 29 and 1 <= a < T and T >= 100 }"
            .parse()?;
    let block: Relation = "[T] -> { [a] -> [b] : exists q : 30q <= a <= b <= 30q + 29 and 0 <= a and b < T and T >= 100 }".parse()?;
    assert_eq!(with_budget(20_000, || identity.is_subset(&block))?, Some(true));
    assert_eq!(with_budget(20_000, || block.is_subset(&identity))?, Some(false));
    Ok(())
}
