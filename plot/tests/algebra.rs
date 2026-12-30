use icosa::{Relation, Set, Values, algebra::Demand};
use icosa_plot::{Error, Figure, Result, arrows, demand, domain, relation};

#[test]
fn lattice_preserves_holes_signs_and_congruences() -> Result<()> {
    let set = "{ A[i,j] : -1<=i<=1 and -1<=j<=1 and (i!=0 or j!=0); B[i] : -3<=i<=3 and i%2=0 }"
        .parse()?;
    let svg = domain(&set, &Values::new(), 11)?.svg();
    assert!(svg.contains("8 members"));
    assert!(svg.contains("3 members"));
    assert!(svg.contains("A[-1,1]"));
    assert!(!svg.contains("A[0,0]"));
    assert!(svg.contains("B[-2]"));
    assert!(!svg.contains("B[-1]"));
    Ok(())
}

#[test]
fn full_tuples_survive_large_offsets_and_extra_dimensions() -> Result<()> {
    let set = "{ P[184467440737095516160]; Q[0,0,1]; Q[0,0,2] }".parse()?;
    let svg = domain(&set, &Values::new(), 3)?.svg();
    for label in ["P[184467440737095516160]", "Q[0,0,1]", "Q[0,0,2]"] {
        assert!(svg.contains(label));
    }
    Ok(())
}

#[test]
fn clipping_the_source_preserves_unmapped_points_and_multiplicity() -> Result<()> {
    let map: Relation = "{ S[i] -> T[i%2] : i!=3 }".parse()?;
    let original = "{ S[i] : 0<=i<=3; X[9] }".parse()?;
    let values = Values::new();
    let svg = relation(&map, Some(&original), &values, 5)?.svg();
    assert!(svg.contains("Transformation"));
    assert!(svg.contains("3 pairs"));
    assert!(svg.contains("S[3]"));
    assert!(!svg.contains("X[9]"));
    assert!(svg.contains("S[0] → T[0]"));
    assert!(svg.contains("S[2] → T[0]"));
    assert!(svg.contains("Preimage size"));
    Ok(())
}

#[test]
fn conservative_demand_never_labels_candidates_required() -> Result<()> {
    let declared: Set = "{ A[i]:0<=i<10; B[i]:0<=i<10 }".parse()?;
    let reads = "{ A[i]->A[i-1]; A[i]->B[i]:i%2=0 }".parse()?;
    let graph = Demand::new(&declared, &reads)?;
    let seeds = "{ A[3] }".parse()?;
    let values = Values::new();
    let widened = graph.solve(&seeds, 0)?;
    let svg = demand(&widened, Some(&declared), &values, 20)?.svg();
    assert!(svg.contains("unknown"));
    assert!(svg.contains("conservative cover"));
    assert!(svg.contains("5 eliminated"));
    assert!(!svg.contains("required"));
    let exact = graph.solve(&seeds, 10_000)?;
    let svg = demand(&exact, Some(&declared), &values, 20)?.svg();
    assert!(svg.contains("4 required"));
    assert!(svg.contains("6 eliminated"));
    assert!(demand(&exact, Some(&seeds), &values, 20).is_err());
    Ok(())
}

#[test]
fn refuse_partial_or_unbound_views() -> Result<()> {
    let set = "[n] -> { A[i] : 0<=i<n }".parse()?;
    let values = Values::new();
    assert!(matches!(domain(&set, &values, 8), Err(Error::Engine(_))));
    assert!(matches!(domain(&set, &values, 0), Err(Error::Invalid(_))));
    let map = "{ A[0] -> B[i] : 0<=i<=3 }".parse()?;
    assert!(matches!(relation(&map, None, &values, 3), Err(Error::Engine(_))));
    assert!(matches!(relation(&map, None, &values, 513), Err(Error::Invalid(_))));
    Ok(())
}

#[test]
fn parameterized_skew_preserves_correspondence() -> Result<()> {
    let source = "[n] -> { A[i,j] : 0<=i<n and 0<=j<n }".parse()?;
    let skew = "{ A[i,j] -> B[i,i+j] }".parse()?;
    let params = Values::from([("n".into(), 2.into())]);
    let view = relation(&skew, Some(&source), &params, 4)?;
    let svg = view.svg();
    assert!(svg.contains("Transformation"));
    assert!(svg.contains("4 pairs"));
    assert!(svg.contains("A[1,1] → B[1,2]"));
    assert!(!svg.contains("B[1,0]"));
    Ok(())
}

#[test]
fn long_names_give_way_before_coordinates() -> Result<()> {
    let set = "{ PreconditionedConjugateGradientResidual[i,j,k] : 0<=i<2 and j=0 and k=7 }";
    let map = "{ PreconditionedConjugateGradientResidual[i,j,k] -> OutputAccumulatorBuffer[i] }";
    let (set, map) = (set.parse()?, map.parse::<Relation>()?);
    let svg = relation(&map, Some(&set), &Values::new(), 4)?.svg();
    for coordinates in ["…[0,0,7]<", "…[1,0,7]<"] {
        assert_eq!(svg.matches(coordinates).count(), 1, "{coordinates}");
    }
    Ok(())
}

#[test]
fn a_transformation_names_both_spaces() -> Result<()> {
    let map = "{ A[i] -> B[i+1] : 0<=i<3 }".parse()?;
    let svg = relation(&map, None, &Values::new(), 3)?.svg();
    assert!(svg.contains("Source   /   A"));
    assert!(svg.contains("Image   /   B"));
    Ok(())
}

#[test]
fn arrows_keep_isolated_points_and_name_what_they_omit() -> Result<()> {
    let points: Set = "{ T[i,j] : 0<=i<=1 and -1<=j<=0 }".parse()?;
    let flow: Relation = "{ T[i,j] -> T[i+1,j-1] }".parse()?;
    let back: Relation = "{ T[1,-1] -> T[0,0] }".parse()?;
    let values = Values::new();
    let svg = arrows(&points, &[("flow", &flow), ("back", &back)], &values, 4)?.svg();
    assert_eq!(svg.matches("data-key=").count(), 4);
    assert_eq!(svg.matches("data-from=").count(), 2);
    assert!(svg.contains("<title>T[0,0] → T[1,-1]</title>"));
    assert!(svg.contains("<title>T[1,-1] → T[0,0]</title>"));
    assert!(svg.contains(">flow<") && svg.contains(">back<"));
    assert!(svg.contains("Pairs that leave these points are not shown."));

    let none: Relation = "{ }".parse()?;
    let svg = arrows(&points, &[("violated", &none)], &values, 4)?.svg();
    assert_eq!(svg.matches("data-key=").count(), 4);
    assert!(!svg.contains("data-from=") && !svg.contains("not shown"));
    Ok(())
}

#[test]
fn arrows_refuse_what_they_cannot_draw() -> Result<()> {
    let values = Values::new();
    let refused = |points: &str, relation: &str| -> Result<String> {
        let (points, relation) = (points.parse()?, relation.parse()?);
        Ok(arrows(&points, &[("r", &relation)], &values, 16).unwrap_err().to_string())
    };
    assert!(refused("{ A[0]; B[0] }", "{ A[0] -> B[0] }")?.contains("one space"));
    assert!(refused("{ A[i,j,k] : 0<=i,j,k<2 }", "{ }")?.contains("one or two coordinates"));
    assert!(refused("{ A[0] }", "{ A[i] -> A[i] }")?.contains("A[0] to itself"));
    Ok(())
}

#[test]
fn a_single_grid_is_cropped_and_a_stack_is_not() -> Result<()> {
    let grid = domain(&"{ A[i] : 0<=i<3 }".parse()?, &Values::new(), 3)?;
    let height = grid.height();
    assert!(!grid.svg().contains(r#"width="900""#));
    assert!(Figure::stack(vec![grid.clone()])?.svg().contains(&format!(r#"height="{height}""#)));
    let stack = Figure::stack(vec![grid.clone(), grid])?;
    assert!(stack.svg().contains(r#"width="900""#));
    assert!(stack.height() > 2 * height);
    Ok(())
}
