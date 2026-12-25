use icosa::schedule::Step;
use icosa::schedule::reduction::{Law, Partials, Reduction};
use icosa::{
    Error, Problem, Relation, Result, Schedule, Values,
    schedule::{Notes, Times},
};

const ORDERED: &str = "{ Seed[] -> [0,0,0]; Update[p,i] -> [1,p,i] : 0<=p<3 and 0<=i<2;
    Read[] -> [2,0,0] }";
const WAVES: &str = "{ Seed[] -> [0,0]; Reset[p] -> [0,0]; Update[p,i] -> [1,i];
    Combine[p] -> [2,p]; Read[] -> [3,0] }";

fn fold(law: Law) -> Result<(Reduction, Partials)> {
    let reduction = Reduction {
        operator: "integer_add".into(),
        identity: "zero".into(),
        law,
        seed: "{ Seed[] -> Out[] }".parse()?,
        updates: "{ Update[p,i] -> Out[] : 0<=p<3 and 0<=i<2 }".parse()?,
        final_reads: "{ Read[] -> Out[] }".parse()?,
    };
    let partials = Partials {
        reset: "{ Reset[p] -> Temp[p] : 0<=p<3 }".parse()?,
        updates: "{ Update[p,i] -> Temp[p] : 0<=p<3 and 0<=i<2 }".parse()?,
        combine: "{ Combine[p] -> Temp[p] : 0<=p<3 }".parse()?,
    };
    Ok((reduction, partials))
}

/// One group of levels. Instances with equal times are unordered.
fn banded(p: &Problem, map: &str) -> Result<Schedule> {
    let map = map.parse::<Relation>()?.restrict_domain(p.domain())?;
    Schedule::new(p.clone(), Times::from_maps([&map])?, Notes::default())
}

#[test]
fn private_accumulation_matches_the_seeded_fold() -> Result<()> {
    let map: Relation = ORDERED.parse()?;
    let original = Problem::new(map.domain()?, [])?;
    let (reduction, partials) = fold(Law::Associative)?;
    let checked = reduction.privatize(&original, &map, &partials)?;
    let schedule = banded(&checked, WAVES)?;
    assert!(!schedule.guarantees(&"{ Update[0,0] -> Update[1,0] }".parse()?)?);
    let input = [3, -9, 2, 1, 5, 6];
    let mut temp = [-1; 3];
    let mut out = 0;
    let mut observed = None;
    let trace = schedule.instantiate(&Values::new(), 64)?;
    for point in trace.plan().0.iter().flat_map(Step::points) {
        let index = |axis: usize| usize::try_from(&point.coordinates[axis]).unwrap();
        match point.space.name().to_string().as_str() {
            "Seed" => out = 7,
            "Reset" => temp[index(0)] = 0,
            "Update" => temp[index(0)] += input[2 * index(0) + index(1)],
            "Combine" => out += temp[index(0)],
            "Read" => observed = Some(out),
            _ => panic!("unexpected statement"),
        }
    }
    assert_eq!(observed, Some(7 + input.iter().sum::<i32>()));
    for (from, to) in [
        ("[0,0]", "[1,0]"),
        ("[1,i]", "[1,0]"),
        ("[2,p]", "[2,0]"),
        ("[2,p]", "[2,-p]"),
        ("[3,0]", "[2,1]"),
    ] {
        let wrong = banded(&checked, &WAVES.replace(from, to));
        assert!(matches!(wrong, Err(Error::Violation { .. })));
    }
    Ok(())
}

#[test]
fn regrouping_and_permutation_are_distinct_permissions() -> Result<()> {
    let map: Relation = ORDERED.replace("[1,p,i]", "[1,i,p]").parse()?;
    let original = Problem::new(map.domain()?, [])?;
    let (mut reduction, partials) = fold(Law::default())?;
    assert!(reduction.privatize(&original, &ORDERED.parse()?, &partials).is_err());
    reduction.law = Law::Associative;
    assert!(reduction.privatize(&original, &map, &partials).is_err());
    reduction.law = Law::CommutativeMonoid;
    banded(&reduction.privatize(&original, &map, &partials)?, WAVES)?;
    Ok(())
}

#[test]
fn reject_observation_before_completion_and_incomplete_groups() -> Result<()> {
    let map: Relation = ORDERED.parse()?;
    let original = Problem::new(map.domain()?, [])?;
    let (reduction, mut partials) = fold(Law::CommutativeMonoid)?;
    let early = ORDERED.replace("[2,0,0]", "[0,1,0]").parse()?;
    assert!(reduction.privatize(&original, &early, &partials).is_err());
    partials.combine = "{ Combine[p] -> Temp[p] : 0<=p<2 }".parse()?;
    assert!(reduction.privatize(&original, &map, &partials).is_err());
    partials.combine = "{ Combine[p] -> Temp[p%3] : 0<=p<4 }".parse()?;
    assert!(reduction.privatize(&original, &map, &partials).is_err());
    partials.combine = "{ Combine[] -> Out[] }".parse()?;
    partials.reset = "{ Reset[] -> Out[] }".parse()?;
    partials.updates = reduction.updates.clone();
    assert!(reduction.privatize(&original, &map, &partials).is_err());
    Ok(())
}

#[test]
fn explicit_order_survives_privatization() -> Result<()> {
    let map: Relation = ORDERED.parse()?;
    let rule = icosa::Rule::before("publish", "{ Update[0,0] -> Update[1,0] }".parse()?);
    let original = Problem::new(map.domain()?, [rule])?;
    let (reduction, partials) = fold(Law::CommutativeMonoid)?;
    let checked = reduction.privatize(&original, &map, &partials)?;
    assert!(matches!(
        banded(&checked, WAVES),
        Err(Error::Violation(w)) if w.rule == Some("publish".into())
    ));
    Ok(())
}
