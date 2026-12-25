use icosa::{Builder, Expr, Relation, Request, Result, Set, algebra::tuple};

#[test]
fn successors_within_a_clipped_block_have_no_global_upper_bound() -> Result<()> {
    let points: Set = "[T] -> { [t] : 0 <= t < T and T >= 100 }".parse()?;
    let [t, s, end] = ["t", "s", "T"].map(Expr::var);
    let block_end = t.clone().floor_div(40) * 40 + 40;
    let window = Builder::new(["T"])?
        .relation(tuple("", [&t]), tuple("", [&s]), [s.ge(&t), s.lt(block_end.min(&end))])?
        .restrict_domain(&points)?
        .restrict_range(&points)?
        .simplify()?;
    let domain = window.domain()?;
    let prev: Relation = "{ [t] -> [s] : s = t - 1 }".parse()?;
    let next = prev.restrict(&domain, &domain)?.reverse();
    let ready = window.intersection(&next)?.domain()?;
    let range = Request::new(Some(4096), None).run(|| ready.axis_range(0))?;
    assert_eq!(range, Some((Some(0.into()), None)));
    Ok(())
}

#[test]
fn a_rational_ray_requires_an_integer_witness_in_its_own_piece() -> Result<()> {
    // Both indices must lie in the same block, but the boundary T
    // separates their block ends. Fractional quotients can straddle T.
    let empty: Set = "[T] -> { [t] : T >= 100 and 0 <= t < T-1 and
        t+1 < 40*floor(t/40)+40 and 40*floor(t/40)+40 <= T < 40*floor((t+1)/40)+40 }"
        .parse()?;
    let single: Set = "{ [7] }".parse()?;
    let union = empty.union(&single);
    Request::new(Some(4096), None).run(|| {
        assert_eq!(empty.axis_range(0)?, None);
        assert_eq!(union.axis_range(0)?, Some((Some(7.into()), Some(7.into()))));
        Ok(())
    })
}
