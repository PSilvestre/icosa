use super::{Error, Int, Result, Set, Values, check_maxima, check_moments};
use crate::grid;

#[test]
fn overlapping_congruences_cover_one_shifted_lattice() -> Result<()> {
    let rows = (1..72)
        .step_by(3)
        .map(|r| (r, 72))
        .chain([(4, 144), (73, 144)])
        .map(|(r, d)| format!("T[x,y]:-2<=x<=N and -1<=y<=N and (x+2*y-{r})%{d}=0"))
        .collect::<Vec<_>>();
    let set = format!("[N]->{{{}}}", rows.join(";")).parse()?;
    check_moments(&set, &[&[], &[0, 1]], (-3..=12).map(|n| [("N", n)]), |[n]| {
        grid([-2..=n, -1..=n], |[x, y]| (x + 2 * y - 1) % 3 == 0)
    })
}

#[test]
fn a_missing_residue_or_stricter_guard_leaves_a_hole() -> Result<()> {
    for last in ["", "; T[x,y]:0<=x<6 and 0<=y<2 and (x+y-4)%6=0"] {
        let set: Set = format!(
            "{{T[x,y]:0<=x<6 and 0<=y<6 and (x+y)%6=0;
               T[x,y]:0<=x<6 and 0<=y<6 and (x+y-2)%6=0{last}}}"
        )
        .parse()?;
        let p = Values::new();
        let count = set.cardinality()?;
        assert_eq!(count.evaluate(&p)?, Int::from(set.points(&p, 36)?.len()));
    }
    Ok(())
}

#[test]
fn maximize_independent_high_degree_sums_on_infinite_domains() -> Result<()> {
    check_maxima([
        ("[M,N]->{A[M,M,M,-M]; B[N,N,N,-N]; C[1,1,1,53]}", &[0, 1, 2, 3], Ok(53)),
        ("[M,N]->{A[M,M,M,-M]; B[N,N,N,N]}", &[0, 1, 2, 3], Err(Error::Unbounded)),
    ])
}

#[test]
fn maximum_respects_indirectly_coupled_guards() -> Result<()> {
    for bound in 1_i64..=8 {
        let guard = format!("0<=M<=K<={bound}-N and N>=0");
        let set = format!("[M,N,K]->{{A[M]:{guard}; B[N]:{guard}}}");
        let points = grid([0..=bound, 0..=bound, 0..=bound], |[k, m, n]| m <= k && k + n <= bound);
        let best = points.iter().map(|[_, m, n]| m.pow(3) + n.pow(3)).max().unwrap();
        check_maxima([(&set, &[0, 0, 0], Ok(best.into()))])?;
    }
    Ok(())
}
