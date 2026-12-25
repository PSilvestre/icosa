//! Differential tests of [`Retention`] against the finite reference in `oracle.rs`.
//!
//! Each output, read and allocation has its own scalar space. Composition then never projects a
//! coordinate, and each allocation adds a single interval of cuts to the usage pieces.

mod check;
pub(crate) mod layout;
mod oracle;
mod parametric;
mod search;
mod symbolic;

use icosa::{Int, Name, Point, Relation, Result, Set, Values, algebra::PiecewisePolynomial};
use icosa_planning::retention::{Cut, Peak, Retention, RetentionCheck};
use layout::Layout;
use oracle::{Case, Summary};
use std::str::FromStr;

const LIMIT: usize = 256;

/// Parse `{ a; b; ... }`. The empty union is the default value, not parsed text.
fn union<T: FromStr<Err = icosa::Error> + Default>(
    pieces: impl IntoIterator<Item = String>,
) -> Result<T> {
    let pieces: Vec<_> = pieces.into_iter().collect();
    if pieces.is_empty() {
        Ok(T::default())
    } else {
        format!("{{ {} }}", pieces.join("; ")).parse()
    }
}

/// Output `i` is value `V{i}` acquired by event `P{i}`. Read `j` holds its output with event
/// `R{j}`. Allocation `a` is `A{a}`. Pool `p` is named `pool{p}`. Clock times are the oracle steps.
fn fixture(case: &Case) -> Result<(Relation, Layout)> {
    let outputs = || case.outputs.iter().enumerate();
    let reads = || case.reads.iter().enumerate();
    let allocs = || case.allocs.iter().enumerate();
    let pool = |p: usize| -> Result<_> {
        let members = allocs().filter(|(_, x)| x.pool == p).map(|(a, _)| format!("A{a}[]"));
        Ok((Name::text(&format!("pool{p}")), union(members)?, None))
    };
    let clock = union(
        outputs()
            .map(|(i, o)| format!("P{i}[] -> [{}]", o.step))
            .chain(reads().map(|(j, r)| format!("R{j}[] -> [{}]", r.step))),
    )?;
    let layout = Layout {
        values: union(outputs().map(|(i, _)| format!("V{i}[]")))?,
        acquires: union(outputs().map(|(i, _)| format!("P{i}[] -> V{i}[]")))?,
        holds: union(reads().map(|(j, r)| format!("R{j}[] -> V{}[]", r.output)))?,
        backing: union(outputs().map(|(i, o)| format!("V{i}[] -> A{}[]", o.alloc)))?,
        bytes: union(
            outputs()
                .map(|(i, o)| format!("V{i}[] -> [{}]", case.allocs[o.alloc].size))
                .chain(allocs().map(|(a, x)| format!("A{a}[] -> [{}]", x.size))),
        )?,
        pools: (0..case.pools).map(pool).collect::<Result<_>>()?,
    };
    Ok((clock, layout))
}

/// Allocation indices of a live set at one cut, ascending.
fn allocations(live: &Set, params: &Values) -> Result<Vec<usize>> {
    let index = |p: Point| {
        let name = p.space.name().to_string();
        let parsed = name.strip_prefix('A').and_then(|a| a.parse().ok());
        parsed.filter(|_| p.coordinates.is_empty()).unwrap_or_else(|| panic!("{p:?}"))
    };
    let mut indices: Vec<usize> = live.points(params, LIMIT)?.into_iter().map(index).collect();
    indices.sort_unstable();
    Ok(indices)
}

fn evaluate(bytes: &PiecewisePolynomial, params: &Values) -> Result<u64> {
    Ok(u64::try_from(bytes.evaluate(params)?).expect("nonnegative bytes"))
}

/// Peaks of the concrete sweep, in pool order. A positive peak reports the earliest step at
/// which the symbolic usage reaches it.
fn peaks(retention: &Retention, names: &[Name], bytes: &[Vec<u64>]) -> Result<Vec<u64>> {
    let peaks = match retention.check(&Values::new(), 1, LIMIT)? {
        RetentionCheck::Fits(peaks) => peaks,
        other => panic!("pools without capacity must fit: {other:?}"),
    };
    assert_eq!(peaks.iter().map(|p| p.pool).collect::<Vec<_>>(), names);
    let measured = |(p, peak): (usize, &Peak)| {
        let physical = u64::try_from(peak.physical).expect("peak fits u64");
        if physical > 0
            && let Some(t) = bytes.iter().position(|cut| cut[p] == physical)
        {
            let first = Some(Cut::Time(vec![Int::from(t)]));
            assert_eq!(peak.cut, first, "earliest peak step of {}", peak.pool);
        }
        physical
    };
    Ok(peaks.iter().enumerate().map(measured).collect())
}

// A symbolic maximizer can choose any tied step. Check every part of its
// witness against the reference at the actual step it chose.
fn verify_profile(case: &Case, retention: &Retention, names: &[Name]) -> Result<()> {
    let expected = oracle::expect(case);
    let mut profile = retention.profile(&"{[]}".parse()?, 1)?;
    for (p, &name) in names.iter().enumerate() {
        let peak = profile.peak(name)?.unwrap();
        let t = usize::try_from(&peak.cut[0]).unwrap();
        assert_eq!(peak.bytes, Int::from(expected.peak[p]));
        let live: Vec<_> =
            expected.live[t].iter().copied().filter(|&a| case.allocs[a].pool == p).collect();
        assert_eq!(allocations(&peak.allocations, &Values::new())?, live);
        let holds: Relation = union(case.reads.iter().enumerate().filter_map(|(j, r)| {
            let a = case.outputs[r.output].alloc;
            (r.step >= t && live.contains(&a)).then(|| format!("R{j}[] -> A{a}[]"))
        }))?;
        assert!(peak.holds.is_equal(&holds)?);
        let limit = u128::from(expected.peak[p]);
        if limit > 0 {
            profile.set_capacity(name, Some(limit - 1))?;
            assert!(profile.fitting()?.is_empty()?);
        }
        profile.set_capacity(name, Some(limit))?;
        assert!(!profile.fitting()?.is_empty()?);
    }
    Ok(())
}

/// Live allocations from `live`, bytes per step from `usage`, peaks from `check` and
/// integrated bytes as the sum of usage over all steps.
fn observe(case: &Case) -> Result<Summary> {
    let (clock, layout) = fixture(case)?;
    let names: Vec<_> = layout.pools.iter().map(|pool| pool.0).collect();
    let retention = layout.at(&clock)?;
    verify_profile(case, &retention, &names)?;
    assert_eq!((retention.depth(), retention.missing()), (1, None));
    let cut = Retention::cut_parameters(1).remove(0);
    let at = |t: Int| Values::from([(cut, t)]);
    let live = retention.live(1)?.allocations;
    let live = (0..case.steps).map(|t| allocations(&live, &at(t.into()))).collect::<Result<_>>()?;
    let usage: Vec<_> = names
        .iter()
        .map(|&name| Ok(retention.live(1)?.usage(name)?.physical))
        .collect::<Result<_>>()?;
    for outside in [Int::from(-1), Int::from(case.steps)] {
        for u in &usage {
            assert_eq!(evaluate(u, &at(outside.clone()))?, 0, "no bytes outside the steps");
        }
    }
    let bytes: Vec<Vec<u64>> = (0..case.steps)
        .map(|t| usage.iter().map(|u| evaluate(u, &at(t.into()))).collect::<Result<Vec<_>>>())
        .collect::<Result<_>>()?;
    let peak = peaks(&retention, &names, &bytes)?;
    let time = (0..case.pools).map(|p| bytes.iter().map(|cut| cut[p]).sum()).collect();
    Ok(Summary { live, bytes, peak, time })
}

#[test]
fn retention_matches_the_finite_oracle() {
    for (seed, case) in oracle::cases().iter().enumerate() {
        let observed = observe(case).unwrap_or_else(|e| panic!("seed {seed}: {e}: {case:#?}"));
        assert_eq!(observed, oracle::expect(case), "seed {seed}: {case:#?}");
    }
}
