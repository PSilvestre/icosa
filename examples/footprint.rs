//! Run with tools/bench/footprint.py. Prepared inputs outlive each measurement.
use icosa::{Affine, Int, Name, Relation, Space};
use std::hint::black_box;
use std::mem::{align_of, size_of};

#[cfg(not(feature = "allocation-metrics"))]
fn measure<T: Clone>(case: &str, batch: usize, construct: impl Fn() -> T) {
    fn timed(op: impl FnOnce()) -> u128 {
        let start = std::time::Instant::now();
        op();
        start.elapsed().as_nanos()
    }

    // Keep the buffers across samples. Drop clones first to isolate final release.
    let mut originals = Vec::with_capacity(batch);
    let mut copies = Vec::with_capacity(batch);
    let mut sample = || {
        let build = timed(|| originals.extend(std::iter::repeat_with(&construct).take(batch)));
        black_box(&originals);
        let clone = timed(|| copies.extend_from_slice(&originals));
        black_box(&copies);
        [build, clone, timed(|| copies.clear()), timed(|| originals.clear())]
    };
    sample();
    let samples: [_; 11] = std::array::from_fn(|_| sample());
    for (i, phase) in ["construct", "clone", "drop_clone", "drop_original"].iter().enumerate() {
        let ns = samples.map(|times| times[i]);
        println!(r#"{{"case":"{case}","phase":"{phase}","batch":{batch},"batch_ns":{ns:?}}}"#);
    }
}

#[cfg(feature = "allocation-metrics")]
#[global_allocator]
static ALLOCATOR: &stats_alloc::StatsAlloc<std::alloc::System> = &stats_alloc::INSTRUMENTED_SYSTEM;

#[cfg(feature = "allocation-metrics")]
fn measure<T: Clone>(case: &str, _batch: usize, construct: impl Fn() -> T) {
    drop(black_box(construct()));
    let mut region = stats_alloc::Region::new(ALLOCATOR);
    let original = black_box(construct());
    let build = region.change_and_reset();
    let copy = black_box(original.clone());
    let clone = region.change_and_reset();
    drop(copy);
    drop(original);
    let release = region.change();
    let retained = build.bytes_allocated - build.bytes_deallocated;
    let extra = clone.bytes_allocated - clone.bytes_deallocated;
    assert_eq!(retained + extra + release.bytes_allocated, release.bytes_deallocated);
    for (phase, stats, live) in [("construct", build, retained), ("clone", clone, extra)] {
        let bytes = stats.bytes_allocated;
        println!(r#"{{"case":"{case}","phase":"{phase}","allocated":{bytes},"retained":{live}}}"#);
    }
}

fn layout<T>(name: &str) {
    let size = size_of::<T>();
    let align = align_of::<T>();
    println!(r#"{{"type":"{name}","size":{size},"align":{align}}}"#);
}

fn row(width: u32) -> Affine {
    (0..width).fold(Affine::default(), |sum, i| sum + Affine::parameter(Name::number(i)))
}

fn shape() -> Space {
    let leaf = |name: &str| Space::tuple(name, 1).unwrap();
    (0..64).fold(leaf("A"), |left, _| Space::pair("Pair", left, leaf("B")).unwrap())
}

fn pieces() -> icosa::Result<Vec<Relation>> {
    (0..512).map(|i| format!("{{ A{i}[x] -> B[x+1] : 0 <= x < 8 }}").parse()).collect()
}

#[cfg(feature = "allocation-metrics")]
fn local_names() -> icosa::Result<()> {
    let inputs: Vec<_> = (0..4096).map(|i| format!("{{ A[local{i}+1] -> B[local{i}] }}")).collect();
    drop("{ A[i+1] -> B[i] }".parse::<Relation>()?);
    let region = stats_alloc::Region::new(ALLOCATOR);
    for input in &inputs {
        drop(black_box(input.parse::<Relation>()?));
    }
    let stats = region.change();
    let retained = stats.bytes_allocated - stats.bytes_deallocated;
    let bytes = stats.bytes_allocated;
    println!(
        r#"{{"case":"locals_4096","phase":"drop_original","allocated":{bytes},"retained":{retained}}}"#
    );
    Ok(())
}

fn main() -> icosa::Result<()> {
    #[cfg(feature = "allocation-metrics")]
    local_names()?;
    if !cfg!(feature = "allocation-metrics") {
        layout::<Int>("Int");
        layout::<Affine>("Affine");
        layout::<Space>("Space");
        layout::<Relation>("Relation");
    }
    for width in [1, 2, 3, 32] {
        measure(&format!("row_{width}"), 512, || row(width));
    }
    measure("wrapped_64", 128, shape);
    let inputs = pieces()?;
    measure("union_512", 8, || Relation::union_all(&inputs));
    Ok(())
}

#[test]
fn updating_a_cloned_row_preserves_the_original_coefficients() {
    let first = |a: &Affine| a.parameters().next().map(|(name, k)| (name, k.clone()));
    for width in [1, 2, 3, 32] {
        let original = row(width);
        let changed = original.clone() + Affine::parameter(Name::number(0));
        assert_eq!(original.parameters().count(), width as usize);
        assert_eq!(first(&original), Some((Name::number(0), Int::from(1))));
        assert_eq!(first(&changed), Some((Name::number(0), Int::from(2))));
    }
}

#[test]
fn clones_keep_wrapping_and_union_spaces_after_release() -> icosa::Result<()> {
    let original = shape();
    let copy = original.clone();
    drop(original);
    assert_eq!(copy.arity(), 65);
    assert_eq!(copy, shape());

    let union = Relation::union_all(&pieces()?);
    let copy = union.clone();
    drop(union);
    assert_eq!(copy.basic_views().len(), 512);
    assert_eq!(copy.piece_count(), 512);
    Ok(())
}
