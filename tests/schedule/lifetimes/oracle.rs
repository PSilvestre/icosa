//! Independent finite reference for memory lifetimes, used for differential tests.
//!
//! Each cut is one event step lasting one time unit. An allocation is reserved at its first
//! producing step and stays live through its last completed use, inclusive. Producing any
//! aliasing output and reading any output are uses, so an allocation without readers occupies
//! its pool only at reservation (scratch). Bytes count once per physical allocation.

const SIZES: [u64; 6] = [1, 2, 3, 5, 8, 13];
const MUL: u64 = 6_364_136_223_846_793_005;
const INC: u64 = 1_442_695_040_888_963_407;

/// Physical allocation of `size` bytes in `pool`.
#[derive(Clone, Debug)]
pub(super) struct Alloc {
    pub(super) pool: usize,
    pub(super) size: u64,
}

/// Output produced at `step` and backed by `alloc`. Outputs sharing `alloc` alias.
#[derive(Clone, Debug)]
pub(super) struct Output {
    pub(super) step: usize,
    pub(super) alloc: usize,
}

/// Use of `output` that completes at `step`.
#[derive(Clone, Debug)]
pub(super) struct Read {
    pub(super) step: usize,
    pub(super) output: usize,
}

#[derive(Clone, Debug)]
pub(super) struct Case {
    pub(super) steps: usize,
    pub(super) pools: usize,
    pub(super) allocs: Vec<Alloc>,
    pub(super) outputs: Vec<Output>,
    pub(super) reads: Vec<Read>,
}

/// `live[cut]` lists allocation indices in ascending order. `bytes[cut][pool]` sums them.
/// `peak[pool]` is the maximum and `time[pool]` the sum of `bytes` over all cuts.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Summary {
    pub(super) live: Vec<Vec<usize>>,
    pub(super) bytes: Vec<Vec<u64>>,
    pub(super) peak: Vec<u64>,
    pub(super) time: Vec<u64>,
}

pub(super) fn expect(case: &Case) -> Summary {
    let spans: Vec<_> = (0..case.allocs.len()).map(|a| span(case, a)).collect();
    let alive = |t: usize, a: usize| spans[a].is_some_and(|(p, l)| p <= t && t <= l);
    let live: Vec<Vec<usize>> =
        (0..case.steps).map(|t| (0..spans.len()).filter(|&a| alive(t, a)).collect()).collect();
    let bytes: Vec<Vec<u64>> =
        live.iter().map(|cut| (0..case.pools).map(|p| used(case, cut, p)).collect()).collect();
    let column = |pool: usize| bytes.iter().map(move |cut| cut[pool]);
    let peak = (0..case.pools).map(|p| column(p).max().unwrap_or(0)).collect();
    let time = (0..case.pools).map(|p| column(p).sum()).collect();
    Summary { live, bytes, peak, time }
}

/// Bytes of `pool` held by the allocations live at `cut`.
fn used(case: &Case, cut: &[usize], pool: usize) -> u64 {
    cut.iter().map(|&a| &case.allocs[a]).filter(|a| a.pool == pool).map(|a| a.size).sum()
}

/// Reservation and last use of `alloc`, found by iterating its outputs and matching readers.
fn span(case: &Case, alloc: usize) -> Option<(usize, usize)> {
    let outputs = || case.outputs.iter().enumerate().filter(move |(_, o)| o.alloc == alloc);
    let reserve = outputs().map(|(_, o)| o.step).min()?;
    let reads = outputs().flat_map(|(i, _)| case.reads.iter().filter(move |r| r.output == i));
    let last = outputs().map(|(_, o)| o.step).chain(reads.map(|r| r.step)).max()?;
    Some((reserve, last))
}

/// Deterministic tiny cases: two pools, several outputs per step, aliases, fanout and delays.
pub(super) fn cases() -> Vec<Case> {
    (0..256).map(generate).collect()
}

struct Rng(u64);

impl Rng {
    fn pick(&mut self, n: usize) -> usize {
        self.0 = self.0.wrapping_mul(MUL).wrapping_add(INC);
        usize::try_from(self.0 >> 33).unwrap_or_default() % n
    }
}

fn generate(seed: u64) -> Case {
    let mut rng = Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1);
    let (steps, pools) = (2 + rng.pick(5), 1 + rng.pick(2));
    let mut case = Case { steps, pools, allocs: vec![], outputs: vec![], reads: vec![] };
    for alloc in 0..=rng.pick(4) {
        case.allocs.push(Alloc { pool: rng.pick(pools), size: SIZES[rng.pick(SIZES.len())] });
        let step = rng.pick(steps);
        case.outputs.push(Output { step, alloc });
        if rng.pick(3) == 0 {
            case.outputs.push(Output { step: step + rng.pick(steps - step), alloc });
        }
    }
    add_reads(&mut rng, &mut case);
    case
}

/// Adds up to two readers per output, each one to three steps after its producer.
fn add_reads(rng: &mut Rng, case: &mut Case) {
    for (output, o) in case.outputs.iter().enumerate() {
        for _ in 0..rng.pick(3) {
            let step = o.step + 1 + rng.pick(3);
            if step < case.steps {
                case.reads.push(Read { step, output });
            }
        }
    }
}

#[test]
fn oracle_counts_aliases_once_and_scratch_at_reservation() {
    let (a, o, r) = (
        |pool, size| Alloc { pool, size },
        |step, alloc| Output { step, alloc },
        |step, output| Read { step, output },
    );
    let case = Case {
        steps: 4,
        pools: 2,
        allocs: vec![a(0, 5), a(1, 3), a(0, 2)],
        outputs: vec![o(0, 0), o(1, 0), o(1, 1), o(2, 2)],
        reads: vec![r(1, 0), r(3, 1), r(3, 1)],
    };
    let expected = Summary {
        live: vec![vec![0], vec![0, 1], vec![0, 2], vec![0]],
        bytes: vec![vec![5, 0], vec![5, 3], vec![7, 0], vec![5, 0]],
        peak: vec![7, 3],
        time: vec![22, 3],
    };
    assert_eq!(expect(&case), expected);
}

#[test]
fn generated_cases_cover_each_feature() {
    let all = cases();
    let any = |f: &dyn Fn(&Case) -> bool| assert!(all.iter().any(f));
    any(&|c| (0..c.pools).any(|p| c.allocs.iter().all(|a| a.pool != p)));
    any(&|c| c.pools == 2 && (0..2).all(|p| c.allocs.iter().any(|a| a.pool == p)));
    any(&|c| c.outputs.windows(2).any(|w| w[0].alloc == w[1].alloc && w[0].step < w[1].step));
    any(&|c| c.reads.windows(2).any(|w| w[0].output == w[1].output && w[0].step != w[1].step));
    any(&|c| c.reads.iter().any(|r| r.step > c.outputs[r.output].step + 1));
    any(&|c| {
        let size = |o: &Output| c.allocs[o.alloc].size;
        let outs = &c.outputs;
        outs.iter().any(|x| outs.iter().any(|y| x.step == y.step && size(x) != size(y)))
    });
    any(&|c| {
        let unread = |i| c.reads.iter().all(|r: &Read| r.output != i);
        (0..c.allocs.len())
            .any(|a| c.outputs.iter().enumerate().all(|(i, o)| o.alloc != a || unread(i)))
    });
}
