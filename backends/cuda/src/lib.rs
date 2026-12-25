//! Lower checked single-statement schedules to ordered CUDA launches.
//! The closed set of bodies fixes both the effects and the emitted operations.
use icosa::schedule::Entry;
use icosa::{
    Accesses, Affine, Error, Problem, Relation, Result, Schedule, Set, Space,
    schedule::{Level, LoopIndex, Notes, Times},
};

/// Total operations on signed 32-bit cells.
#[derive(Clone, Copy, Debug)]
pub enum Op {
    Min,
    Max,
    Xor,
}

/// Each instance writes exactly one result.
#[derive(Clone, Copy, Debug)]
pub enum Body {
    /// S[i] computes op(input[i], constant).
    Map(Op, i32),
    /// S[i,j] copies input[i] on the diagonal. Otherwise combine
    /// the intervals [i+1,j] and [i,j-1], in that order.
    Range(Op),
}

/// One device allocation measured in i32 elements. Input occupies [0,n).
/// Output begins at `output` and uses row stride `pitch` for two indices.
#[derive(Clone, Copy, Debug)]
pub struct Layout {
    pub n: u32,
    pub output: u64,
    pub pitch: u32,
    pub elements: u64,
}

#[derive(Clone, Copy, Debug)]
pub struct Launch {
    pub wave: u32,
    pub blocks: u32,
    pub threads: u32,
}

/// A complete checked mapping. All launches use the same CUDA stream.
#[derive(Debug)]
pub struct Program {
    body: Body,
    layout: Layout,
    waves: u32,
    threads: u32,
}

/// The offsets in `(i,j)` of the cells that an off-diagonal instance combines, in order.
const INPUTS: [(i64, i64); 2] = [(1, 0), (0, -1)];

impl Layout {
    fn check(&self, body: Body) -> Result<()> {
        let n = u64::from(self.n);
        let rows = match body {
            Body::Map(..) => 0,
            Body::Range(_) if self.pitch >= self.n => n.saturating_sub(1),
            Body::Range(_) => return Err(Error::Invalid("output rows may overlap".into())),
        };
        // n and pitch are 32-bit, so the exclusive extent fits in u64.
        let extent = rows * u64::from(self.pitch) + n;
        if self.output < n
            || self.elements > i64::MAX.unsigned_abs() / 4
            || self.output > self.elements
            || extent > self.elements - self.output
        {
            return Err(Error::Invalid("overlapping or out-of-bounds CUDA buffers".into()));
        }
        Ok(())
    }
}

impl Body {
    fn check(self, problem: &Problem, n: u32) -> Result<()> {
        // Original execution runs rows in descending i and columns in ascending j.
        // On the device, equal waves can execute in either order.
        let (instances, reads, writes, original, arity, wave) = match self {
            Self::Map(..) => (
                format!("S[i] : 0 <= i < {n}"),
                "{ S[i] -> X[i] }".to_owned(),
                "{ S[i] -> Y[i] }",
                "{ S[i] -> [i] }",
                1,
                Affine::default(),
            ),
            Self::Range(_) => (
                format!("S[i,j] : 0 <= i <= j < {n}"),
                format!(
                    "{{ S[i,j] -> X[i] : i = j; {} }}",
                    INPUTS.map(|(i, j)| format!("S[i,j] -> Y[i{i:+},j{j:+}] : i < j")).join("; ")
                ),
                "{ S[i,j] -> Y[i,j] }",
                "{ S[i,j] -> [-i,j] }",
                2,
                LoopIndex::Coordinate(1).affine() - LoopIndex::Coordinate(0).affine(),
            ),
        };
        let domain: Set = format!("{{ {instances} }}").parse()?;
        if !problem.domain().is_equal(&domain)? {
            return Err(Error::Invalid(
                "CUDA mapping must cover exactly the statement domain".into(),
            ));
        }
        if n == 0 {
            return Ok(());
        }
        let scoped = |text: &str| text.parse::<Relation>()?.restrict_domain(&domain);
        let writes = scoped(writes)?;
        let accesses = Accesses {
            reads: scoped(&reads)?,
            entry: format!("{{ X[i] : 0 <= i < {n} }}").parse()?,
            exit: writes.range()?,
            must_writes: writes,
            ..Accesses::default()
        };
        let facts = accesses.analyze(&domain, &Times::from_maps([&scoped(original)?])?)?;
        let wave = Level { value: wave, divisor: 1.into(), unordered: false };
        let entry = Entry::new(Space::tuple("S", arity)?, &domain, vec![wave], vec![], 1)?;
        let schedule = Schedule::new(problem.clone(), Times::new([entry])?, Notes::default())?;
        facts.check(&schedule)
    }

    fn statement(self, pitch: u32) -> (&'static str, String, String) {
        let (op, [a, b], index) = match self {
            Self::Map(op, c) => (op, ["arena[i]".into(), format!("(int)({c}LL)")], "i".into()),
            Self::Range(op) => {
                let cell = |(i, j): (i64, i64)| format!("out[k {:+}]", i * i64::from(pitch) + j);
                (op, INPUTS.map(cell), format!("i * {pitch}u + i + wave"))
            }
        };
        let expr = match op {
            Op::Min => "a < b ? a : b",
            Op::Max => "a > b ? a : b",
            Op::Xor => "a ^ b",
        };
        let base = match self {
            Self::Map(..) => "",
            Self::Range(_) => "if (wave == 0) { out[k] = arena[i]; return; }",
        };
        (base, index, format!("const int a = {a}, b = {b};\n    out[k] = {expr};"))
    }
}

impl Program {
    /// Enforce all caller rules in the wave order, with no lane tie-break.
    pub fn lower(problem: &Problem, body: Body, layout: Layout, threads: u32) -> Result<Self> {
        layout.check(body)?;
        if !(1..=1024).contains(&threads) || layout.n.div_ceil(threads) > i32::MAX.unsigned_abs() {
            return Err(Error::Invalid("invalid CUDA launch dimensions".into()));
        }
        body.check(problem, layout.n)?;
        let waves = match body {
            Body::Map(..) => layout.n.min(1),
            Body::Range(_) => layout.n,
        };
        Ok(Self { body, layout, waves, threads })
    }

    /// The launch sequence for clients loading the kernel directly.
    pub fn launches(&self) -> impl Iterator<Item = Launch> + '_ {
        (0..self.waves).map(|wave| Launch {
            wave,
            blocks: (self.layout.n - wave).div_ceil(self.threads),
            threads: self.threads,
        })
    }

    /// CUDA translation unit with kernel and asynchronous host wrapper.
    /// NVRTC sees only the kernel. Use the wrapper or follow `launches()`
    /// exactly with the same arena and stream.
    pub fn source(&self) -> String {
        let Layout { n, output, pitch, elements } = self.layout;
        let (base, index, statement) = self.body.statement(pitch);
        let waves = self.waves;
        let threads = self.threads;
        format!(
            r#"extern "C" __global__ void icosa_step(int *arena, unsigned wave) {{
    const unsigned long long i = (unsigned long long)blockIdx.x * blockDim.x + threadIdx.x;
    if (wave >= {waves}u || i >= {n}u - wave) return;
    int *out = arena + {output}ULL;
    const unsigned long long k = {index};
    {base}
    {statement}
}}

#if defined(__CUDACC__) && !defined(__CUDACC_RTC__)
#include <cuda_runtime.h>
extern "C" cudaError_t icosa_launch(int *arena, unsigned long long elements, cudaStream_t stream) {{
    if (elements < {elements}ULL || (!arena && {waves}u)) return cudaErrorInvalidValue;
    for (unsigned w = 0; w < {waves}u; ++w) {{
        unsigned blocks = ({n}u - w + {threads}ULL - 1) / {threads}u;
        icosa_step<<<blocks, {threads}, 0, stream>>>(arena, w);
        cudaError_t result = cudaGetLastError();
        if (result != cudaSuccess) return result;
    }}
    return cudaSuccess;
}}
#endif
"#
        )
    }
}
