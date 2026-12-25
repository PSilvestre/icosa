use icosa::{Error, Problem, Result};
use icosa_cuda::{Body, Layout, Op, Program};
use std::fmt::Write;
use std::process::Command;

const INPUT: [i32; 8] = [3, 1, 8, 2, 5, 7, 9, 4];
const LAYOUT: Layout = Layout { n: 8, output: 9, pitch: 10, elements: 90 };
const TRIANGLE: &str = "domain = { S[i,j] : 0 <= i <= j < 8 }";

#[test]
fn launch_order_is_the_only_synchronization() -> Result<()> {
    for rule in ["lane = { S[0,2] -> S[1,3] }", "backwards = { S[1,3] -> S[1,1] }"] {
        let p = format!("{TRIANGLE}\n{rule}").parse()?;
        assert!(matches!(
            Program::lower(&p, Body::Range(Op::Max), LAYOUT, 4),
            Err(Error::Violation { .. })
        ));
    }
    Ok(())
}

#[test]
fn verify_bounds_before_launching() -> Result<()> {
    let p = TRIANGLE.parse()?;
    let op = Body::Range(Op::Min);
    for layout in [
        Layout { output: 7, ..LAYOUT },
        Layout { pitch: 7, ..LAYOUT },
        Layout { elements: 86, ..LAYOUT },
        Layout { output: u64::MAX, ..LAYOUT },
        Layout { n: 7, ..LAYOUT },
    ] {
        assert!(Program::lower(&p, op, layout, 4).is_err());
    }
    for threads in [0, 1025] {
        assert!(Program::lower(&p, op, LAYOUT, threads).is_err());
    }
    let empty = "domain = { S[i,j] : 0 <= i <= j < 0 }".parse()?;
    let layout = Layout { n: 0, ..LAYOUT };
    assert!(Program::lower(&empty, op, layout, 4)?.launches().next().is_none());
    Ok(())
}

#[test]
fn emitted_kernels_match_the_reference() -> Result<()> {
    let mut before = vec![-17; usize::try_from(LAYOUT.elements).unwrap()];
    before[..INPUT.len()].copy_from_slice(&INPUT);
    let triangle: Problem = TRIANGLE.parse()?;
    let wavefront = Program::lower(&triangle, Body::Range(Op::Max), LAYOUT, 3)?;
    let blocks: Vec<_> = wavefront.launches().map(|l| l.blocks).collect();
    assert_eq!(blocks, [3, 3, 2, 2, 2, 1, 1, 1]);
    let mut after = before.clone();
    for i in 0..INPUT.len() {
        for j in i..INPUT.len() {
            after[9 + 10 * i + j] = *INPUT[i..=j].iter().max().unwrap();
        }
    }
    run(&wavefront, &before, &after);

    let independent = "domain = { S[i] : 0 <= i < 8 }".parse()?;
    let map = Program::lower(&independent, Body::Map(Op::Xor, -3), LAYOUT, 3)?;
    assert_eq!(map.launches().count(), 1);
    let mut after = before.clone();
    for (i, n) in INPUT.iter().enumerate() {
        after[9 + i] = n ^ -3;
    }
    run(&map, &before, &after);
    Ok(())
}

/// Compile the emitted source itself. Reverse blocks and lanes within each
/// wave. With `ICOSA_NVCC` set, also compare the real launch wrapper on device.
fn run(program: &Program, before: &[i32], after: &[i32]) {
    let mut simulate = String::new();
    for launch in program.launches() {
        writeln!(
            simulate,
            "blockDim.x = {};
             for (blockIdx.x = {}; blockIdx.x-- > 0;)
               for (threadIdx.x = blockDim.x; threadIdx.x-- > 0;)
                 icosa_step(arena, {});",
            launch.threads, launch.blocks, launch.wave
        )
        .unwrap();
    }
    let source = format!(
        r"
#ifndef __CUDACC__
#define __global__
struct Dim {{ unsigned x; }} blockDim, blockIdx, threadIdx;
#endif
{}
int main() {{
    int arena[] = {{{}}};
    int expected[] = {{{}}};
    const unsigned size = sizeof arena / sizeof(int);
#ifdef __CUDACC__
    int *device;
    if (cudaMalloc(&device, sizeof arena) != cudaSuccess ||
        cudaMemcpy(device, arena, sizeof arena, cudaMemcpyHostToDevice) != cudaSuccess ||
        icosa_launch(device, size, nullptr) != cudaSuccess ||
        cudaMemcpy(arena, device, sizeof arena, cudaMemcpyDeviceToHost) != cudaSuccess ||
        cudaFree(device) != cudaSuccess) return 2;
#else
    {}
#endif
    for (unsigned i = 0; i < size; ++i)
        if (arena[i] != expected[i]) return 1;
    return 0;
}}
",
        program.source(),
        csv(before),
        csv(after),
        simulate
    );
    let temp = std::path::Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("icosa-cuda-{}", std::process::id()));
    std::fs::create_dir_all(&temp).unwrap();
    let compile = |compiler: std::ffi::OsString, ext: &str| {
        let file = temp.join(format!("kernel.{ext}"));
        let exe = temp.join("check");
        std::fs::write(&file, &source).unwrap();
        assert!(Command::new(compiler).arg(file).arg("-o").arg(&exe).status().unwrap().success());
        assert!(Command::new(exe).status().unwrap().success());
    };
    compile("c++".into(), "cpp");
    if let Some(nvcc) = std::env::var_os("ICOSA_NVCC") {
        compile(nvcc, "cu");
    }
    std::fs::remove_dir_all(temp).unwrap();
}

fn csv(values: &[i32]) -> String {
    values.iter().map(i32::to_string).collect::<Vec<_>>().join(",")
}
