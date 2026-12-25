//! Compare concrete output lifetimes for a fork and join over N items.
use icosa::{Problem, Solver, Values};
use icosa_planning::memory::{Error, Memory, MemoryPlan};

const MIB: u64 = 1 << 20;

fn report(method: &str, out: &MemoryPlan) {
    let mib = u128::from(MIB);
    println!(
        "{method:10} {:8} {:10} {:6}",
        out.peak_bytes() / mib,
        out.reserved_bytes() / mib,
        out.capacities().len()
    );
}

fn main() -> Result<(), Error> {
    let problem: Problem = "
        domain = [N] -> { A[i]:0<=i<N; B[i]:0<=i<N; C[i]:0<=i<N; D[i]:0<=i<N }
        reads = [N] -> { A[i]->B[i]; A[i]->C[i]; B[i]->C[i]; C[i]->D[i] }
    "
    .parse()?;
    let memory = Memory::new()
        .buffer("A", 8 * MIB, ["reads"])
        .buffer("B", 3 * MIB, ["reads"])
        .buffer("C", MIB, ["reads"]);
    let params = Values::from([("N".into(), 64.into())]);
    let limit = 512;
    println!("method     peak MiB   pool MiB  slots");
    let linear = problem.linearize(&params, limit)?;
    let solve = |name| problem.solve(&Solver::named(name)?)?.instantiate(&params, limit);
    let (pluto, feautrier) = (solve("pluto")?, solve("feautrier")?);
    report("linearize", &memory.measure(&linear)?);
    report("pluto", &memory.measure(&pluto)?);
    report("feautrier", &memory.measure(&feautrier)?);
    report("memory", &memory.schedule(&problem, &params, limit)?);
    Ok(())
}

#[test]
fn each_solver_gets_a_plan() -> Result<(), Error> {
    main()
}
