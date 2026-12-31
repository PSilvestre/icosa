//! Printed Rust programs with index values, facts and kernels.
use super::compile::{compile, run};
use super::{Result, mapped, params, tile};
use icosa::schedule::{Form, Loops, Shape, Step, outline, rust};
use std::fmt::Write;

#[test]
fn a_host_and_its_kernels_match_the_checked_plan() -> Result<()> {
    let square = mapped("domain=[N]->{S[i,j]:0<=i,j<N}", "{S[i,j]->[i,j]}")?;
    let schedule = square.edit(&[tile(&[4, 3])])?;
    let shape = Shape::default()
        .form(Loops::at(2), Form::Mark("tile".into()))
        .index("slot", "[N]->{S[i,j]->[i%2,N-j]}".parse()?)
        .index("rows", "[N]->{tile[a,b]->[4]:4a+4<=N; tile[a,b]->[N-4a]:4a+4>N}".parse()?);
    let nodes = schedule.lower(&"[N]->{:N<10}".parse()?, &shape)?;
    let (host, kernels) = outline(nodes, "tile");
    let mut source = format!("mod host {{ {} }}\n", rust(&host)?);
    let mut arms = String::new();
    for (k, kernel) in kernels.iter().enumerate() {
        writeln!(source, "mod kernel_{k} {{ {} }}", rust(&kernel.body)?)?;
        let names: Vec<_> = kernel.parameters.iter().map(|(_, name)| name.to_string()).collect();
        writeln!(arms, "{k} => {{ inner.extend({names:?}.map(String::from).into_iter()")?;
        writeln!(arms, ".zip(xs.iter().copied())); kernel_{k}::run(&inner, emit) }}")?;
    }
    source += &r#"
        fn emit(name: &str, xs: &[i128], values: &[i128]) {
            println!("{name}{xs:?} {values:?}");
        }
        fn main() {
            for n in [-3, 0, 1, 5, 9, 10, i128::MAX] {
                let params = std::collections::BTreeMap::from([("N".into(), n)]);
                println!("N = {n}");
                let launch = |k: usize, xs: &[i128], values: &[i128]| {
                    println!("launch {values:?}");
                    let mut inner = params.clone();
                    match k { ARMS _ => unreachable!() }.unwrap();
                };
                if let Err(error) = host::run(&params, emit, launch) {
                    println!("{error}");
                }
            }
        }"#
    .replace("ARMS", &arms);
    let mut expected = String::new();
    for n in [-3, 0, 1, 5, 9] {
        writeln!(expected, "N = {n}")?;
        let plan = schedule.instantiate(&params(n), 4096)?;
        let mut last = None;
        for point in plan.plan().0.iter().flat_map(Step::points) {
            let x: Vec<i64> = point.coordinates.iter().map(|x| x.try_into().unwrap()).collect();
            let tile = Some((x[0] / 4, x[1] / 3));
            if last != tile {
                writeln!(expected, "launch [{}]", (n - x[0] / 4 * 4).min(4))?;
                last = tile;
            }
            writeln!(expected, "S{x:?} [{}, {}]", x[0] % 2, n - x[1])?;
        }
    }
    for n in [10, i128::MAX] {
        writeln!(expected, "N = {n}\nthe parameters are outside the context")?;
    }
    assert_eq!(run(&compile("shapes-kernels", &source)?, &[])?, expected);
    Ok(())
}
