//! Infer interval dependences from the original row scan. Emit a wavefront.
use icosa::{
    Accesses, Relation, Result, Rule, Solver,
    schedule::{AffineOptions, Times},
};

fn generate() -> Result<String> {
    let domain = "[N] -> { S[i,j] : 0 <= i <= j < N }".parse()?;
    let original: Relation = "[N] -> { S[i,j] -> [-i,j] : 0 <= i <= j < N }".parse()?;
    let accesses = Accesses {
        reads: "[N] -> { S[i,j] -> M[i+1,j] : 0 <= i < j < N;
                         S[i,j] -> M[i,j-1] : 0 <= i < j < N }"
            .parse()?,
        must_writes: "[N] -> { S[i,j] -> M[i,j] : 0 <= i <= j < N }".parse()?,
        exit: "[N] -> { M[i,j] : 0 <= i <= j < N }".parse()?,
        ..Accesses::default()
    };
    let facts = accesses.analyze(&domain, &Times::from_maps([&original])?)?;
    let align = Rule::align("wave", "{ S[i,j] -> S[i+1,j+1] }".parse()?);
    let schedule = facts.problem_with([align])?.solve(&Solver::Auto(AffineOptions::default()))?;
    facts.check(&schedule)?;
    schedule.rust()
}

fn main() -> Result<()> {
    print!("{}", generate()?);
    Ok(())
}

#[test]
fn emitted_ranges() -> std::result::Result<(), Box<dyn std::error::Error>> {
    use std::{env, fs, process::Command};
    let folder = env::temp_dir().join(format!("icosa-range-max-{}", std::process::id()));
    fs::create_dir(&folder)?;
    let source = folder.join("scan.rs");
    let program = folder.join("scan");
    let check = r#"
fn main() {
    let values = [3,1,8,2,5,7,9,4];
    for n in 0..=values.len() {
        let mut table = [[None::<i32>;8];8];
        let mut count = 0;
        run(&[("N".to_owned(), n as i128)].into(), |statement, ij| {
            assert_eq!(statement, "S");
            let (i,j) = (ij[0] as usize,ij[1] as usize);
            let value = if i==j {values[i]} else {
                table[i+1][j].unwrap().max(table[i][j-1].unwrap())
            };
            assert_eq!(Some(&value), values[i..=j].iter().max());
            assert!(table[i][j].replace(value).is_none());
            count += 1;
        }).unwrap();
        assert_eq!(count,n*(n+1)/2);
    }
}
"#;
    fs::write(&source, generate()? + check)?;
    let mut compiler = Command::new("rustc");
    compiler.arg("--edition=2024").arg(&source).arg("-o").arg(&program);
    assert!(compiler.status()?.success());
    assert!(Command::new(&program).status()?.success());
    fs::remove_dir_all(folder)?;
    Ok(())
}
