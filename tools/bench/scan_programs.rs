//! Write each scan as a Rust program and its schedule as ISL text into the given directory.
//! `tools/bench/{scans,lowering,footprint}.py` measure these programs.
use icosa::schedule::{Clock, rust};
use icosa::{
    Edit, Problem, Relation, Schedule, Set, Solver,
    schedule::{Form, Loops, Shape, SharedOptions},
};
use std::path::Path;
use std::{env, fs};

const MAIN: &str = r#"
fn main(){
    let n:i128=std::env::args().nth(1).unwrap().parse().unwrap();
    let params=std::collections::BTreeMap::from([("N".into(),n)]);
    run(&params,|s,coords|println!("{}[{}]",s,coords.iter().map(i128::to_string).collect::<Vec<_>>().join(","))).unwrap();
}
"#;

fn shared(problem: &str) -> icosa::Result<Schedule> {
    problem.parse::<Problem>()?.solve(&Solver::Shared(SharedOptions::default()))
}

fn schedules() -> icosa::Result<[(&'static str, Schedule, Shape); 10]> {
    let fibers: Problem =
        "domain=[N]->{S[i,j]:0<=i<N and i%4=0 and 0<=j<2048 and j%33=10; S[i,7]:0<=i<N}".parse()?;
    let skewed: Problem = "domain=[N]->{S[i,j]:-2<=i<N and -2<=j<N}
        deps={S[i,j]->S[i,j+1]; S[i,j]->S[i+1,j-1]}"
        .parse()?;
    let regions = shared(
        "domain=[N]->{A[i]:-8<=i<12;B[i]:-8<=i<12;C[i]:3<=i<19 and i%3!=1;D[j]:25<=j<=40 and (j-N)%4=0}
        data={A[i]->B[i]}",
    )?;
    // Blocks of four rows that run column by column.
    let rows = "[N] -> { S[i,j] -> [floor(i/4),j,i] : 0 <= i < N and 0 <= j < N }";
    let rows: Relation = rows.parse()?;
    let rows = Schedule::from_map(Problem::new(rows.domain()?, vec![])?, &rows)?;
    let full = rows.whole(1)?;
    let jammed = Shape::default().cut(full.clone()).form(Loops::at(2).within(full), Form::Flat);
    Ok([
        (
            "sparse",
            shared("domain=[N]->{S[i]:-3000009<=i<=3000009 and (i-N)%1000003=0}")?,
            Shape::default(),
        ),
        (
            "residues",
            shared(
                "domain=[N]->{S[i,j]:-21<=i<N and -12<=j<=15 and (i-N)%4=1 and (i-N)%6=3 \
                 and (2*j-i)%5=0 and (j-N)%2=1}",
            )?,
            Shape::default(),
        ),
        (
            "mixed",
            shared("domain=[N]->{A[i]:-14<=i<N and i%3=0;A[i]:-11<=i<N and i%2=0;B[i]:0<=i<N}")?,
            Shape::default(),
        ),
        (
            "fused",
            shared(
                "domain=[N]->{A[i]:-3<=i<N and i%3!=1; A[i]:0<=i<N; B[i]:-1<=i<N}
                data={A[i]->B[i]}",
            )?,
            Shape::default(),
        ),
        (
            "fibers",
            fibers.check_clock(Clock { coefficients: vec![1], order: [("S".into(), 0)].into() })?,
            Shape::default(),
        ),
        (
            "tiles",
            skewed
                .solve(&Solver::default())?
                .edit(&[Edit::Tile { path: vec![], sizes: vec![3, 2] }])?,
            Shape::default(),
        ),
        ("whole", regions.clone(), Shape::default().form(Loops::all(), Form::Whole)),
        ("ordered", regions, Shape::default()),
        ("rows", rows.clone(), Shape::default()),
        ("jammed", rows, jammed),
    ])
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let folder = env::args().nth(1).ok_or("expected an output directory")?;
    let folder = Path::new(&folder);
    fs::create_dir_all(folder)?;
    for (name, schedule, shape) in schedules()? {
        let code = rust(&schedule.lower(&Set::universe(), &shape)?)?;
        fs::write(folder.join(name).with_extension("rs"), code + MAIN)?;
        fs::write(folder.join(name).with_extension("isl"), schedule.map()?.to_string())?;
    }
    Ok(())
}
