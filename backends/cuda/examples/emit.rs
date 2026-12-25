use icosa::{Error, Result};
use icosa_cuda::{Body, Layout, Op, Program};

fn main() -> Result<()> {
    let (domain, body) = match std::env::args().nth(1).as_deref() {
        Some("range") => ("S[i,j] : 0 <= i <= j < 8", Body::Range(Op::Max)),
        Some("map") => ("S[i] : 0 <= i < 8", Body::Map(Op::Xor, -3)),
        _ => return Err(Error::Invalid("expected range or map".into())),
    };
    let problem = format!("domain = {{ {domain} }}").parse()?;
    let layout = Layout { n: 8, output: 9, pitch: 10, elements: 90 };
    let program = Program::lower(&problem, body, layout, 3)?;
    print!("{}", program.source());
    Ok(())
}
