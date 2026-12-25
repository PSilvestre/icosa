use crate::pluto;
use icosa::{
    Error, Problem, Request, Result,
    schedule::{AffineOptions, Fusion, Kind},
};
use std::fmt::Write;

fn readers(last: &str, width: usize) -> Result<Problem> {
    let mut domain = format!("Start[]; F[i,j]:0<=i<2 and 0<=j<{width}");
    domain.push_str("; W[i,j,k]:0<=i<2 and 0<=j<8 and 0<=k<2");
    let mut order = String::from("Start[]->W[i,j,k]");
    let mut near = String::new();
    for r in 0..8 {
        let reader = if r == 7 { last } else { "j" };
        let sep = if r == 0 { "" } else { "; " };
        write!(domain, "; R{r}[i,j]:0<=i<2 and 0<=j<8").unwrap();
        write!(order, "; Start[]->R{r}[i,j]; R{r}[i,{reader}]->F[i,j]").unwrap();
        write!(near, "{sep}F[i,j]~R{r}[i,{reader}]").unwrap();
    }
    format!("domain={{{domain}}}\norder={{{order}}}\nnear={{{near}}}").parse()
}

#[test]
fn terminal_consumers_follow_the_last_reader_inside_the_inner_loop() -> Result<()> {
    let p = readers("j+1", 7)?;
    let next = "{ F[i,j]->R0[i,j+2]:0<=i<2 and 0<=j<6 }".parse()?;
    let request = Request::new(None, None);
    let solve = || pluto(&p, &AffineOptions::default());
    let schedule = request.run(solve)?;
    assert!(schedule.guarantees(&p.channel(Kind::Before))?);
    assert!(schedule.guarantees(&next)?);
    let exact = request.total();
    Request::new(Some(exact), None).run(solve)?;
    let short = Request::new(Some(exact - 1), None);
    assert!(matches!(short.run(solve), Err(Error::Limit(_))));
    let separate = AffineOptions { fusion: Fusion::Separate, ..Default::default() };
    assert!(!pluto(&p, &separate)?.guarantees(&next)?);
    Ok(())
}

#[test]
fn a_reader_of_the_entire_inner_loop_blocks_early_consumption() -> Result<()> {
    let p = readers("k", 7)?;
    let schedule = pluto(&p, &AffineOptions::default())?;
    assert!(schedule.guarantees(&p.channel(Kind::Before))?);
    assert!(schedule.guarantees(&"{ R7[0,7]->F[0,0] }".parse()?)?);
    Ok(())
}

#[test]
fn a_fixed_coordinate_does_not_serialize_an_independent_loop() -> Result<()> {
    let p = readers("j", 1)?;
    let bands = pluto(&p, &AffineOptions::default())?.bands()?;
    assert!(bands.iter().flat_map(|band| &band.coincident).filter(|&&flag| flag).count() >= 2);
    Ok(())
}
