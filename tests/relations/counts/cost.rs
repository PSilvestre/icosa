//! Ceilings on counting regions. Other tests check the answers.
use super::{Result, Set, Values};
use icosa::{Request, runtime::Work};

const BLOCKS: &str = "[N]->{T[x,u,y,v]:0<=x<=y<=N and 0<=u<=v<=N and N<=12}";
const INTERVALS: &str = "[N]->{T[a,x,b,y,c,d]:0<=x and 0<=y and 1000003*x+618031*y<=N
    and 0<=a<N and 1<=b<=3 and 0<=c<2 and 0<=d<2}";
const TETRAHEDRON: &str = "[N]->{T[i,j,k]:0<=k<=j<=i<N}";

fn check(limit: usize, text: &str, run: impl FnOnce(&Set) -> Result<()>) -> Result<()> {
    let set = text.parse()?;
    let request = Request::default();
    request.run(|| run(&set))?;
    let regions = request.count(Work::Region);
    assert!(regions <= limit, "{regions} regions, expected at most {limit}: {text}");
    Ok(())
}

#[test]
fn symbolic_moments_stay_cheap() -> Result<()> {
    for (limit, axes, text) in [
        (64, &[][..], BLOCKS),
        (128, &[0, 0, 3], BLOCKS),
        (256, &[], INTERVALS),
        (256, &[0, 2], INTERVALS),
        (64, &[], TETRAHEDRON),
        (128, &[0, 1, 1, 2], TETRAHEDRON),
        (
            64,
            &[],
            "[N]->{T[i,j,k]:0<=i<N and 0<=j<N and 0<=k<N and (i+j)%1000003=0
                and (j+k)%1000003=0 and (k+i)%1000003=0}",
        ),
        (
            2048,
            &[],
            "[N]->{T[i,j,k]:0<=i<N and 0<=j<N and 0<=k<N and (i+j)%1000003=0
                and (j+k)%1000005=0}",
        ),
        (
            16384,
            &[0, 2],
            "[N,M]->{T[x,y,z]:x>=0 and y>=0 and z>=0 and 17*x+y+3*z<=N and 17*x+y+5*z<=M}",
        ),
        (
            16384,
            &[],
            "[N]->{A[x,y,z]:x>=0 and y>=0 and z>=0 and 2*x+3*y+7*z<=N and x+7*y+2*z<=2*N}",
        ),
        (
            4096,
            &[0, 1],
            "[N]->{T[x,y]:0<=x<N and 0<=y<N; T[x,y]:1<=x<N+1 and 6<=y<N+6;
                T[x,y]:2<=x<N+2 and 6<=y<N+6; T[x,y]:3<=x<N+3 and 0<=y<N}",
        ),
        (
            2048,
            &[],
            "[N]->{T[i]:0<=i<=N and exists(x,y,z,u,v: x>=0 and y>=0 and z>=0 and u>=0 and v>=0
                and i=1009*x+1013*y+1019*z+1021*u+1024*v)}",
        ),
    ] {
        check(limit, text, |set| set.moment(axes).map(drop))?;
    }
    Ok(())
}

#[test]
fn fixed_counts_stay_cheap() -> Result<()> {
    for (limit, text) in [
        (512, "{A[i]:0<=i<2048 and i!=555 and exists(q:256*q<=i<=256*q+99)}"),
        (
            8,
            "{S[i]:0<=i<=1000003000000 and i%1000003000000=0 and exists(z:1000003*z<=i<=1000003*z+4)}",
        ),
        (128, "{S[i]:0<=i<=1000003000000 and exists(z:1000003*z<=i<=1000003*z+4)}"),
        (
            512,
            "{A[i,j]:0<=j<1000000 and exists(q:0<=q<4 and 1000q<=i<=1000q+998);
                A[i,j]:0<=j<1000000 and 3000<=i<=5000; A[i,j]:0<=j<=3 and 6000<=i<=9000;
                A[i,j]:2<=j<=4 and 9000<=i<=10000}",
        ),
        (64, "{T[i,j]:0<=j<=i<1000000000}"),
    ] {
        check(limit, text, |set| set.count(&Values::new()).map(drop))?;
    }
    Ok(())
}

#[test]
fn maxima_stay_cheap() -> Result<()> {
    for (limit, text) in [
        (64, BLOCKS),
        (32, "[N]->{T[i,j]:0<=i and 0<=j and N<=1000000000 and 1000003*i+618031*j<=N}"),
        (32, "[N]->{T[i]:0<=i<=N and i<=42}"),
        (64, "[N]->{T[i,j,k]:0<=i<N and 0<=j<N and 0<=k<3000000000-2*N}"),
    ] {
        let counts = text.parse::<Set>()?.cardinality()?;
        check(limit, text, |_| counts.maximum().map(drop))?;
    }
    Ok(())
}

#[test]
fn polynomial_terms_count_as_request_work() -> Result<()> {
    let set: Set = "[N]->{T[x,y]:0<=x and 0<=y and 7*x+5*y<=N}".parse()?;
    let request = Request::default();
    let sum = request.run(|| set.moment(&[0, 0, 1, 1]))?;
    let terms: usize = sum.pieces().map(|(_, p)| p.terms().count()).sum();
    assert!(32 * request.count(Work::Traversal) >= terms, "{terms} terms");
    Ok(())
}
