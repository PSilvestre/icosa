//! One isolated fixed-input measurement. The driver owns process limits.
#[cfg(icosa_diagnostics)]
use icosa::projection_reference::{self as trial, Probe, Stats};
use icosa::{Error, Int, Request, Result, Set, Values};
#[cfg(icosa_diagnostics)]
use icosa::{Matrix, Polyhedron};
use serde_json::json;
use std::time::Instant;

#[cfg(icosa_diagnostics)]
fn poly<const N: usize>(rows: impl IntoIterator<Item = [i64; N]>) -> Result<Polyhedron> {
    Polyhedron::new(N - 1, rows.into_iter().map(|r| r.map(Int::from).to_vec()).collect())
}

#[cfg(icosa_diagnostics)]
fn chambers(m: i64, extra: bool) -> Result<Polyhedron> {
    let n = 4 * m * m;
    let mut rows =
        vec![[1, 0, 0, 0], [-1, 0, 0, 2 * m - 2], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, -1, n + 1]];
    rows.extend((0..m).map(|t| [-4 * t, -1, 0, n + 4 * t * t]));
    if extra {
        let mut guards: Vec<_> = rows.into_iter().map(|[a, b, c, k]| [a, b, c, 0, k]).collect();
        guards.extend([[0, 0, 0, 1, 0], [0, 0, 0, -1, n + 2]]);
        return poly(guards);
    }
    poly(rows)
}

#[cfg(icosa_diagnostics)]
fn geometry(case: &str, n: i64) -> Result<Polyhedron> {
    match case {
        "chambers" | "guards" => chambers(n, case == "guards"),
        "width" | "thin" => {
            let mut rows = vec![[1, 0, 0, 0, 0], [-1, 0, 0, 0, 2]];
            for i in 0..n {
                let sign = 1 - 2 * (i % 2);
                rows.push([0, sign, sign * i, sign * i * i, 200]);
            }
            if case == "thin" {
                rows.extend([[-1, 2, 0, 0, 0], [1, -2, 0, 0, 1]]);
            }
            poly(rows)
        }
        "cube" => {
            // Integral chart y=2x+3j+5z, v=x+j. Invert for x and j.
            poly([
                [-1, 3, 5, 0],
                [1, -3, -5, n],
                [1, -2, -5, 0],
                [-1, 2, 5, n],
                [0, 0, 1, 0],
                [0, 0, -1, n],
            ])
        }
        _ => Err(Error::Invalid(format!("unknown geometry {case}"))),
    }
}

fn domain(case: &str, n: usize) -> Result<Set> {
    let text = match case {
        "line" => "{T[x,y,z]:1<=x<=3 and 3*x+3=2*y and 5*x+5=2*z}".to_owned(),
        // Keep the witnesses through parser simplification. Use opposing bounds
        // on the square and the unimodular substitution v ← u+v on the shear.
        "square" => "{T[z]:exists(u,v:0<=u<=1 and 0<=v<=1 and 0<=z-2*u-2*v+5<=0)}".to_owned(),
        "cube" => {
            format!("{{T[y]:exists(v,z:0<=3*v+5*z-y<={n} and 0<=y-2*v-5*z<={n} and 0<=z<={n})}}")
        }
        "shear" => "{T[y]:0<=y<=2 and exists(u,v:0<=-10*u-11*v<=1 and 0<=u+v<=2)}".to_owned(),
        "infeasible" | "strips" => {
            let rows = (0..n)
                .map(|i| {
                    let t = Int::from(1) << i;
                    format!("-1<=x+{t}*y+{}*z<=1", &t * &t)
                })
                .collect::<Vec<_>>()
                .join(" and ");
            let extra = if case == "strips" { "" } else { " and x>=2" };
            format!("{{T[x,y,z]:{rows}{extra}}}")
        }
        "cancel" => {
            let (mut a, mut b) = (Int::from(0), Int::from(1));
            for _ in 0..n {
                (a, b) = (b.clone(), a + &b);
            }
            format!("{{T[x,z]:0<=x<=1 and 0<={a}*x+{b}*z<={b}}}")
        }
        _ => return Err(Error::Invalid(format!("unknown case {case}"))),
    };
    text.parse()
}

#[cfg(icosa_diagnostics)]
fn diagnostic(case: &str, n: usize, mode: &str) -> Result<Int> {
    let size = i64::try_from(n).map_err(|_| Error::Invalid("trial size".into()))?;
    let early = mode == "early";
    match case {
        "dyadic" => {
            let mut rays = Matrix::from([[1, 0, 1], [0, 1, 1], [0, 0, 1]]);
            rays[2][2] = Int::from(1) << n;
            trial::replay(Probe::Cells(&rays))
        }
        "gap2" | "gap9" => {
            let (h, d) = if case == "gap2" { (2, 4) } else { (9, 10) };
            let p = poly([[1, 0, 0], [-1, 0, h], [1, d, -h], [1 - d, -d, (d - 1) * h]])?;
            trial::replay(Probe::Heights(&p, early))
        }
        _ => {
            let p = geometry(case, size)?;
            let probe = if mode == "geometry" {
                Probe::Geometry(&p, 1)
            } else {
                Probe::Products(&p, 1, early)
            };
            trial::replay(probe)
        }
    }
}

#[cfg(icosa_diagnostics)]
fn check_route(case: &str, stats: &Stats) -> bool {
    let hidden = match case {
        "square" => 1,
        "cube" | "shear" => 2,
        _ => 0,
    };
    stats.bounded == 1 && stats.hidden == hidden
}

// wait4 includes the Python parent's resident pages before exec.
fn worker_peak_bytes() -> Option<u64> {
    let status = std::fs::read_to_string("/proc/self/status").ok()?;
    let high = status.lines().find_map(|line| line.strip_prefix("VmHWM:"))?;
    high.split_whitespace().next()?.parse::<u64>().ok()?.checked_mul(1024)
}

fn main() -> std::result::Result<(), Box<dyn std::error::Error>> {
    let args: Vec<_> = std::env::args().skip(1).collect();
    let [case, size, budget, mode] = args.as_slice() else {
        return Err("expected case size budget mode".into());
    };
    let size: usize = size.parse()?;
    let budget = budget.parse()?;
    if !(1..=4096).contains(&size) {
        return Err("trial size outside 1..4096".into());
    }
    let request = Request::new(Some(budget), None);
    let set = (mode == "default" || mode == "reference" && case != "dyadic")
        .then(|| domain(case, size))
        .transpose()?;
    let execute = || match &set {
        Some(s) => s.count(&Values::new()),
        #[cfg(icosa_diagnostics)]
        None => diagnostic(case, size, mode),
        #[cfg(not(icosa_diagnostics))]
        None => Err(Error::Invalid("trial requires a diagnostics build".into())),
    };
    let start = Instant::now();
    #[cfg(icosa_diagnostics)]
    let (result, stats) = if mode == "default" {
        (request.run(execute), Stats::default())
    } else if case == "cancel" {
        (trial::cancel_during_reduction(&request, execute), Stats::default())
    } else {
        trial::measure(|| Ok(request.run(execute)))?
    };
    #[cfg(not(icosa_diagnostics))]
    let (result, stats) = if mode == "default" {
        (request.run(execute), json!({}))
    } else {
        return Err("trial requires a diagnostics build".into());
    };
    let elapsed = start.elapsed().as_nanos();
    #[cfg(icosa_diagnostics)]
    if mode == "reference" && set.is_some() && result.is_ok() && !check_route(case, &stats) {
        return Err(format!("unexpected bounded route for {case}: {stats:?}").into());
    }
    let (answer, limit) = match result {
        Ok(value) => (Some(value.to_string()), None),
        Err(Error::Cancelled) if case == "cancel" => (Some("cancelled".into()), None),
        Err(e @ Error::Limit(_)) => (None, Some(e.to_string())),
        Err(e) => return Err(e.into()),
    };
    println!(
        "{}",
        json!({"case":case,"size":size,"mode":mode,"budget":budget,"answer":answer,"limit":limit,
        "elapsed_ns":elapsed,"work":request.total(),"stats":stats,"worker_peak_bytes":worker_peak_bytes()})
    );
    Ok(())
}
