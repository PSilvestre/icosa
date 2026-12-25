//! Text that reads back, errors that say where they are, and typed expressions of any length.
use super::support::same;
use icosa::{
    Builder, Error, Expr, Int, Name, Problem, Relation, Request, Result, Rule, Schedule, Set,
    Solver, Space, Values,
    algebra::{set, tuple},
    optimization::RationalSet,
    schedule::Case,
};

const NAMES: [&str; 14] = [
    "torch::add",
    "my node",
    "min",
    "And",
    "exists",
    "A[0]; B",
    "say \"hi\"",
    "two\nlines",
    "back\\slash",
    "a = b",
    "# note",
    "3x",
    "été",
    "n12",
];

/// The points `name[i]` with `0 <= i < 3`, and their successors.
fn chain(name: &str) -> Result<(Set, Relation)> {
    let i = Expr::var("i");
    let points = set([tuple(name, [&i])], [i.ge(0), i.lt(3)])?;
    Ok((points, tuple(name, [&i]).to(tuple(name, [&i + 1]), [i.ge(0), i.lt(2)])?))
}

#[test]
fn every_name_reads_back() -> Result<()> {
    let i = Expr::var("i");
    for name in NAMES {
        let bounded = set([tuple(name, [&i])], [i.ge(0), i.lt(Expr::param(name))])?;
        let read: Set = bounded.to_string().parse()?;
        assert!(read.is_equal(&bounded)?, "{bounded}");
        assert_eq!(read.parameters(), [Name::text(name)]);
        assert!(read.spaces().eq([&Space::tuple(name, 1)?]));

        let (_, next) = chain(name)?;
        let nested = next.wrap()?.identity()?;
        assert!(nested.to_string().parse::<Relation>()?.is_equal(&nested)?, "{nested}");

        let rational: RationalSet = format!("{{ rat: {} }}", tuple(name, [2])).parse()?;
        let read: RationalSet = rational.to_string().parse()?;
        assert!(read.integer_points().is_equal(&set([tuple(name, [2])], [])?)?, "{rational}");
    }
    Ok(())
}

#[test]
fn every_name_survives_problem_files() -> Result<()> {
    for name in NAMES {
        let (domain, next) = chain(name)?;
        let word = serde_json::to_string(name).expect("a string has a JSON form");
        let read: Problem = format!("domain = {domain}\n{word} = {next}").parse()?;
        assert_eq!(read.rules()[0].name(), Name::text(name));
        assert!(read.domain().is_equal(&domain)?);

        let problem = Problem::new(domain, [Rule::before(name, next)])?;
        let schedule = problem.solve(&Solver::default())?;
        let saved = Schedule::from_json(&schedule.to_json()?)?;
        assert!(saved.map()?.is_equal(&schedule.map()?)?);
        let case = Case::new(problem, Solver::default(), &Request::default());
        let saved = Case::from_json(&case.to_json()?)?;
        assert_eq!(saved.problem.rules()[0].name(), Name::text(name));
    }
    Ok(())
}

#[test]
fn quoted_names_work_wherever_a_name_does() -> Result<()> {
    let text = r#"["N"] -> { min["my i"] -> [And["my i", j] -> B[]] :
        exists ("q 1" : "my i" = 2"q 1") and j < N }"#;
    let plain = "[N] -> { min[i] -> [And[i, j] -> B[]] : i % 2 = 0 and j < N }";
    same(&text.parse::<Relation>()?, plain)?;
    let problem: Problem = "params = [\"batch size\"]
        domain = A[i] : 0 <= i < \"batch size\"
        \"domain\" = A[i] -> A[i+1]"
        .parse()?;
    assert_eq!(problem.domain().parameters(), [Name::text("batch size")]);
    assert_eq!(problem.rules()[0].name(), Name::text("domain"));
    for bad in [r#"{ ""[i] }"#, r#"{ "a[i] }"#, r#"{ "\q"[i] }"#, "{ A[min] }"] {
        assert!(matches!(bad.parse::<Set>(), Err(Error::Invalid(_))), "{bad}");
    }
    Ok(())
}

#[test]
fn printed_constraints_are_readable_and_exact() -> Result<()> {
    let text = "[N] -> { A[i] : 0 <= i < N }";
    assert_eq!(text.parse::<Set>()?.to_string(), text);
    for text in [
        "[i, a7, _b] -> { A[x, y] : x < i and y >= a7 and 3x <= y + _b }",
        "[N] -> { : N > 3; [] : N < 0; X[] : false }",
        "{ A[i, j] : i != 3 and i + j = 2 and 2i != 3j }",
        "{ A[i, j, k, l, m] : 0 <= i, j, k, l, m <= 9 and l = m }",
    ] {
        let points: Set = text.parse()?;
        assert_eq!(points.to_string().parse::<Set>()?, points, "{points}");
    }
    for text in [
        "{ A[i, j] -> B[i % 3, j + 1] : 0 <= j <= i < 8 and (i + j) % 4 != 1 }",
        "[N] -> { A[i] -> B[j] : exists (q : i <= 5q + N and 7q <= j) }",
    ] {
        let pairs: Relation = text.parse()?;
        assert!(pairs.to_string().parse::<Relation>()?.is_equal(&pairs)?, "{pairs}");
    }
    Ok(())
}

#[test]
fn lexicographic_comparisons_form_groups() -> Result<()> {
    let head = "{ T[i,j,k,l] : 0 <= i, j, k, l <= 2 and ";
    let set = |guard: &str| format!("{head}{guard} }}");
    let less = set("(i < k or (i = k and j < l))");
    same(&set("(i,j << k,l)").parse::<Set>()?, &less)?;
    same(&set("(not (i,j >>= k,l))").parse::<Set>()?, &less)?;
    same(&set("((i << k) or i = k and (l >> j))").parse::<Set>()?, &less)?;
    let guarded: Relation = "{ [i, j] -> [i : i << j; j : i >>= j] }".parse()?;
    same(&guarded, "{ [i, j] -> [min(i, j)] }")
}

#[test]
fn rational_guards_accept_every_conjunction_sign() -> Result<()> {
    for sign in ["and", "&&", "&"] {
        let text = format!("{{ rat: [i] : 0 <= i {sign} (i <= 1 or i >= 4) {sign} i <= 5 }}");
        let points = text.parse::<RationalSet>()?.integer_points();
        same(&points, "{ [i] : 0 <= i <= 1 or 4 <= i <= 5 }")?;
    }
    Ok(())
}

#[test]
fn parse_errors_say_where_they_are() {
    for (text, parts) in [
        ("{ A[i] :\n  i >= }", &["line 2, column 8", "'}'"][..]),
        ("{ A[i : 0 <= i }", &["line 1, column 16"]),
        ("{ A[i]", &["line 1, column 7", "end of the input"]),
        ("[N, M, N] -> { }", &["line 1, column 8", "duplicate parameter N"]),
        ("{ A[i] : exists (q, q : i = q) }", &["column 21", "duplicate existential q"]),
        ("{ A[i] : i / 0 < 1 }", &["column 14", "zero divisor"]),
        ("{ A[é] }", &["line 1, column 5"]),
    ] {
        let error = text.parse::<Set>().expect_err(text).to_string();
        assert!(parts.iter().all(|part| error.contains(part)), "{text}: {error}");
    }
    let head = "params = [N]\n\ndomain = A[i] : 0 <= i < N\n";
    for (rule, parts) in [
        ("bad = A[i -> A[i+1]", &["line 4, column", "bad"][..]),
        ("  bad = A[i] ~ A[j] : k = 1", &["line 4, column 23", "variable k", "bad"]),
        ("bad = A[i]", &["line 4", "missing rule operator", "bad"]),
        ("domain = A[i]", &["line 4", "duplicate domain"]),
    ] {
        let error = format!("{head}{rule}").parse::<Problem>().expect_err(rule).to_string();
        assert!(parts.iter().all(|part| error.contains(part)), "{rule}: {error}");
    }
    for (names, clash) in [(["a", "b", "a"], "duplicate parameter a"), (["a", "b", ""], "empty")] {
        assert!(Builder::new(names).expect_err(clash).to_string().contains(clash));
    }
}

#[test]
fn work_grows_with_the_length_of_a_condition() -> Result<()> {
    let i = Expr::var("i");
    let holes: Vec<_> = (0..4_000).map(|k| 2 * k + 1).collect();
    let text: Vec<_> = holes.iter().map(|k| format!("i != {k}")).collect();
    let text = format!("{{ A[i] : i >= 0 and {} }}", text.join(" and "));
    let request = || Request::new(Some(20_000), None);
    let parsed: Set = request().run(|| text.parse())?;
    let guards = || holes.iter().map(|&k| i.different(k)).chain([i.ge(0)]);
    let listed = request().run(|| set([tuple("A", [&i])], guards()))?;
    let joined = guards().reduce(|a, b| a & b).expect("a guard");
    let joined = request().run(|| set([tuple("A", [&i])], [joined]))?;
    assert_eq!((&listed, &joined), (&parsed, &parsed));
    Ok(())
}

/// Run on a stack that a recursion over the terms would overflow.
fn small_stack(test: fn() -> Result<()>) -> Result<()> {
    let thread = std::thread::Builder::new().stack_size(256 * 1024).spawn(test);
    thread.expect("a thread").join().expect("no panic")
}

#[test]
fn long_sums_take_no_stack() -> Result<()> {
    small_stack(|| {
        let x = Expr::var("x");
        let (mut left, mut right) = (Expr::constant(1), Expr::constant(1));
        for k in 0..100_000 {
            left = &left + &x * (k % 3);
            right = &x * (k % 3) + &right;
        }
        let at = Values::from([("x".into(), 2.into())]);
        let text = serde_json::to_string(&left).expect("an expression over names");
        let read: Expr = serde_json::from_str(&text).expect("a written expression");
        assert_eq!(read.to_string(), left.to_string());
        for sum in [&left, &left.clone(), &right, &read] {
            assert_eq!(sum.evaluate(&at)?, Int::from(199_999));
            same(&tuple("A", [&x]).to(tuple("B", [sum]), [])?, "{ A[x] -> B[99999x + 1] }")?;
        }
        Ok(())
    })
}

#[test]
fn long_predicates_take_no_stack() -> Result<()> {
    small_stack(|| {
        let i = Expr::var("i");
        let (mut all, mut any) = (i.le(3), i.equal(0));
        for k in 0..100_000 {
            all = all.clone() & i.ge(-k);
        }
        for k in 0..5_000 {
            any = i.equal(k) | any.clone();
        }
        assert!(all.to_string().ends_with("(i >= -99999)"));
        same(&set([tuple("A", [&i])], [all])?, "{ A[i] : 0 <= i <= 3 }")?;
        assert_eq!(set([tuple("A", [&i])], [any])?.points(&Values::new(), 5_000)?.len(), 5_000);
        Ok(())
    })
}

#[test]
fn deep_nesting_is_an_error() -> Result<()> {
    small_stack(|| {
        let x = Expr::var("x");
        let at = Values::from([("x".into(), 1_000.into())]);
        let deep = (0..100_000).fold(x.clone(), |e, _| (e + 7).floor_div(2));
        assert!(matches!(deep.evaluate(&at), Err(Error::Invalid(_))));
        assert!(matches!(set([tuple("A", [&deep])], []), Err(Error::Invalid(_))));
        assert!(serde_json::to_string(&deep).is_err());
        assert!(deep.to_string().contains("nesting"));
        let guard = (0..100_001).fold(x.ge(0), |p, _| !p);
        assert!(guard.to_string().contains("nesting"));
        assert!(matches!(set([tuple("A", [&x])], [guard]), Err(Error::Invalid(_))));
        Ok(())
    })
}

#[test]
fn shared_operands_are_read_once() -> Result<()> {
    let x = Expr::var("x");
    let nested = (0..100).fold(x.clone(), |e, _| (e + 7).floor_div(2));
    assert_eq!(nested.evaluate(&Values::from([("x".into(), 1_000.into())]))?, 7.into());
    let at = Values::from([("x".into(), 3.into())]);
    let doubled = (0..100).fold(x.clone(), |e, _| &e + &e);
    assert_eq!(doubled.evaluate(&at)?, Int::from(3) << 100_usize);
    let least = (0..60).fold(x.clone(), |e, _| e.min(&e + 1).max(&e - 1));
    assert_eq!(least.evaluate(&at)?, Int::from(3));
    let guard = (0..60).fold(x.ge(0), |p, _| p.clone() & (p | x.ge(5)));
    same(&set([tuple("A", [&x])], [guard])?, "{ A[x] : x >= 0 }")
}

#[test]
fn a_shared_expression_has_no_endless_text() {
    let x = Expr::var("x");
    let shared = (0..50).fold(x.clone(), |e, _| e.clone().floor_div(2) + e % 3);
    assert!(shared.to_string().contains("too long"));
    assert!(serde_json::to_string(&shared).is_err());
    let guard = (0..60).fold(x.ge(0), |p, _| p.clone() & (p | x.ge(5)));
    assert!(guard.to_string().contains("too long"));
}

#[test]
fn every_written_expression_reads_back() -> Result<()> {
    let x = Expr::var("x");
    let at = Values::from([("x".into(), 1_000_000.into())]);
    let mut nested = x.clone();
    let mut written = 0;
    for level in 0..100 {
        nested = (&nested + level).floor_div(2);
        let Ok(text) = serde_json::to_string(&nested) else { break };
        let copy: Expr = serde_json::from_str(&text).unwrap();
        assert_eq!(copy.evaluate(&at)?, nested.evaluate(&at)?);
        written += 1;
    }
    assert!((20..100).contains(&written), "{written} levels");
    Ok(())
}
