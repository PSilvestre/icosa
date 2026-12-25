use icosa::{Int, Values};
use icosa_plot::{Figure, Result, curve, domain, tradeoffs};

#[test]
fn sweep_preserves_sample_order_and_escapes_user_data() -> Result<()> {
    let set = "{ S[2] }".parse()?;
    let view = domain(&set, &Values::new(), 4)?;
    let caption = r#"</script><script>alert("hello")</script>"#;
    let sweep = Figure::sweep(caption, &[3.into(), 2.into()], |_| Ok(view.clone()))?;
    assert!(sweep.svg().contains("script&gt; = 3"));
    let html = sweep.html();
    assert!(html.contains("script&gt; = 2"));
    assert_eq!(html.matches("<script>").count(), 1);
    assert!(!sweep.iframe().contains("<script>"));
    assert!(Figure::stack(vec![sweep]).is_err());
    assert!(Figure::stack(vec![]).is_err());
    assert!(Figure::sweep("N", &[0.into(), 0.into()], |_| panic!("duplicate")).is_err());
    Ok(())
}

#[test]
fn charts_compare_exact_integers_and_remove_dominated_choices() -> Result<()> {
    let base = Int::from(1) << 90;
    let samples = [
        (base.clone(), 4.into()),
        (&base + 1, 2.into()),
        (base.clone(), 5.into()),
        (base, 4.into()),
    ];
    let figure = tradeoffs("cycles", "bytes", &samples)?;
    assert!(figure.svg().contains("2 nondominated of 3"));
    assert!(curve("size", "n", &samples).is_err());
    assert!(curve("size", "n", &[]).is_err());
    let curve = curve("<cells>", "n", &samples[..2])?;
    assert!(curve.svg().contains("&lt;cells&gt;"));
    assert!(curve.svg().contains("x origin = 1237940039285380274899124224"));
    assert!(curve.png()?.starts_with(b"\x89PNG"));
    assert!(curve.pdf()?.starts_with(b"%PDF-"));
    assert!(curve.save("unsupported.invalid").is_err());
    Ok(())
}

#[test]
fn chart_ticks_lie_at_equal_distances() -> Result<()> {
    let samples: Vec<_> = (1..=12).map(|n| (Int::from(n), Int::from(5))).collect();
    let svg = curve("cells", "n", &samples)?.svg();
    let ticks = svg.split(r#"y="362" text-anchor="middle" font-size="13">"#).skip(1);
    let label = |rest: &str| rest.split_once('<').unwrap().0.parse::<i32>().unwrap();
    let ticks: Vec<_> = ticks.map(label).collect();
    assert!(ticks.len() > 2);
    assert!(ticks.windows(3).all(|t| t[1] - t[0] == t[2] - t[1]), "{ticks:?}");
    Ok(())
}
