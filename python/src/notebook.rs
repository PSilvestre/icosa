//! Self-contained notebook views. Only small finite objects get a diagram.
use engine::{
    Result, Values,
    algebra::{Key, Union},
    runtime,
};
use std::fmt::Write;

fn escape(text: &str) -> String {
    text.replace('&', "&amp;").replace('<', "&lt;").replace('>', "&gt;")
}

fn card(title: &str, body: &str) -> String {
    format!(
        r#"<div style="font:13px/1.6 ui-monospace,monospace;max-width:640px;overflow:auto;border:1px solid #8799a566;border-radius:8px;padding:12px"><strong>{}</strong>{body}</div>"#,
        escape(title)
    )
}

pub(super) fn schedule(title: &str, loops: &str) -> String {
    let mut body = String::new();
    let text: String = loops.chars().take(2000).collect();
    for line in text.lines().take(64) {
        let indent = line.len() - line.trim_start().len();
        let label = escape(line.trim_start());
        let color = if indent == 0 { "#0d9488" } else { "#8193ab88" };
        write!(body,r#"<div style="margin-left:{indent}ch;border-left:3px solid {color};padding-left:1ch;white-space:pre">{label}</div>"#).unwrap();
    }
    if text.len() < loops.len() || text.lines().nth(64).is_some() {
        body.push_str("… Call loops() for the complete schedule.");
    }
    card(title, &body)
}

/// The result of `draw`, or None if it fails or needs more than a small amount of work.
pub(super) fn attempt<T>(draw: impl FnOnce() -> Result<T>) -> Option<T> {
    runtime::with_budget(4096, draw).ok().flatten()
}

/// Show the constraints of a set or relation, with its `diagram` if it is finite and small.
pub(super) fn preview<K: Key>(
    label: &str,
    data: &Union<K>,
    diagram: impl FnOnce(&Values) -> icosa_plot::Result<icosa_plot::Figure>,
) -> String {
    let pieces = data.piece_count();
    if pieces > 64 {
        return card(label, &format!("<div>{pieces} pieces · call str() for the full input</div>"));
    }
    let text = format!("{data:#}");
    let caption = escape(&text.chars().take(2000).collect::<String>());
    let suffix = if text.chars().nth(2000).is_some() { "…" } else { "" };
    let figure = if data.parameters().is_empty() {
        attempt(|| Ok(diagram(&Values::new()).ok())).flatten()
    } else {
        None
    };
    let diagram = figure
        .filter(|figure| figure.height() <= 1050)
        .map(|figure| figure.svg())
        .filter(|svg| svg.len() <= 96 * 1024)
        .unwrap_or_default();
    card(label, &format!(r#"<div style="white-space:pre-wrap">{caption}{suffix}</div>{diagram}"#))
}
