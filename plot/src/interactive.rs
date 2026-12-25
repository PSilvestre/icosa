use crate::{Figure, draw::escape};
use std::fmt::Write;

impl Figure {
    /// Offline HTML with keyboard selection, linked neighbors and a sample slider.
    pub fn html(&self) -> String {
        let mut html = String::from(
            r#"<!doctype html><html lang="en"><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Icosa</title>
<style>
body{max-width:900px;margin:auto;background:white;color:#171717;font:14px/1.5 "DejaVu Sans",sans-serif}
header{position:sticky;top:0;padding:12px 3.33%;background:white;border-bottom:1px solid #ccc}
label{display:flex;align-items:center;gap:16px}
input{flex:1}
svg{display:block}
[data-key]{cursor:pointer}
.dim{opacity:.17}
.selected{outline:2px solid;outline-offset:3px}
.related{outline:1px dashed;outline-offset:2px}
.linked line,.linked path{stroke-width:2.5}
</style><header>"#,
        );
        if self.frames.len() > 1 {
            write!(
                html,
                r#"<label><b></b><input type="range" min="0" max="{}" value="0"></label>"#,
                self.frames.len() - 1
            )
            .unwrap();
        }
        html.push_str(r#"<output aria-live="polite"></output></header>"#);
        for (i, frame) in self.frames.iter().enumerate() {
            let hidden = if i == 0 { "" } else { " hidden" };
            write!(
                html,
                r#"<section data-caption="{}"{hidden}>{}</section>"#,
                escape(&frame.caption),
                frame.svg()
            )
            .unwrap();
        }
        html.push_str("<script>");
        html.push_str(include_str!("viewer.js"));
        html.push_str("</script></html>");
        html
    }

    /// Sandboxed notebook display. Every output has a private document.
    pub fn iframe(&self) -> String {
        let height = (self.height() + 84).min(780);
        format!(
            r#"<iframe sandbox="allow-scripts" title="Icosa" width="900" height="{height}" style="max-width:100%;border:0" srcdoc="{}"></iframe>"#,
            escape(&self.html())
        )
    }
}
