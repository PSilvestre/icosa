use crate::{Figure, Frame};
use icosa::{Name, Point, Space};
use std::fmt::{self, Display, Write};

pub(crate) const INK: &str = "#171717";
pub(crate) const BLUE: &str = "#006ba6";
pub(crate) const TEAL: &str = "#00796b";
pub(crate) const ORANGE: &str = "#b84c00";
pub(crate) const PURPLE: &str = "#78449e";
pub(crate) const RED: &str = "#b32636";
pub(crate) const SLATE: &str = "#546477";

pub(crate) fn escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for c in s.chars() {
        match c {
            '&' => out.push_str("&amp;"),
            '<' => out.push_str("&lt;"),
            '>' => out.push_str("&gt;"),
            '"' => out.push_str("&quot;"),
            '\'' => out.push_str("&apos;"),
            '\t' | '\n' | '\r' => out.push(c),
            '\0'..='\u{1f}' | '\u{fffe}' | '\u{ffff}' => out.push('\u{fffd}'),
            _ => out.push(c),
        }
    }
    out
}

pub(crate) fn short(value: impl Display, max: usize) -> String {
    let label = value.to_string();
    if label.chars().count() > max {
        format!("{}…", label.chars().take(max - 1).collect::<String>())
    } else {
        label
    }
}

/// A label of at most `max` characters. The name gives way first, so that points of one space
/// keep different labels.
pub(crate) fn short_point(point: &Point, max: usize) -> String {
    let label = point.to_string();
    if label.chars().count() <= max {
        return label;
    }
    let bare = match point.space.parts() {
        Some((left, right)) => Space::pair(Name::ANONYMOUS, left.clone(), right.clone()),
        None => Space::tuple(Name::ANONYMOUS, point.space.arity()),
    };
    let Ok(space) = bare else { return short(label, max) };
    let bare = Point { space, coordinates: point.coordinates.clone() }.to_string();
    let length = bare.chars().count();
    if length + 2 <= max {
        let name = point.space.name().to_string();
        let start = name.chars().take(max - length - 1).collect::<String>();
        return format!("{start}…{bare}");
    }
    if length <= max {
        return bare;
    }
    let head = max / 2;
    let start = bare.chars().take(head).collect::<String>();
    let end = bare.chars().skip(length - (max - head - 1)).collect::<String>();
    format!("{start}…{end}")
}

/// Append a text that no other tuple space has. Quotes delimit names with brackets or commas.
fn spell(space: &Space, key: &mut String) {
    write!(key, "{:?}", space.name().to_string()).unwrap();
    if let Some((left, right)) = space.parts() {
        key.push('[');
        spell(left, key);
        spell(right, key);
        key.push(']');
    } else if *space != Space::PARAMETERS {
        write!(key, "{}", space.arity()).unwrap();
    }
}

pub(crate) fn px(n: usize) -> f64 {
    f64::from(u32::try_from(n).expect("bounded layout"))
}

impl Frame {
    /// The space above the body for a caption.
    fn top(&self) -> u32 {
        if self.caption.is_empty() { 0 } else { 36 }
    }

    /// The part of the drawing to show: its left and top edge, width and height.
    fn view(&self) -> [u32; 4] {
        let alone = self.alone.filter(|_| self.caption.is_empty());
        alone.unwrap_or([0, 0, 900, self.height + self.top()])
    }

    pub(super) fn full_height(&self) -> u32 {
        self.view()[3]
    }

    pub(super) fn svg(&self) -> String {
        let top = self.top();
        let [left, start, width, height] = self.view();
        let mut svg = format!(
            r##"<svg xmlns="http://www.w3.org/2000/svg" role="img" aria-label="Icosa diagram" width="{width}" height="{height}" viewBox="{left} {start} {width} {height}" style="max-width:100%;height:auto" font-family="DejaVu Sans, sans-serif" fill="#171717"><rect x="{left}" y="{start}" width="{width}" height="{height}" fill="white"/>"##
        );
        if top != 0 {
            write!(svg, r#"<text x="30" y="26" font-size="16">{}</text>"#, escape(&self.caption))
                .unwrap();
        }
        write!(svg, r#"<g transform="translate(0 {top})">{}</g></svg>"#, self.body).unwrap();
        svg
    }
}

#[derive(Clone, Copy)]
pub(crate) enum Link {
    Arrow(&'static str, &'static str),
    /// An arrow between two dots. The last number bends it, as a share of its length.
    Curve(&'static str, &'static str, f64),
    Line(&'static str),
}

pub(crate) struct Panel {
    body: String,
    height: u32,
    size: usize,
    scope: String,
    alone: Option<[u32; 4]>,
}

impl Write for Panel {
    fn write_str(&mut self, s: &str) -> fmt::Result {
        self.size = self.size.saturating_add(s.len());
        if self.size <= crate::MAX_BYTES {
            self.body.push_str(s);
        }
        Ok(())
    }
}

impl Panel {
    pub(crate) fn new(title: &str, height: u32) -> Self {
        let mut p =
            Self { body: String::new(), height, size: 0, scope: String::new(), alone: None };
        let title = escape(title);
        write!(p, r#"<text x="30" y="35" font-size="20" font-weight="bold">{title}</text>"#)
            .unwrap();
        p
    }

    pub(crate) fn text(&mut self, x: f64, y: f64, label: impl Display, size: f64, anchor: &str) {
        write!(
            self,
            r#"<text x="{x}" y="{y}" text-anchor="{anchor}" font-size="{size}">{}</text>"#,
            escape(&label.to_string())
        )
        .unwrap();
    }

    pub(crate) fn line(&mut self, x1: f64, y1: f64, x2: f64, y2: f64, stroke: &str) {
        write!(self, r#"<line x1="{x1}" y1="{y1}" x2="{x2}" y2="{y2}" stroke="{stroke}"/>"#)
            .unwrap();
    }

    pub(crate) fn arrow(
        &mut self,
        (x1, y1): (f64, f64),
        (x2, y2): (f64, f64),
        color: &str,
        dash: &str,
    ) {
        let angle = (y2 - y1).atan2(x2 - x1).to_degrees();
        let length = (y2 - y1).hypot(x2 - x1);
        write!(
            self,
            r#"<g transform="translate({x1} {y1}) rotate({angle})"><line x2="{}" stroke="{color}" stroke-width="2" stroke-dasharray="{dash}" stroke-linecap="round"/><path transform="translate({} 0)" d="M0 0L-10 -4V4Z" fill="{color}"/></g>"#,
            length - 8.0, length,
        )
        .unwrap();
    }

    fn curve(
        &mut self,
        (x1, y1): (f64, f64),
        (x2, y2): (f64, f64),
        color: &str,
        dash: &str,
        bend: f64,
    ) {
        let (cx, cy) =
            (f64::midpoint(x1, x2) - bend * (y2 - y1), f64::midpoint(y1, y2) + bend * (x2 - x1));
        let length = (x2 - cx).hypot(y2 - cy);
        let (dx, dy) = ((x2 - cx) / length, (y2 - cy) / length);
        let (tx, ty) = (x2 - 7.0 * dx, y2 - 7.0 * dy);
        let (bx, by) = (tx - 9.0 * dx, ty - 9.0 * dy);
        write!(
            self,
            r#"<path d="M{x1:.1} {y1:.1}Q{cx:.1} {cy:.1} {bx:.1} {by:.1}" fill="none" stroke="{color}" stroke-width="2" stroke-dasharray="{dash}"/><path d="M{tx:.1} {ty:.1}L{:.1} {:.1}L{:.1} {:.1}Z" fill="{color}"/>"#,
            bx - 4.0 * dy, by + 4.0 * dx, bx + 4.0 * dy, by - 4.0 * dx,
        )
        .unwrap();
    }

    pub(crate) fn rect(&mut self, x: f64, y: f64, w: f64, h: f64, fill: &str, stroke: &str) {
        write!(
            self,
            r#"<rect x="{x}" y="{y}" width="{w}" height="{h}" fill="{fill}" stroke="{stroke}"/>"#
        )
        .unwrap();
    }

    pub(crate) fn circle(&mut self, x: f64, y: f64, r: f64, fill: &str, stroke: &str) {
        write!(self, r#"<circle cx="{x}" cy="{y}" r="{r}" fill="{fill}" stroke="{stroke}"/>"#)
            .unwrap();
    }

    pub(crate) fn isolate(&mut self, witness: usize) {
        self.scope = format!("w{witness}:");
    }

    fn key(&self, point: &Point) -> String {
        let mut key = String::new();
        spell(&point.space, &mut key);
        write!(key, "{:?}", point.coordinates).unwrap();
        format!("{}{}", self.scope, escape(&key))
    }

    /// Open a group with a tooltip.
    pub(crate) fn titled(&mut self, title: &str) {
        write!(self, "<g><title>{}</title>", escape(title)).unwrap();
    }

    pub(crate) fn point(&mut self, point: &Point) {
        let name = escape(&point.to_string());
        write!(self,r#"<g data-key="{}" tabindex="0" role="button" aria-label="{name}"><title>{name}</title>"#,self.key(point)).unwrap();
    }

    pub(crate) fn edge(
        &mut self,
        from: &Point,
        to: &Point,
        start: (f64, f64),
        end: (f64, f64),
        link: Link,
    ) {
        let connector = if matches!(link, Link::Line(..)) { "—" } else { "→" };
        write!(
            self,
            r#"<g data-from="{}" data-to="{}"><title>{} {connector} {}</title>"#,
            self.key(from),
            self.key(to),
            escape(&from.to_string()),
            escape(&to.to_string())
        )
        .unwrap();
        match link {
            Link::Arrow(color, dash) => self.arrow(start, end, color, dash),
            Link::Curve(color, dash, bend) => self.curve(start, end, color, dash, bend),
            Link::Line(color) => self.line(start.0, start.1, end.0, end.1, color),
        }
    }

    pub(crate) fn end(&mut self) {
        self.write_str("</g>").unwrap();
    }

    /// Show only this part when the panel is the whole figure.
    pub(crate) fn alone(&mut self, left: f64, top: f64, right: f64, bottom: f64) {
        let round = |x: f64| -> u32 {
            format!("{:.0}", x.clamp(0.0, 32768.0)).parse().expect("a rounded coordinate")
        };
        let (x, y) = (round(left), round(top));
        self.alone = Some([x, y, round(right) - x, round(bottom) - y]);
    }

    pub(crate) fn finish(self) -> crate::Result<Figure> {
        crate::check_size(self.size)?;
        let (body, height, alone) = (self.body, self.height, self.alone);
        Ok(Figure { frames: vec![Frame { body, height, caption: String::new(), alone }] })
    }
}
