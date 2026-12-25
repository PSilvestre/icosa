"""Lesson figures shared by the live notebooks and the reading edition."""

from html import escape
from math import atan2, cos, sin
from pathlib import Path

import marimo as mo

_ASSETS = Path(__file__).parent / "public"
_STYLE = f"<style data-figures>{(_ASSETS / 'figures.css').read_text()}</style>"
_PLAYER = (_ASSETS / "player.js").read_text()


def study(title, body, caption="", answer="", *, problem=False, step=None, frames=None):
    """Render the computed case. A playback frame contains markup, caption and answer."""
    heading = f'<div class="question">{title}</div>'
    verdict = "explain wrong" if problem else "explain"

    def content(markup, note, result):
        return "".join(
            (
                markup,
                f'<div class="note">{note}</div>' if note else "",
                f'<div class="{verdict}">{result}</div>' if result else "",
            )
        )

    if frames is None:
        return mo.Html(
            f'{_STYLE}<div class="ic-figure">{heading}{content(body, caption, answer)}</div>'
        )

    last = len(frames) - 1
    if step is None or not 0 <= step <= last:
        raise ValueError("Choose an existing frame for the reading edition")
    views = "".join(
        f'<div data-frame="{i}"{"" if i == step else " hidden"}>{content(*frame)}</div>'
        for i, frame in enumerate(frames)
    )
    return mo.iframe(
        f"""<!doctype html><html lang="en"><style>body{{margin:0}}</style>{_STYLE}
        <div class="ic-figure">
        {heading}
        <div class="playback">
        <button data-play>Play</button>
        <button data-back aria-label="Previous step">−</button>
        <input aria-label="Step" type="range" min="0" max="{last}" value="{step}">
        <button data-next aria-label="Next step">+</button>
        <output aria-live="polite">Step {step} / {last}</output>
        </div>{views}</div><script>{_PLAYER}</script></html>""",
        height="490px",
    )


def inspect_plot(plot):
    """Keep the full, linked graph available after the worked example."""
    return mo.Html(
        "<details data-inspection><summary>Inspect the full Icosa graph</summary>"
        "<p>Choose an item to follow its connections. Scroll for the full graph.</p>"
        '<div style="overflow:auto" tabindex="0"><div style="width:900px">'
        f"{mo.as_html(plot.interactive()).text}</div></div></details>"
    )


def panel(title, body, sub=""):
    note = f'<p class="small">{sub}</p>' if sub else ""
    return f"<div><h3>{title}</h3>{body}{note}</div>"


def pair(*panels):
    return f'<div class="pair">{"".join(panels)}</div>'


def key(*items):
    labels = "".join(f'<span class="{cls}">{label}</span>' for label, cls in items)
    return f'<div class="key">{labels}</div>'


def table(label, head, body, cls=""):
    headings = ""
    if head is not None:
        columns = "".join(f'<th scope="col">{title}</th>' for title in head)
        headings = f"<thead><tr>{columns}</tr></thead>"
    return (
        f'<table aria-label="{escape(label)}" class="{cls}">{headings}'
        f"<tbody>{body}</tbody></table>"
    )


def row(html):
    return f"<tr>{html}</tr>"


def th(value):
    return f'<th scope="row">{value}</th>'


def td(value, cls=""):
    return f'<td class="{cls}">{value}</td>'


def state(time, step):
    return "now" if time == step else "done" if time < step else "idle"


def bars(counts, step):
    """Use a zero baseline. Keep the count readable even above short bars."""
    high = max(1, max(counts))
    marks = "".join(
        f'<div><b style="height:{90 * count / high:g}px" class="{state(i, step)}">'
        f"<em>{count}</em></b><span>{i}</span></div>"
        for i, count in enumerate(counts)
    )
    return f'<div class="bars">{marks}</div><p class="small cent">Step →</p>'


def minus(n):
    return str(n).replace("-", "−")


def svg(w, h, label, inner):
    return (
        f'<svg role="img" aria-label="{escape(label)}" viewBox="0 0 {w} {h}" '
        f'width="{w}" height="{h}" text-anchor="middle" fill="currentColor" xmlns="http://www.w3.org/2000/svg">{inner}</svg>'
    )


def text(x, y, value, cls="", anchor="middle"):
    return (
        f'<text class="{cls}" x="{x}" y="{y}" text-anchor="{anchor}">'
        f"{escape(str(value))}</text>"
    )


def line(x, y, u, v, stroke="#b0c5bf", width=1, attr=""):
    return (
        f'<path d="M{x} {y}L{u} {v}" fill="none" stroke="{stroke}" '
        f'stroke-width="{width}" {attr}/>'
    )


def rect(x, y, w, h, fill="#edf1ef", stroke="none", sw=1):
    return (
        f'<rect x="{x}" y="{y}" width="{w}" height="{h}" fill="{fill}" '
        f'stroke="{stroke}" stroke-width="{sw}" rx="3"/>'
    )


def dot(x, y, r, fill="#006552", stroke="none", sw=1):
    return (
        f'<circle cx="{x}" cy="{y}" r="{r}" fill="{fill}" '
        f'stroke="{stroke}" stroke-width="{sw}"/>'
    )


def arrow(x, y, u, v, bad=False):
    ink = "#a12c16" if bad else "#15474b"
    angle = atan2(v - y, u - x)
    ends = " ".join(
        f"{u - 8 * cos(a):.2f},{v - 8 * sin(a):.2f}"
        for a in (angle - 0.47, angle + 0.47)
    )
    dash = 'stroke-dasharray="4 3"' if bad else ""
    return (
        line(x, y, u, v, ink, 2, dash)
        + f'<polygon points="{u},{v} {ends}" fill="{ink}"/>'
    )
