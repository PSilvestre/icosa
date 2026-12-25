"""Markup shared by the worked examples and their prediction questions."""

import re
from html import escape


def study(
    title,
    context,
    visual,
    takeaway,
    predict,
    options,
    correct,
    why,
    *,
    invite="",
    trace="",
    reasons=None,
):
    if invite:
        visual = f'<p class="invite">{invite}</p>' + visual
    diagram = f'<div class="explain">{trace}</div>' if trace else ""
    buttons = []
    for option in options:
        reason = (reasons or {}).get(option, "")
        buttons.append(
            f'<button type="button" aria-pressed="false" data-right="{int(option == correct)}" data-hint="{escape(reason)}">{escape(option)}</button>'
        )
    return f"""
    <h2 class="study-title">{escape(title)}</h2>
    <p class="setup">{context}</p>
    <div class="visual">{visual}</div>
    <p class="rule">{takeaway}</p>
    <section class="task">
    <h3 class="prompt">Predict the next case</h3><p>{predict}</p>
    <div class="choices">{join(buttons)}</div>
    <div class="response" aria-live="polite">
    <div class="feedback"></div>
    <div class="solution" hidden><span class="hint"></span><strong>{escape(correct)}.</strong> {why}{diagram}</div></div></section>"""


def typeset(content):
    """Keep short comparisons together and use a mathematical minus sign."""
    pattern = r"(?<![\w/])(?:[a-zA-Z0-9]+|i\+j|j\+2|−1|\(−1\))(?: [=≤≥×<>] (?:[A-Za-z0-9]+|−\d+|\(−1\)))+"

    def text(fragment):
        if fragment.startswith("<"):
            return fragment
        signed = re.sub(r"(?<![a-zA-Z0-9])-(?=\d)", "−", fragment)
        return re.sub(
            pattern,
            lambda m: m.group(0).replace(" ", "\u00a0").replace("<", "&lt;"),
            signed,
        )

    return "".join(
        text(fragment) for fragment in re.split(r"(<[a-zA-Z/][^>]*>)", content)
    )


def join(seq):
    return "".join(map(str, seq))


def item(value, kind=""):
    return f'<span class="token-key {kind}">{value}</span>'


def legend(*pairs):
    return '<div class="legend">' + join(item(x, c) for x, c in pairs) + "</div>"


def col(title, body, sub=""):
    return (
        f"<section><h3>{title}</h3>{body}"
        + (f'<p class="sub">{sub}</p>' if sub else "")
        + "</section>"
    )


def pair(*items):
    return '<div class="pair">' + join(items) + "</div>"


def td(v, i, head):
    val, mark = v if type(v) is tuple else (v, "")
    tag = "th" if i == 0 or head else "td"
    attr = ' scope="col"' if head else ' scope="row"' if i == 0 else ""
    return f'<{tag}{attr} class="{mark}">{val}</{tag}>'


def tr(row, head=False):
    return "<tr>" + join(td(v, i, head) for i, v in enumerate(row)) + "</tr>"


def tab(labels, rows, cls=""):
    return (
        '<table class="'
        + cls
        + '"><thead>'
        + tr(labels, True)
        + "</thead><tbody>"
        + join(tr(r) for r in rows)
        + "</tbody></table>"
    )


def note(s):
    return f'<div class="note">{s}</div>'


def hi(x):
    return (x, "hi")


def warn(x):
    return (x, "warn")


def ok(x):
    return (x, "ok")


def sel(x):
    return (x, "sel")


gap = ("", "gap")


def grid(rows, cols, fn, axis=""):
    return tab([axis, *cols], [[i] + [fn(i, j) for j in cols] for i in rows], "grid")


def sequence(*pieces):
    return (
        '<div class="chain">'
        + join(
            ("<b>→</b>" if i else "") + item(*(x if type(x) == tuple else (x, "")))
            for i, x in enumerate(pieces)
        )
        + "</div>"
    )


def branch(root, left, right, ordered=False):
    return (
        '<div class="tree"><strong>'
        + root
        + "</strong><div><div>"
        + left
        + "</div><em>"
        + ("→" if ordered else "")
        + "</em><div>"
        + right
        + "</div></div></div>"
    )


def xy(*v):
    return "[" + ",".join(map(str, v)) + "]"


def variants(*cases):
    return (
        '<div class="variants"><div class="switch" role="group" aria-label="Compare cases">'
        + join(
            f'<button aria-pressed="{str(not i).lower()}">{name}</button>'
            for i, (name, _) in enumerate(cases)
        )
        + "</div>"
        + join(
            f'<section class="view" {"" if i == 0 else "hidden"}><h3 class="print">{name}</h3>{body}</section>'
            for i, (name, body) in enumerate(cases)
        )
        + "</div>"
    )


def horizontal(indices, rows, axis=""):
    return tab([axis, *indices], [[label, *vals] for label, vals in rows], "strip")


def at(indices, sets, axis=""):
    return horizontal(
        indices,
        [
            (label, [hi("●") if i in vals else "·" for i in indices])
            for label, vals in sets
        ],
        axis,
    )
