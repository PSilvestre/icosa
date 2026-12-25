"""SVG grids, lattice points and relation diagrams for executable chapters."""

from collections import Counter
from html import escape

import marimo as mo


def trace(caption, columns, rows, *, focus=(), errors=(), ticks=None):
    """Draw a labelled grid. None leaves a gap. Coordinates are (row, column)."""
    columns = list(columns)
    rows = [(label, list(values)) for label, values in rows]
    labels = [str(x) for x in columns]
    labels.extend(str(v) for _, row in rows for v in row if v is not None)
    width = max(50, 16 + 9 * max(map(len, labels)))
    margin = 24 + 9 * max(len(str(label)) for label, _ in rows)
    size = margin + width * len(columns)
    height = 32 + 38 * len(rows)
    parts = [
        f'<svg role="img" aria-label="{escape(caption)}" viewBox="0 0 {size} {height}" '
        f'style="width:{size}px;min-width:{int(size * 0.82)}px;max-width:100%;'
        'font:14px system-ui;font-variant-numeric:tabular-nums" '
        'text-anchor="middle" fill="currentColor">'
    ]

    def text(x, y, value, anchor="middle"):
        parts.append(
            f'<text x="{x}" y="{y}" text-anchor="{anchor}">{escape(str(value))}</text>'
        )

    for col, title in enumerate(columns):
        text(margin + width * (col + 0.5), 19, title)
    for i, (label, values) in enumerate(rows):
        y = 30 + 38 * i
        text(margin - 12, y + 21, label, "end")
        if len(values) != len(columns):
            raise ValueError(f"{label} needs one value per column")
        for j, value in enumerate(values):
            x = margin + width * j
            if (i, j) in errors:
                color = "#b63d20"
            elif (i, j) in focus:
                color = "#09766e"
            else:
                color = None
            if ticks and (i, j) in ticks:
                parts.append(f'<g data-step="{ticks[i, j]}">')
            if color:
                fill = f'fill="{color}"'
            else:
                fill = f'fill-opacity="{0.09 if value is not None else 0.02}"'
            parts.append(
                f'<rect x="{x + 2}" y="{y}" width="{width - 4}" height="33" rx="3" {fill}/>'
            )
            if value is not None:
                if color:
                    parts.append('<g fill="white">')
                text(x + width / 2, y + 21, value)
                if color:
                    parts.append("</g>")
            if ticks and (i, j) in ticks:
                parts.append("</g>")
    parts.append("</svg>")
    if ticks:
        return _playback(caption, "".join(parts), height, Counter(ticks.values()))
    return mo.vstack(
        [
            mo.md(f"**{caption}**"),
            mo.Html('<div style="overflow-x:auto">' + "".join(parts) + "</div>"),
        ]
    )


def _activity(counts):
    last = max(counts)
    if max(counts.values()) == 1:
        return ""
    width = 32 * (last + 1)
    parts = [
        f'<svg role="img" aria-label="Active operations per step" width="{width}" '
        f'height="145" viewBox="0 0 {width} 145" font-size="13" text-anchor="middle" fill="currentColor">'
    ]
    for step in range(last + 1):
        x = step * 32 + 16
        h = counts[step] * 84 / max(counts.values())
        parts.append(
            f'<g data-step="{step}"><rect x="{x - 13}" y="{112 - h}" width="26" '
            f'height="{h}" rx="3" fill-opacity=".09"/>'
            f'<text x="{x}" y="{125 - h}">{counts[step]}</text></g>'
            f'<text x="{x}" y="133">{step}</text>'
        )
    parts.append("</svg>")
    return "<div><b>Active operations per step</b><br>" + "".join(parts) + "</div>"


def _playback(caption, svg, height, counts):
    activity = _activity(counts)
    controls = f"""
    <!doctype html>
    <style>
    body {{font:14px system-ui;color:#172135;background:white;margin:0}}
    header {{display:flex;align-items:center;gap:12px;padding:12px 0}}
    input {{min-width:40px;flex:1;accent-color:#09766e}}
    button {{color:inherit;background:white;border:1px solid #879799;border-radius:4px;
             font:inherit;padding:5px 12px}}
    .now rect {{fill:#09766e;fill-opacity:1}}
    .now text {{fill:white}}
    .past rect {{fill:#09766e;fill-opacity:.16}}
    main {{display:flex;align-items:center;gap:12px 40px;flex-wrap:wrap}}
    main div {{max-width:100%;overflow-x:auto}}
    </style>
    <strong>{escape(caption)}</strong>
    <header>
      <button>Play</button>
      <input type="range" min="0" max="{max(counts)}" value="0" aria-label="Time step">
      <output aria-live="polite"></output>
    </header>
    <main><div>{svg}</div>{activity}</main>"""
    script = """
    <script>
    if (window.frameElement) {
        new ResizeObserver(([entry]) => {
            window.frameElement.style.height = Math.ceil(entry.contentRect.height) + "px";
        }).observe(document.body);
    }
    const slider = document.querySelector("input");
    const play = document.querySelector("button");
    let timer;
    function stop() {
        clearInterval(timer);
        timer = null;
        play.textContent = "Play";
    }
    function draw() {
        const t = slider.valueAsNumber;
        document.querySelector("output").textContent = "Step " + t + " / " + slider.max;
        for (const cell of document.querySelectorAll("[data-step]")) {
            cell.classList.toggle("now", Number(cell.dataset.step) === t);
            cell.classList.toggle("past", Number(cell.dataset.step) < t);
        }
        if (t === Number(slider.max)) stop();
    }
    slider.oninput = () => { stop(); draw(); };
    play.onclick = () => {
        if (timer) return stop();
        if (slider.value === slider.max) slider.value = 0;
        play.textContent = "Pause";
        draw();
        timer = setInterval(() => { slider.stepUp(); draw(); }, 750);
    };
    draw();
    </script>"""
    return mo.iframe(controls + script, height=f"{height + 105}px")


def _picture(caption, width, height, marks):
    title = escape(caption)
    return mo.Html(
        f'<div style="overflow-x:auto"><svg role="img" aria-label="{title}" '
        f'viewBox="0 0 {width} {height}" font-size="14" font-family="system-ui" '
        'style="max-width:100%;font:14px system-ui" text-anchor="middle" '
        f'fill="currentColor"><title>{title}</title>{"".join(marks)}</svg></div>'
    )


def lattice(caption, xs, ys, points, *, axes=("i", "j"), removed=(), project=False):
    """Mark included points, counterexamples and optional vertical projections."""
    xs, ys = list(xs), list(ys)
    points, removed = set(points), set(removed)
    step = min(49, 525 // max(len(xs), len(ys)))
    top = 43
    floor = top + (len(ys) - 1) * step
    width = 112 + step * (len(xs) - 1)
    marks = [
        f'<text x="26" y="18">{escape(axes[1])}</text>',
        f'<text x="{width - 18}" y="{floor + 28}">{escape(axes[0])}</text>',
    ]
    for j, y in enumerate(reversed(ys)):
        v = top + j * step
        marks.append(f'<text x="26" y="{v + 5}">{y}</text>')
        marks.append(
            f'<path d="M47 {v}H{width - 36}" stroke="currentColor" opacity=".16"/>'
        )
    for i, x in enumerate(xs):
        u = 60 + i * step
        marks.append(
            f'<path d="M{u} 30V{floor + 11}" stroke="currentColor" opacity=".16"/>'
        )
        if project and any(px == x for px, _ in points):
            marks.append(
                f'<rect x="{u - 13}" y="{floor + 15}" width="26" height="23" rx="4" fill="#08786a"/>'
            )
            ink = "white"
        else:
            ink = "currentColor"
        marks.append(f'<text x="{u}" y="{floor + 32}" fill="{ink}">{x}</text>')
        for j, y in enumerate(reversed(ys)):
            v = top + j * step
            if (x, y) in removed:
                marks.append(
                    f'<path d="M{u - 5} {v - 5}l10 10m-10 0l10 -10" stroke="#cf502e" stroke-width="3"/>'
                )
            elif (x, y) in points:
                marks.append(
                    f'<circle cx="{u}" cy="{v}" r="6" fill="#08786a"><title>({x}, {y})</title></circle>'
                )
            else:
                marks.append(f'<circle cx="{u}" cy="{v}" r="2" opacity=".36"/>')
    return _picture(caption, width, floor + 46, marks)


def arrows(caption, columns, links, *, start=None):
    """Draw consecutive relations, highlighting every path from one chosen input."""
    width = 556
    height = 52 + 39 * max(len(items) for _, items in columns)
    marks = []
    active = {start} if start is not None else set(columns[0][1])
    previous = {}
    for i, (title, items) in enumerate(columns):
        x = 68 + i * (width - 136) // (len(columns) - 1)
        marks.append(f'<text x="{x}" y="20" font-weight="600">{escape(title)}</text>')
        positions = {
            item: (x, 36 + (height - 36) * (2 * j + 1) // (2 * len(items)))
            for j, item in enumerate(items)
        }
        if i:
            reached = set()
            for a, b in sorted(links[i - 1]):
                u, v = previous[a]
                _, w = positions[b]
                color = "#08786a" if a in active else "currentColor"
                if a in active:
                    reached.add(b)
                opacity = 1 if a in active else 0.22
                marks.append(
                    f'<g opacity="{opacity}" stroke="{color}" stroke-width="2" fill="none">'
                    f'<path d="M{u + 50} {v}C{u + 94} {v} {x - 94} {w} {x - 53} {w}m-7 -4l7 4 -7 4"/></g>'
                )
            active = reached
        for item, (u, v) in positions.items():
            color = "#08786a" if item in active else "currentColor"
            marks.append(
                f'<rect x="{u - 50}" y="{v - 14}" width="100" height="28" rx="6" fill="{color}" fill-opacity=".09" stroke="{color}"/>'
            )
            marks.append(f'<text x="{u}" y="{v + 5}">{escape(str(item))}</text>')
        previous = positions
    return _picture(caption, width, height, marks)


def interval(caption, ticks, endpoint, points):
    """Compare the right endpoint of a segment with the lattice points on it."""
    left = 20
    spacing = 63
    origin = ticks[0]
    width = left * 2 + spacing * (ticks[-1] - origin)
    stop = left + spacing * float(endpoint - origin)
    marks = [
        f'<path d="M{left} 60H{width - left}" stroke="currentColor" opacity=".3"/>',
        f'<path d="M{left} 60H{stop}" stroke="#08786a" stroke-width="6"/>',
        f'<text x="{stop}" y="17">{endpoint}</text>',
        f'<path d="M{stop} 24v24m-5 -6l5 6 5 -6" fill="none" stroke="#cf502e" stroke-width="2"/>',
    ]
    for tick in ticks:
        x = left + spacing * (tick - origin)
        fill = "#08786a" if tick in points else "currentColor"
        radius = 8 if tick in points else 3
        marks.append(f'<circle cx="{x}" cy="60" r="{radius}" fill="{fill}"/>')
        marks.append(f'<text x="{x}" y="90">{tick}</text>')
    return _picture(caption, width, 102, marks)
