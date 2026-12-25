"""Teaching views of costs, execution order and storage lifetimes."""

from collections import Counter

import figures as f


def _bank_panel(pitch, requests):
    queues = [[] for _ in range(4)]
    for address, bank in requests:
        queues[bank].append(address)
    rounds = max(map(len, queues))

    def word(address, bank):
        served = queues[bank].index(address) + 1
        style = "done" if served == 1 else "bad"
        return f'<td data-round="{served}" class="{style}">{address}</td>'

    memory = []
    for address, bank in requests:
        cells = word(address, bank)
        for offset in range(1, pitch):
            cells += f.td(address + offset, "off" if offset >= 4 else "")
        memory.append(f.row(cells))
    service = []
    for r in range(4):
        cells = f.th(f"R{r + 1}")
        for bank, queue in enumerate(queues):
            cells += word(queue[r], bank) if r < len(queue) else f.td("", "idle")
        service.append(f.row(cells))
    count = "1 round" if rounds == 1 else f"{rounds} rounds"
    return (
        '<div class="bank-case">'
        f'<h3>Pitch {pitch}<span class="{"done" if rounds == 1 else "bad"}">{count}</span></h3>'
        "<div>Word addresses"
        + f.table(f"Pitch {pitch} in words", None, "".join(memory), "addresses")
        + "</div><div>Service by bank"
        + f.table(
            f"Pitch {pitch} by round and bank",
            ["", "B0", "B1", "B2", "B3"],
            "".join(service),
            "service",
        )
        + "</div></div>"
    )


def banks(layouts, selected):
    """Match the first word of each row to its service round in each layout."""
    panels = "".join(_bank_panel(pitch, items) for pitch, items in layouts.items())
    sequence = [b for _, b in layouts[selected]]
    return f.study(
        "Same four reads. How many rounds?",
        f'<div class="bank-cases">{panels}</div>'
        + f.key(("First round", "done"), ("Extra rounds", "bad"), ("Padding", "off")),
        "Read the first column down. Each boxed address appears again in its bank "
        "column (B0–B3). Each row R1–R4 is one round. Lower addresses go first.",
        f"Pitch {selected} sends the four reads to banks <b>{', '.join(map(str, sequence))}</b>. "
        "The busiest bank sets the time.",
        rounds=len(sequence),
    )


def frontier(costs, limit, *, across, up, selected=None):
    """Compare widths by work and space on fixed axes."""
    work, xs = across
    space, ys = up
    best = min((w for w, (_, m) in costs.items() if m <= limit), key=costs.get)

    def x(value):
        return 58 + 216 * (value - xs[0]) / (xs[-1] - xs[0])

    def y(value):
        return 305 - 240 * value / ys[-1]

    marks = [
        f.text(7, 18, f"Peak {space} ↑", "bold", "start"),
        f.rect(51, y(limit), 242, y(0) - y(limit), "#e2f1e9"),
    ]
    for m in ys:
        marks.append(f.text(43, y(m) + 5, m, "bold" if m == limit else "", "end"))
        if m == limit:
            marks.append(
                f.line(50, y(m), 293, y(m), "#234b47", 2, 'stroke-dasharray="4 3"')
            )
            marks.append(f.text(287, y(m) + 18, f"{limit} limit", "bold", "end"))
        else:
            marks.append(f.line(50, y(m), 293, y(m), "#c6d3cc"))
    marks.extend(f.text(x(t), 323, t) for t in xs)
    marks.append(f.text(165, 349, f"{work} →", "bold"))

    rows = []
    for w, (t, m) in costs.items():
        keep = not any(
            time <= t and size <= m and (time, size) != (t, m)
            for time, size in costs.values()
        )
        marks.append(
            f.dot(x(t), y(m), 5, "#006552" if keep else "white", "#173b3e", 1.8)
        )
        if w == best:
            marks.append(f.dot(x(t), y(m), 9, "none", "#122f34", 1.8))
        marks.append(f.text(x(t) + 12, y(m) - 5, f"w{w}", "bold", "start"))
        style = "now" if w == best else "done" if keep else ""
        rows.append(
            f.row(
                f.th(f"w{w}")
                + f.td(t, "focus" if w == selected else "")
                + f.td(m)
                + f.td("●" if keep else "○", style)
            )
        )
    chart = f.svg(314, 359, f"Width {best} wins within {limit} {space}", "".join(marks))
    table = f.table(
        "Width and costs", ["Width", work, space, "Frontier"], "".join(rows), "cost"
    )
    return f.pair(f.panel("One dot per width", chart), f.panel("Cost by width", table))


def allocation(title, clock, size):
    """Show the live bytes through each write and its corresponding read."""
    events = sorted(clock.pairs(), key=lambda p: p[1][1])
    live = set()
    order = []
    usage = []
    for (name, [i]), _ in events:
        if name == "W":
            live.add(i)
        order.append(
            f.td(f"{name}{i}", "now" if i == 0 else "done" if name == "W" else "idle")
        )
        usage.append(len(live) * size)
        if name == "R":
            live.remove(i)
    peak = max(usage)
    rows = []
    for start in range(0, len(events), 8):
        chunk = slice(start, start + 8)
        rows.append(f.row(f.th("Event") + "".join(order[chunk])))
        rows.append(
            f.row(
                f.th("Bytes")
                + "".join(
                    f.td(v, "focus" if v == peak else "flat") for v in usage[chunk]
                )
            )
        )
    return f.panel(
        f"{title} · {peak} bytes at peak",
        f.table("Live bytes during each operation", None, "".join(rows), "pipeline"),
    )


class _Timeline:
    def __init__(self, title, plan):
        steps = plan.steps
        self.duration = len(steps)
        self.title = f"{title} · {self.duration} steps · {plan.peak_bytes >> 20} MiB"
        self.labels = ["Step", "Decode", "Send", "Resize", "Active"]
        self.labels.extend(f"Slot {s}" for s in range(len(plan.capacities)))
        self.work = {}
        self.slots = {}
        self.times = {}
        for t, group in enumerate(steps):
            self.work["Active", t] = len(group)
            for (name, [i]), slot in group:
                self.work[name, t] = i
                self.times[name, i] = t
                if name == "Decode":
                    self.slots[i] = slot
        for i, slot in self.slots.items():
            for t in range(self.times["Decode", i], self.times["Send", i] + 1):
                self.work[f"Slot {slot}", t] = i

    def panel(self, photo, step, stop):
        def cell(label, t):
            value = self.work.get((label, t))
            if label == "Step":
                value = t
                style = "focus" if t == step else "flat"
            elif t >= self.duration:
                value = ""
                style = "off"
            elif value is None:
                value = "·"
                style = "idle"
            elif label == "Active":
                style = "flat"
            else:
                style = "now" if value == photo else "done"
            return f.td(value, style + (" chosen" if step == t else ""))

        rows = [
            f.row(f.th(label) + "".join(cell(label, t) for t in range(stop)))
            for label in self.labels
        ]
        return f.panel(self.title, f.table(self.title, None, "".join(rows), "pipeline"))


def pipeline(blocking, overlap, photo):
    """Align the blocking and overlapping runs on one clock."""
    serial = _Timeline("Blocking", blocking)
    parallel = _Timeline("Overlap", overlap)
    key = f.key(
        (f"Photo {photo}", "now"),
        ("Other photo", "done"),
        ("· Idle", "idle"),
        ("Finished", "off"),
    )
    answer = (
        "Both runs produce the first result after three steps. Overlap then finishes one photo per step. "
        f"Photo {photo} occupies slot {parallel.slots[photo]} during steps "
        f"{parallel.times['Decode', photo]} and {parallel.times['Send', photo]} with overlap."
    )
    frames = []
    for t in range(serial.duration):
        body = "<br>".join(
            run.panel(photo, t, serial.duration) for run in (serial, parallel)
        )
        send = parallel.work.get(("Send", t))
        decode = parallel.work.get(("Decode", t))
        if send is not None and decode is not None:
            why = f"Send {send} still holds one buffer when Decode {decode} needs a second."
        elif send is not None or decode is not None:
            why = "One decoder buffer is live with overlap."
        elif t < parallel.duration:
            why = "Resize finishes the last photo. Both decoder buffers are free."
        else:
            why = "With overlap, all four photos have finished."
        caption = (
            "Stage and slot rows show photo IDs. Active counts busy stages. "
            f"<b>Step {t}</b> is outlined. {why}"
        )
        frames.append((body + key, caption, answer))
    return f.study("What does overlap cost?", "", step=2, frames=frames)


def maxima(values, table):
    """Link one diagonal of computed maxima to its parallel work count."""
    n = len(values)
    waves = Counter(j - i for i, j in table)
    counts = [waves[t] for t in range(n)]

    def cell(i, j, t):
        if i > j:
            return f.td("", "off")
        value = table[i, j] if j - i <= t else "·"
        if (i, j) == (0, t):
            value = f'<span class="result">{value}</span>'
        elif t and (i, j) in [(1, t), (0, t - 1)]:
            value = f'<span class="operand">{value}</span>'
        return f.td(value, f.state(j - i, t))

    frames = []
    for t, count in enumerate(counts):
        rows = [
            f.row(f.th(i) + "".join(cell(i, j, t) for j in range(n))) for i in range(n)
        ]
        grid = f.table(
            "Interval maxima by endpoints", ["i ↓", *range(n)], "".join(rows)
        )
        body = (
            f'<p class="cent">Input by index from 0 &nbsp; <b class="mono">{values}</b></p><br>'
            + f.pair(
                f.panel("Values · right endpoint j across", grid),
                f.panel("Active intervals by step", f.bars(counts, t)),
            )
            + f.key(
                ("Done", "done"),
                ("Active", "now"),
                ("· Waiting", "idle"),
                ("Unused", "off"),
            )
        )
        caption = f"<b>Step {t} · {count} active.</b> Here j − i = {t}. "
        if t:
            caption += (
                f"The circles mark M[1,{t}] = {table[1, t]} and M[0,{t - 1}] = {table[0, t - 1]}. "
                f"The square takes the larger value, <b>M[0,{t}] = {table[0, t]}</b>."
            )
        else:
            caption += f"Each interval contains one input. The first square is M[0,0] = {values[0]}."
        answer = (
            "For [0,2], max(1,8) and max(3,1) share the 1. Repeating it leaves the maximum at 8. "
            "Adding the two sums would count the 1 twice, giving 13 instead of 12."
        )
        frames.append((body, caption, answer))
    return f.study("Which maxima can run together?", "", step=2, frames=frames)


def _squares(title, run, use, grouped):
    peak, events, out = run
    slots = peak // 4
    ticks = Counter(t for t, _, _, _ in events)
    rows = []
    if grouped:
        groups = "".join(
            f'<td class="tgroup" colspan="{width}">{t}</td>'
            for t, width in ticks.items()
        )
        rows.append(f.row(f.th("Tick") + groups))
    head = f.th("Slot")
    states = [[] for _ in range(slots)]
    results = f.th("Out")
    for _, op, i, values in events:
        style = "focus" if op == "Use" and i == use else "flat"
        head += f.td(f"{op[0]}{i}", style)
        results += f.td(out[i] if op == "Use" else "", style)
        for k, value in enumerate(values):
            style = "idle" if value is None else "done"
            if op == "Make" and k == i % slots:
                style = "now"
            if op == "Use":
                if k == i % slots or (i == len(out) - 1 and k == (i + 1) % slots):
                    style = "read last"
                elif k == (i + 1) % slots:
                    style = "read"
            states[k].append(f.td(value if value is not None else "", style))
    rows.append(f.row(head))
    rows.extend(f.row(f.th(k) + "".join(cells)) for k, cells in enumerate(states))
    rows.append(f.row(results))
    return f.panel(
        f"{title} · {slots} slots · {peak} bytes",
        f.table("Live squares per operation", None, "".join(rows), "stream"),
    )


def streaming(samples, batch, stream, use):
    """Show both checked executions through each square's final use."""
    body = (
        f'<p class="small">Inputs {", ".join(map(str, samples))} &nbsp; · &nbsp; M = Make &nbsp; · &nbsp; U = Use &nbsp; · &nbsp; Out = sum</p><br>'
        + _squares("Batch", batch, use, False)
        + "<br>"
        + _squares("Streaming", stream, use, True)
        + f.key(
            ("Write", "now"),
            ("Live", "done"),
            ("Read", "read"),
            ("Last read", "read last"),
            ("Free", "idle"),
        )
    )
    squares = [x * x for x in samples]
    left = squares[use]
    right = squares[use + 1]
    result = stream[2][use]
    caption = (
        f"Each column is one operation. In streaming tick {use + 1}, M{use + 1} writes before U{use} reads. "
        f"U{use} reads {left} + {right} = <b>{result}</b>."
    )
    if use + 2 < len(squares):
        early = squares[use + 2]
        answer = (
            f"U{use} finishes with slot {use % 2} before M{use + 2} overwrites it. "
            f"Move M{use + 2} ahead of U{use} and the sum becomes {early} + {right} = "
            f"<b>{early + right}</b> instead of {result}."
        )
    else:
        answer = f"U{use} is the last reader of both remaining squares. The two slots can now be released."
    return f.study("When can a slot be reused?", body, caption, answer)
