"""Compare observed and earliest releases for one finite order of work."""

from collections import Counter, defaultdict
from collections.abc import Iterable

Point = tuple[str, tuple[int, ...]]


def _peak(starts, ends):
    live = peak = 0
    at = None
    for i, (acquire, release) in enumerate(zip(starts, ends)):
        live += acquire
        if live > peak:
            peak, at = live, i
        live -= release
    return peak, at


def locality(distances: Iterable[int]) -> dict:
    """Absolute event distances, counting adjacent events as one step."""
    total = count = longest = 0
    for distance in distances:
        total += distance
        count += 1
        longest = max(longest, distance)
    return {
        "near_pairs": count,
        "mean_near_steps": total / count if count else None,
        "max_near_steps": longest if count else None,
    }


def analyze(
    events: Iterable[Point],
    required: Iterable[tuple[Point, Point]],
    allocations: Iterable[tuple[Point, Point, int]],
    near: Iterable[tuple[Point, Point]] = (),
) -> dict:
    """Supply one (producer, release, bytes) triple per physical allocation.

    Only release endpoints that never produce are movable. Include all
    required predecessors, including alias and transfer completions.
    Acquires count before releases at a shared event. A delayed byte-step
    is one extra byte held across one fixed event. The eager order need
    not admit an affine schedule.
    """
    points = list(events)
    index = {}
    for i, point in enumerate(points):
        if not (
            isinstance(point, tuple)
            and len(point) == 2
            and isinstance(point[0], str)
            and isinstance(point[1], tuple)
            and all(type(x) is int for x in point[1])
        ):
            raise ValueError(f"Invalid event {point!r}")
        if point in index:
            raise ValueError(f"Repeated event {point!r}")
        index[point] = i

    def position(point):
        try:
            return index[point]
        except (KeyError, TypeError) as error:
            raise ValueError(f"Unknown event {point!r}") from error

    starts = [0] * len(points)
    ends = [0] * len(points)
    spans = []
    ready = {}
    for producer, release, size in allocations:
        p, r = position(producer), position(release)
        if p > r:
            raise ValueError(f"Release {release!r} precedes producer {producer!r}")
        if type(size) is not int or size < 0:
            raise ValueError(f"Invalid allocation size {size!r}")
        starts[p] += size
        ends[r] += size
        ready[r] = max(ready.get(r, p), p)
        spans.append((p, r, size))
    for p, _, _ in spans:
        ready.pop(p, None)

    # Each movable event inherits its latest fixed predecessor through release chains.
    successors = defaultdict(list)
    for before, after in required:
        a, b = position(before), position(after)
        if a >= b:
            raise ValueError(f"Required order violated by {before!r} -> {after!r}")
        if b in ready:
            if a in ready:
                successors[a].append(b)
            else:
                ready[b] = max(ready[b], a)

    eager = [0] * len(points)
    steps = []
    work = delayed = worst_cost = 0
    worst = None
    for i, size in enumerate(ends):
        if i in ready:
            for b in successors.get(i, ()):
                ready[b] = max(ready[b], ready[i])
            lag = work - steps[ready[i]]
            delayed += lag > 0
            if size * lag > worst_cost:
                worst_cost, worst = size * lag, points[i]
        else:
            work += 1
        steps.append(work)
        eager[ready.get(i, i)] += size

    peak, at = _peak(starts, ends)
    by_producer = Counter()
    delay = Counter()
    for p, r, size in spans:
        name = points[p][0]
        if size and p <= at <= r:
            by_producer[name] += size
        lag = steps[r] - steps[ready.get(r, r)]
        if size and lag:
            delay[name] += size * lag
    return {
        **locality(abs(position(b) - position(a)) for a, b in near),
        "peak_bytes": peak,
        "peak_at": points[at] if at is not None else None,
        "peak_by_producer": dict(by_producer.most_common()),
        "eager_peak_bytes": _peak(starts, eager)[0],
        "delayed_byte_steps": delay.total(),
        "delay_by_producer": dict(delay.most_common()),
        "delayed_releases": delayed,
        "worst_release": worst,
    }
