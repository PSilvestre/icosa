"""Rank and execute the serial schedules of a two-layer recurrent network."""

import argparse
import inspect
import itertools
import json
from fractions import Fraction
from importlib.metadata import version
from math import comb
from pathlib import Path

import icosa
import numpy as np

STEPS = 6
BATCH = 256
WIDTH = 128
STATE_BYTES = BATCH * WIDTH * np.dtype("float32").itemsize
WEIGHT_BYTES = 2 * WIDTH * WIDTH * np.dtype("float32").itemsize
PRICES = tuple(k / 4 for k in range(9))


def _orders():
    """Choose positions for layer A. No prefix can have more B calls than A."""
    for positions in itertools.combinations(range(2 * STEPS), STEPS):
        if all(pos <= 2 * i for i, pos in enumerate(positions)):
            yield "".join("A" if k in positions else "B" for k in range(2 * STEPS))


def _calls(order):
    for k, layer in enumerate(order):
        yield layer, order.count(layer, 0, k)


def _candidate(order):
    stamps = [f"{s}[{i}] -> [{k}]" for k, (s, i) in enumerate(_calls(order))]
    return {"name": order, "source": {"schedule_map": "{" + "; ".join(stamps) + "}"}}


def _request():
    def domain(name):
        return f"{{ {name}[i] : 0 <= i < {STEPS} }}"

    def link(source, target):
        return f"{{ {source}[i] -> {target}[i] : 0 <= i < {STEPS} }}"

    def before(name, pairs):
        return {"name": name, "kind": "before", "pairs": pairs}

    rules = [before("flow", link("A", "B"))]
    # Each layer loads once. Its next call reloads iff another layer intervenes.
    # For nonnegative integer work w, w - max(w - 1, 0) is that indicator.
    loads = [{"constant": 2}]
    for layer in "AB":
        for i in range(STEPS - 1):
            name = f"next{layer}{i}"
            rules.append(before(name, f"{{ {layer}[{i}] -> {layer}[{i + 1}] }}"))
            work = {"work": name}
            extra = {"positive": {"sum": [work, {"constant": -1}]}}
            loads.extend([work, {"product": [{"constant": -1}, extra]}])

    storage = {
        "values": domain("H"),
        "acquires": link("A", "H"),
        "holds": (
            f"{{ B[i] -> H[i] : 0 <= i < {STEPS}; "
            f"A[i+1] -> H[i] : 0 <= i < {STEPS - 1} }}"
        ),
        "backing": link("H", "X"),
        "bytes": f"{{ H[i] -> [{STATE_BYTES}]; X[i] -> [{STATE_BYTES}] }}",
        "pools": [
            {
                "name": "hidden",
                "allocations": domain("X"),
                "capacity": str(STEPS * STATE_BYTES),
            }
        ],
    }
    request = {
        "format": 1,
        "icosa": version("icosa"),
        "problem": {
            "domain": f"{{ A[i]:0<=i<{STEPS}; B[i]:0<=i<{STEPS} }}",
            "rules": rules,
        },
        "context": "{[]}",
        "request_limit": None,
        "workspace_limit": None,
        "machine": {"serial": {"limit": 2000, "costs": {}, "slots": None}},
        "storage": storage,
        "call": {"rank": {"candidates": [_candidate(order) for order in _orders()]}},
    }
    return request, {"sum": loads}


def _execute_all():
    """Run each order with one weight buffer. Check against layer-major inference."""
    rng = np.random.default_rng(42)
    inputs = rng.standard_normal((STEPS, BATCH, WIDTH), dtype=np.float32) * 0.12
    weights = {
        s: rng.standard_normal((2 * WIDTH, WIDTH), dtype=np.float32) * 0.0625
        for s in "AB"
    }
    zero = np.zeros_like(inputs[0])
    buffer = np.empty_like(weights["A"])

    def cell(x, previous, matrix):
        return np.tanh(np.concatenate((x, previous), axis=1) @ matrix)

    reference = inputs
    for layer in "AB":
        previous = zero
        outputs = []
        for x in reference:
            previous = cell(x, previous, weights[layer])
            outputs.append(previous)
        reference = np.stack(outputs)

    for order in _orders():
        states = {}
        outputs = []
        resident = None
        loads = 0
        peak = 0
        trace = []
        for layer, i in _calls(order):
            if layer != resident:
                np.copyto(buffer, weights[layer])
                resident = layer
                loads += 1
            if layer == "A":
                states[i] = cell(inputs[i], states[i - 1] if i else zero, buffer)
            else:
                outputs.append(cell(states[i], outputs[-1] if i else zero, buffer))

            # A state stays live through the last call that reads it.
            peak = max(peak, sum(h.nbytes for h in states.values()))
            trace.append({"live": list(states), "loads": loads})
            for j in list(states):
                if j < len(outputs) and (j + 1 in states or j == STEPS - 1):
                    del states[j]
        if states or np.stack(outputs).tobytes() != reference.tobytes():
            raise ValueError(f"{order}: incorrect output or retained state")
        yield order, {"trace": trace, "loads": loads, "peak": peak}


def _rank_at_price(request, loads, price):
    """Minimize peak state bytes + price × bytes copied with exact integer costs."""
    scale = Fraction(price)
    state_cost = {"product": [{"constant": scale.denominator}, {"peak": "hidden"}]}
    copy_cost = {"product": [{"constant": scale.numerator * WEIGHT_BYTES}, loads]}
    request["tiers"] = [{"worst": {"sum": [state_cost, copy_cost]}}]
    return json.loads(icosa.rank(json.dumps(request)))


def _story(request, loads, results):
    """Check all three animated objectives against the NumPy execution traces."""
    peak = {"peak": "hidden"}
    copied = {"product": [{"constant": WEIGHT_BYTES}, loads]}

    def minimize(*terms):
        request["tiers"] = [{"worst": term} for term in terms]
        return json.loads(icosa.rank(json.dumps(request)))

    reports = [
        minimize(peak, copied),
        minimize(copied),
        minimize({"sum": [peak, copied]}),
    ]
    expected = {}
    for order, run in results.items():
        state = run["peak"]
        transfers = run["loads"] * WEIGHT_BYTES
        expected[order] = ([state, transfers], [transfers], [state + transfers])

    plans = []
    for i, report in enumerate(reports):
        scores = {order: costs[i] for order, costs in expected.items()}
        order = _check_rank(report, scores)
        plans.append({"order": order, **results[order]})
    return plans


def _check_rank(report, scores):
    actual = {c["name"]: list(map(int, c["scores"])) for c in report["candidates"]}
    winner = report["winner"]
    if actual != scores or report["rejected"] or scores[winner] != min(scores.values()):
        raise ValueError(f"Incorrect scores or winner for {winner}")
    return winner


def _rank():
    request, loads = _request()
    results = dict(_execute_all())
    count = comb(2 * STEPS, STEPS) // (STEPS + 1)
    if len(results) != count:
        raise ValueError("Missing legal orders")

    winners = []
    for price in PRICES:
        report = _rank_at_price(request, loads, price)
        scale = Fraction(price)
        scores = {
            order: [
                run["peak"] * scale.denominator
                + run["loads"] * WEIGHT_BYTES * scale.numerator
            ]
            for order, run in results.items()
        }
        winner = _check_rank(report, scores)
        winners.append({"price": price, "order": winner, **results[winner]})

    points = sorted({(run["loads"], run["peak"]) for run in results.values()})
    return {
        "plans": winners,
        "story": _story(request, loads, results),
        "weightBytes": int(WEIGHT_BYTES),
        "stateBytes": int(STATE_BYTES),
        "points": points,
        "count": count,
        "version": request["icosa"],
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--weight", type=float, choices=PRICES, default=1, help="Price per byte copied"
    )
    args = parser.parse_args()
    report = _rank()
    report["initial"] = PRICES.index(args.weight)
    report["source"] = inspect.getsource(_rank_at_price)
    plan = report["plans"][report["initial"]]
    print(
        f"Icosa {report['version']} ranked {report['count']} orders. All outputs match byte for byte."
    )
    print(
        f"λ={args.weight:g}  {plan['order']}  {plan['loads']} weight loads  {plan['peak'] // 1024} KiB peak first-layer state"
    )
    template = Path(__file__).with_name("view.html").read_text()
    logo = Path("docs/logo-dark.svg").read_text()
    path = Path("target/rnn/index.html")
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(
        template.replace("<!--LOGO-->", logo).replace(
            "/*REPORT*/", json.dumps(report).replace("<", r"\u003c")
        )
    )
    print(path.resolve().as_uri())


if __name__ == "__main__":
    main()
