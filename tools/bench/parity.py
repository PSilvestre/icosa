"""Compare the ISL test corpus with islpy and the release parity example."""

import argparse
import ast
import hashlib
import json
import random
import re
import select
import subprocess
from collections import Counter, defaultdict
from pathlib import Path

import islpy as isl


def literals():
    source = Path("references/isl/isl_test.c").read_text()
    string = r'"(?:[^"\\]|\\.)*"'
    seen = set()
    for group in re.finditer(r"(?:" + string + r"\s*)+", source):
        try:
            text = "".join(ast.literal_eval(s) for s in re.findall(string, group[0]))
        except (SyntaxError, ValueError):
            continue
        if text.count("{") == 1 and text.rstrip().endswith("}") and text not in seen:
            seen.add(text)
            yield text


class Worker:
    process = None

    def __init__(self, timeout):
        self.timeout = timeout

    def close(self):
        if self.process:
            self.process.kill()
            self.process.wait()
            self.process = None

    def request(self, operation, text):
        if not self.process:
            self.process = subprocess.Popen(
                ["target/release/examples/parity"],
                stdin=subprocess.PIPE,
                stdout=subprocess.PIPE,
                text=True,
            )
        worker = self.process
        worker.stdin.write(operation + " " + text.replace("\n", " ") + "\n")
        worker.stdin.flush()
        if not select.select([worker.stdout], [], [], self.timeout)[0]:
            self.close()
            return "timeout", None, f"exceeded {self.timeout}s"
        line = worker.stdout.readline()
        if not line:
            self.close()
            return "crash", None, f"worker exit {worker.returncode}"
        status, ns, result = line.rstrip("\n").split("\t", 2)
        return status, int(ns), result


def params(value):
    space = value.get_space()
    kind = isl.dim_type.param
    return [space.get_dim_name(kind, i) for i in range(space.dim(kind))]


def expected(ctx, value, row):
    op = row["op"]
    if op == "compose":
        return value.apply_range(value.reverse())
    if op in ("domain", "range"):
        return getattr(value, op)()
    if op not in ("lexmin", "lexmax"):
        return value
    try:
        return getattr(value, op)()
    except isl.Error as error:
        if "unbounded optimum" not in str(error):
            raise
        # ISL can report an unbounded disjunct even when another one wins.
        # Remove every dominated pair and check for a missing input fiber.
        row["isl_unbounded"] = str(error)
        ctx.reset_operations()
        outputs = value.range()
        order = outputs.lex_lt_union_set if op == "lexmin" else outputs.lex_gt_union_set
        best = value.subtract(value.apply_range(order(outputs)))
        return best if best.domain().is_equal(value.domain()) else None


def extrema(ctx, check, count):
    """Bounded output tuples with a shared witness and a free size parameter."""
    rng = random.Random(927)
    for index in range(count):
        m = rng.randint(2, 11)
        a, b, c, d = (rng.randint(1, 5) for _ in range(4))
        k, offset = rng.randint(1, 4), rng.randint(-4, 4)
        dims = rng.choice(["x", "x,y"])
        y = "i" if dims == "x" else "y"
        text = f"[N]->{{S[i]->T[{dims}]: -N<=i<=N and -2*N<=x<=N and "
        if y == "y":
            text += "-N<=y<=2*N and "
        text += (
            f"exists (q: -N<=q<=N and {m}*q>=x+{a}*i and {m}*q<={y}+{b}*N "
            f"and {c}*x+{d}*{y}+{offset}>=i+{k}*q)"
        )
        if index % 2:
            text += f" and (x-{y}+{k}*i)%{a + 1}=0"
        text += "}"
        ctx.reset_operations()
        value = isl.Map.read_from_str(ctx, text)
        for op in ("lexmin", "lexmax"):
            check("generated", op, text, value, index=index)


def same_extremum(source, result, reference, op):
    # First prove inclusion without complementing the reference union.
    order = isl.Map.lex_lt if op == "lexmin" else isl.Map.lex_gt
    worse = source.apply_range(order(source.range().get_space()))
    if not result.is_subset(source) or not result.intersect(worse).is_empty():
        return False
    # For the converse, simplify each candidate in the context of one
    # reference piece. No candidate needs to cover the piece by itself.
    candidates = result.compute_divs().get_basic_maps()
    candidates.sort(key=lambda c: c.dim(isl.dim_type.div))
    for piece in reference.get_basic_maps():
        remaining = piece.to_map()
        for candidate in candidates:
            if piece.intersect(candidate).is_empty():
                continue
            remaining = remaining.subtract(candidate.to_map().gist(piece.to_map()))
            if remaining.is_empty():
                break
        else:
            if not remaining.is_empty():
                return False
    return True


def disjoint_domains(ctx, text):
    # Preserve the worker's piece boundaries before ISL can coalesce them.
    prefix, body = text.split("{")
    domains = []
    for clause in body.split("}")[0].split(";"):
        piece = isl.Map.read_from_str(ctx, prefix + "{" + clause + "}")
        region = piece.domain()
        if any(not region.intersect(prior).is_empty() for prior in domains):
            return False
        domains.append(region)
    return True


def same_value(value, result):
    # ISL 0.28 can assert even on comparing { rat: [x] : 2x=1 } to
    # itself. Identical normalized rational constraints suffice directly.
    if isinstance(value, isl.UnionSet) and value.isa_set() and result.isa_set():
        a, b = value.as_set(), result.as_set()
        if any(p.is_rational() for p in a.get_basic_sets()):
            if not all(p.is_rational() for p in b.get_basic_sets()):
                return False
            if a.plain_is_equal(b):
                return True
    return value.is_equal(result)


def compare(ctx, value, row):
    rust = row["rust"]
    ctx.reset_operations()
    try:
        source = value
        value = expected(ctx, value, row)
        if value is None:
            return {"unbounded": "both_unbounded", "ok": "unequal"}.get(rust, rust)
        if rust != "ok":
            return "unequal" if rust == "unbounded" else rust
        ctx.reset_operations()
        result = type(value).read_from_str(ctx, row["answer"])
        if row["source"] == "generated":
            row["pieces"] = row["answer"].count(";") + 1
            if not disjoint_domains(ctx, row["answer"]):
                return "overlap"
            ctx.reset_operations()
            equal = same_extremum(source, result, value, row["op"])
        else:
            equal = same_value(value, result)
        if not equal:
            row["expected"] = str(value)
            return "unequal"
        if params(value) != params(result):
            row["expected_params"] = params(value)
            return "schema"
    except isl.Error as error:
        row["oracle"] = str(error)
        return "oracle_error"
    return "verified_by_order" if "isl_unbounded" in row else "ok"


def upstream(ctx, check):
    for text in literals():
        for kind, reader in (("set", isl.UnionSet), ("map", isl.UnionMap)):
            ctx.reset_operations()
            try:
                value = reader.read_from_str(ctx, text)
                break
            except isl.Error:
                pass
        else:
            continue  # Upstream also contains non-set and non-map test data.
        status = check("literal", kind, text, value)
        ctx.reset_operations()
        check("printed", kind, str(value), value)
        if kind == "map":
            for op in ("domain", "range"):
                check("literal", op, text, value)
        if status not in ("ok", "schema"):
            continue
        if kind == "set":
            check("literal", "simplify", text, value)
        else:
            check("literal", "compose", text, value)
            ctx.reset_operations()
            if value.isa_map():
                for op in ("lexmin", "lexmax"):
                    check("literal", op, text, value)


def captures(ctx, check, files):
    ctx.set_max_operations(0)
    for path in files:
        fields = dict(re.findall(r'(\w+): "([^"]*)"', path.read_text()))
        for channel in ("domain", "validity", "proximity", "coincidence"):
            kind, reader = (
                ("set", isl.UnionSet) if channel == "domain" else ("map", isl.UnionMap)
            )
            text = fields[channel]
            value = reader.read_from_str(ctx, text)
            source = {"file": str(path), "channel": channel}
            check("capture", kind, text, value, **source)
            members = []
            getattr(value, f"foreach_{kind}")(members.append)
            for member in members:
                expected = getattr(reader, f"from_{kind}")(member)
                check("member", kind, str(member), expected, **source)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--output", type=Path, default=Path("target/bench/parity.jsonl")
    )
    parser.add_argument("--timeout", type=float, default=2)
    parser.add_argument("--isl-operations", type=int, default=500_000)
    parser.add_argument("--captures", nargs="+", type=Path, default=[])
    parser.add_argument(
        "--extrema", type=int, help="run only this many seeded maps in both directions"
    )
    args = parser.parse_args()
    if args.extrema is not None and (args.extrema < 1 or args.captures):
        parser.error("--extrema takes a positive count and runs separately from --captures")
    args.output.parent.mkdir(parents=True, exist_ok=True)
    ctx = isl.Context()
    ctx.set_on_error(isl.on_error.CONTINUE)
    ctx.set_max_operations(args.isl_operations)
    worker = Worker(args.timeout)
    counts = defaultdict(Counter)
    version = isl.isl_version().strip()
    source_revision = subprocess.check_output(
        ["git", "-C", "references/isl", "rev-parse", "HEAD"], text=True
    ).strip()
    binary = Path("target/release/examples/parity")
    build = hashlib.sha256(binary.read_bytes()).hexdigest()

    def check(source, op, text, value, **metadata):
        rust, ns, answer = worker.request(op, text)
        row = dict(
            source=source,
            case=hashlib.sha256(text.encode()).hexdigest()[:16],
            isl_source=source_revision,
            isl_operations=ctx.get_max_operations(),
            worker=build,
            op=op,
            input=text,
            rust=rust,
            ns=ns,
            answer=answer,
            isl=version,
            **metadata,
        )
        status = row["status"] = compare(ctx, value, row)
        counts[source, op][status] += 1
        print(json.dumps(row), file=output, flush=True)
        return status

    try:
        with args.output.open("w") as output:
            if args.extrema is None:
                upstream(ctx, check)
                captures(ctx, check, args.captures)
            else:
                extrema(ctx, check, args.extrema)
    finally:
        worker.close()
    for (source, op), statuses in sorted(counts.items()):
        print(source, op, sum(statuses.values()), dict(statuses))
    seen = set().union(*counts.values())
    if seen & {"unequal", "crash", "schema", "error"} or (args.extrema and seen != {"ok"}):
        raise SystemExit(1)


if __name__ == "__main__":
    main()
