"""Compare a bounded sample of a saved raw_problem.isl with patched ISL."""

import re
import subprocess
import sys
from collections import Counter
from pathlib import Path

import islpy as isl


def compare(path):
    fields = dict(re.findall(r'(\w+): "([^"]*)"', path.read_text()))
    context = isl.Set(fields["context"]).params()
    if not context.from_params().move_dims(
        isl.dim_type.set, 0, isl.dim_type.param, 0, context.dim(isl.dim_type.param)
    ).is_singleton():
        raise ValueError("expected fixed parameters")
    domain = isl.UnionSet(fields["domain"]).intersect_params(context).project_out_all_params()
    small = isl.UnionSet.empty(domain.get_space())

    def select(space):
        nonlocal small
        if space.is_bounded() and space.count_val().to_python() <= 16:
            small = small.add_set(space)

    domain.foreach_set(select)
    expected = Counter()
    channels = ["validity", "proximity", "coincidence"]
    for name in channels:
        pairs = isl.UnionMap(fields[name]).intersect_params(context).project_out_all_params()
        bounded = pairs.intersect_domain(small).intersect_range(small)
        bounded.foreach_map(lambda m: collect(expected, name, m))

    lines = [fields[key] for key in ["context", "domain", *channels]]
    result = subprocess.run(
        ["cargo", "run", "--locked", "--quiet", "--example", "compare"],
        input="\n".join([*lines, str(small)]),
        stdout=subprocess.PIPE,
        text=True,
        check=True,
    )
    actual = Counter(result.stdout.splitlines())
    if actual != expected:
        raise ValueError(f"missing {(expected-actual).most_common(3)}, extra {(actual-expected).most_common(3)}")
    print(f"{small.n_set()}/{domain.n_set()} spaces, {actual.total()} matching pairs")


def collect(expected, name, relation):
    source = relation.get_tuple_name(isl.dim_type.in_)
    target = relation.get_tuple_name(isl.dim_type.out)
    split = relation.dim(isl.dim_type.in_)

    def record(point):
        axis = isl.dim_type.set
        coords = [str(point.get_coordinate_val(axis, i)) for i in range(point.get_space().dim(axis))]
        left, right = ",".join(coords[:split]), ",".join(coords[split:])
        expected[f"{name} {source}[{left}] {target}[{right}]"] += 1

    relation.wrap().flatten().foreach_point(record)


if __name__ == "__main__":
    compare(Path(sys.argv[1]))
