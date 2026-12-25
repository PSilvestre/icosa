"""Time full compiler inputs. Use ISL to verify each exported instance schedule."""

import argparse
import hashlib
import json
import os
import re
import statistics
import subprocess
import sys
import time
from pathlib import Path

import islpy as isl


def verify(schedule, domain, validity, unique):
    if not schedule.domain().is_equal(domain) or not schedule.is_single_valued():
        raise ValueError("incorrect coverage or multiple timestamps per instance")
    if unique:
        # The exported rank precedes the zero-padded coordinate suffix.
        # Distinct ranks and per-map injectivity prove global injectivity
        # without constructing every pair of statement spaces.
        maps = []
        schedule.foreach_map(maps.append)
        width = max(m.dim(isl.dim_type.in_) for m in maps)
        ranks = set()
        for mapping in maps:
            axis = mapping.dim(isl.dim_type.out) - width - 1
            rank = mapping.plain_get_val_if_fixed(isl.dim_type.out, axis).to_python()
            if rank in ranks or not mapping.is_injective():
                raise ValueError("distinct instances have the same timestamp")
            ranks.add(rank)
    clock = isl.MultiUnionPwAff.from_union_map(schedule)
    if not validity.lex_ge_at_multi_union_pw_aff(clock).is_empty():
        raise ValueError("schedule violates strict dependence order")
    return clock


def depth(clock, domain, validity, unique):
    """Count affine coordinates and maps that still need ordering inside each prefix."""
    levels = clock.dim(isl.dim_type.out)
    if unique:
        spaces = []
        domain.foreach_set(spaces.append)
        levels -= 1 + max(s.dim(isl.dim_type.set) for s in spaces)
    tied = []
    for i in range(levels):
        axis = isl.MultiUnionPwAff.from_union_pw_aff(clock.get_union_pw_aff(i))
        validity = validity.eq_at_multi_union_pw_aff(axis)
        tied.append(validity.n_map())
    return {"levels": levels, "tied_validity_maps": tied}


def alignment(pairs, outer):
    # Count complete statement-pair maps. One missed instance is a miss.
    def key(space):
        return space.get_tuple_name(isl.dim_type.set), space.dim(isl.dim_type.set)

    times = {}

    def index(mapping):
        times[key(mapping.get_space().domain())] = mapping

    isl.UnionMap.from_multi_union_pw_aff(outer).foreach_map(index)
    gaps = []

    def visit(mapping):
        space = mapping.get_space()
        source = times[key(space.domain())]
        target = times[key(space.range())]
        delta = mapping.apply_domain(source).apply_range(target).deltas()
        gaps.append(max(-delta.dim_min_val(0).to_python(), delta.dim_max_val(0).to_python()))

    pairs.foreach_map(visit)
    return {
        "fully_aligned": gaps.count(0), "maps": len(gaps),
        "max_gap": max(gaps, default=0), "sum_of_max_gaps": sum(gaps),
    }


def replay(path, engine, runs, check_only=False):
    fields = dict(re.findall(r'(\w+): "([^"]*)"', path.read_text()))
    context = isl.Set(fields["context"]).params()
    domain = isl.UnionSet(fields["domain"]).intersect_params(context)
    channels = ["validity", "proximity", "coincidence"]
    text = "\n".join(fields[key] for key in ["context", "domain", *channels])
    validity, proximity, coincidence = [
        isl.UnionMap(fields[name]).intersect_domain(domain).intersect_range(domain)
        for name in channels
    ]
    times = []
    stats = {}
    if engine == "isl":
        options = isl.ScheduleConstraints.on_domain(domain).set_context(context)
        options = options.set_validity(validity).set_proximity(proximity).set_coincidence(coincidence)
        for _ in range(runs):
            start = time.perf_counter_ns()
            result = options.compute_schedule()
            times.append(time.perf_counter_ns() - start)
            print(f"ISL solve {times[-1] / 1e6:.3f} ms", file=sys.stderr, flush=True)
        schedule = result.get_map().intersect_domain(domain)
    else:
        previous = None
        for _ in range(runs):
            proc = subprocess.run(
                [os.getenv("POLY_COMPARE", "target/release/examples/compare"), engine], input=text, text=True,
                capture_output=True, timeout=120, check=False,
                env={**os.environ, "POLY_CHECK_ONLY": "1"} if check_only else None,
            )
            if proc.returncode:
                raise RuntimeError(proc.stderr.strip())
            report, output = proc.stdout.splitlines()
            if previous is not None and previous != output:
                raise ValueError("schedule changed between timed runs")
            previous = output
            if check_only:
                stats = json.loads(report)
                for key, value in re.findall(r"(allocations|bytes_allocated|peak_kib)=(\d+)", proc.stderr):
                    stats[key] = int(value)
            else:
                times.append(int(report))
        schedule = isl.UnionMap(output)
        stats["schedule_sha256"] = hashlib.sha256(output.encode()).hexdigest()
    unique = engine != "isl"
    clock = verify(schedule, domain, validity, unique)
    outer = isl.MultiUnionPwAff.from_union_pw_aff(clock.get_union_pw_aff(0))
    metrics = depth(clock, domain, validity, unique)
    fixed = context.from_params().move_dims(
        isl.dim_type.set, 0, isl.dim_type.param, 0, context.dim(isl.dim_type.param)
    )
    if fixed.is_singleton():
        timeset = isl.UnionMap.from_multi_union_pw_aff(outer).range().project_out_all_params()
        if timeset.isa_set() and timeset.as_set().is_bounded():
            metrics["occupied_steps"] = timeset.as_set().count_val().to_python()
    if times:
        stats.update(samples_ns=times, median_ms=statistics.median(times)/1e6)
    print(json.dumps(dict(
        isl=isl.isl_version().strip(),
        coincidence=alignment(coincidence, outer), proximity=alignment(proximity, outer),
        file=str(path), engine=engine, spaces=domain.n_set(), validity_maps=validity.n_map(),
        verified=True, **metrics, **stats,
    )), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("files", type=Path, nargs="+")
    parser.add_argument("--engine", choices=["graph", "pluto", "feautrier", "weighted-pluto", "weighted-feautrier", "isl"], default="pluto")
    parser.add_argument("--runs", type=int, default=3)
    parser.add_argument("--check-only", action="store_true", help="verify Rust schedules once without timing")
    args = parser.parse_args()
    if args.runs < 1:
        parser.error("--runs must be positive")
    if args.check_only and args.engine == "isl":
        parser.error("--check-only requires a Rust scheduler")
    for file in args.files:
        replay(file, args.engine, 1 if args.check_only else args.runs, args.check_only)
