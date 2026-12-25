"""Generate a domain-simplified variant of a saved solve."""

import json
from copy import deepcopy

import islpy as isl
from icosa import Case, Relation, Set


def simplify(saved: dict) -> dict:
    """Keep the original domain and prove each rule equivalent on that domain."""
    # Reject unknown fields and endpoints before either library can drop them.
    Case.from_json(json.dumps(saved))
    variant = deepcopy(saved)
    problem = variant["problem"]
    [options] = variant["solver"].values()
    domain = Set(problem["domain"])
    space = isl.UnionSet(problem["domain"])
    params = space.params()
    for rule in problem["rules"] + options["goals"]["preferences"]:
        original = Relation(rule["pairs"])
        before = original.restrict(domain, domain)
        pairs = isl.UnionMap(rule["pairs"])
        reduced = (
            pairs.gist_domain(space).gist_range(space).gist_params(params).coalesce()
        )
        text = str(reduced)
        after = Relation(text).restrict(domain, domain)
        if str(before) == str(after):
            continue

        expected = pairs.intersect_domain(space).intersect_range(space)
        if (
            before.parameters != after.parameters
            or not isl.UnionMap(str(after)).is_equal(expected)
            or before != after
        ):
            raise ValueError(f"simplification changed scoped pairs for {rule['name']}")
        rule["pairs"] = text
    return variant
