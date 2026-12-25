"""Worked examples shared by notebook feedback and the reading edition."""

from pathlib import Path

import marimo as mo

from . import _foundations, _schedules, _systems
from ._layout import typeset

_ASSETS = Path(__file__).parent.parent / "public"
_CASES = {
    "sites": _foundations.example_sites,
    "spaces": _foundations.example_spaces,
    "strides": _foundations.example_strides,
    "relations": _foundations.example_relations,
    "functions": _foundations.example_functions,
    "composition": _foundations.example_composition,
    "products": _foundations.example_products,
    "powers": _foundations.example_powers,
    "formulas": _foundations.example_formulas,
    "projection": _foundations.example_projection,
    "division": _foundations.example_division,
    "extrema": _foundations.example_extrema,
    "context": _foundations.example_context,
    "hulls": _foundations.example_hulls,
    "quasi": _foundations.example_quasi,
    "pieces": _foundations.example_pieces,
    "pullback": _foundations.example_pullback,
    "counting": _foundations.example_counting,
    "extraction": _foundations.example_extraction,
    "accesses": _foundations.example_accesses,
    "tags": _foundations.example_tags,
    "guards": _foundations.example_guards,
    "dependences": _foundations.example_dependences,
    "kills": _foundations.example_kills,
    "boundary": _foundations.example_boundary,
    "dense": _foundations.example_dense,
    "schedules": _schedules.example_schedules,
    "transform": _schedules.example_transform,
    "tiles": _schedules.example_tiles,
    "fusion": _schedules.example_fusion,
    "trees": _schedules.example_trees,
    "farkas": _schedules.example_farkas,
    "waves": _schedules.example_waves,
    "rewrites": _schedules.example_rewrites,
    "bands": _schedules.example_bands,
    "expansion": _schedules.example_expansion,
    "extension": _schedules.example_extension,
    "search": _schedules.example_search,
    "parameters": _systems.example_parameters,
    "demand": _systems.example_demand,
    "precision": _systems.example_precision,
    "memory": _systems.example_memory,
    "reuse": _systems.example_reuse,
    "storage": _systems.example_storage,
    "objectives": _systems.example_objectives,
    "frontier": _systems.example_frontier,
    "budget": _systems.example_budget,
    "rust": _systems.example_rust,
    "c": _systems.example_c,
    "cuda": _systems.example_cuda,
    "shards": _systems.example_shards,
    "events": _systems.example_events,
    "footprints": _systems.example_footprints,
    "recomputation": _systems.example_recomputation,
    "streaming": _systems.example_streaming,
    "distributed": _systems.example_distributed,
}


def render(slug):
    """Render a fixed example independently of the notebook's current controls."""
    if slug not in _CASES:
        return None
    content = typeset(_CASES[slug]())
    return (
        f'<div class="ic-practice" id="worked-{slug}">'
        f'<div data-study="{slug}">{content}</div></div>'
    )


def notebook(slug):
    """Show the same prediction exercise in a self-contained marimo frame."""
    html = render(slug)
    if not html:
        return None
    style = (_ASSETS / "practice.css").read_text()
    script = (_ASSETS / "practice.js").read_text()
    return mo.iframe(
        f'<!doctype html><html lang="en"><meta charset="utf-8">'
        f"<style>body{{margin:0}}{style}</style>{html}<script>{script}</script></html>",
        height="600px",
    )
