"""Course contents, navigation and exercise feedback shared by the notebooks."""

import re
import sys
from dataclasses import dataclass
from textwrap import dedent

import marimo as mo
import practice

PARTS = {
    "I · From a loop to a model": (1, 37),
    "II · Sets and relational algebra": (38, 2, 3, 39, 40, 41, 64),
    "III · Presburger arithmetic": (42, 43, 44, 45, 65, 68, 46, 47, 48, 66, 67),
    "IV · Symbolic functions and counting": (49, 50, 51, 4, 52, 69, 70),
    "V · Extracting the program model": (53, 5, 54, 55, 35),
    "VI · Dependence and dataflow analysis": (6, 7, 56, 57, 58, 59, 71),
    "VII · Scheduling and certificates": (
        8,
        9,
        10,
        11,
        12,
        13,
        60,
        14,
        15,
        72,
        73,
        74,
        75,
    ),
    "VIII · Diagnosing and repairing schedules": (22, 31, 32),
    "IX · Memory and optimization": (16, 17, 18, 19, 36, 20, 21, 33, 34),
    "X · Code generation and execution": (23, 76, 24, 25, 26, 27, 28, 29, 30),
    "XI · Complete programs": (61, 62, 63),
}
ORDER = [number for part in PARTS.values() for number in part]

LESSONS = [
    ("sites", "Integer sets and loop iterations"),
    ("strides", "Strides, conditions and holes"),
    ("relations", "Relations, images and preimages"),
    ("counting", "Parameters and symbolic counts"),
    ("accesses", "Array accesses and bounds"),
    ("dependences", "Which write reaches a read?"),
    ("order", "Flow, anti and output dependences"),
    ("schedules", "Timestamps and legality"),
    ("transform", "Reversal, interchange and skew"),
    ("tiles", "Strip mining and tiling"),
    ("fusion", "Fusion and distribution"),
    ("trees", "Split schedules and partial order"),
    ("farkas", "Farkas’ lemma for schedules"),
    ("solvers", "Pluto and Feautrier"),
    ("waves", "Parallel wavefronts"),
    ("demand", "Demand and unnecessary work"),
    ("precision", "Exact answers and conservative covers"),
    ("memory", "Live ranges and peak storage"),
    ("reuse", "Last readers and storage reuse"),
    ("objectives", "Competing scheduling objectives"),
    ("frontier", "Pareto frontiers and symbolic costs"),
    ("conflicts", "Cycles, failed orders and search limits"),
    ("rust", "From a schedule to Rust loops"),
    ("c", "Lowering an iteration domain to C"),
    ("cuda", "Mapping iterations to CUDA lanes"),
    ("layouts", "Tensor layouts and bank conflicts"),
    ("shards", "Sharding and data transfers"),
    ("events", "Scheduling an event graph"),
    ("footprints", "Which inputs does a tile need?"),
    ("recomputation", "Recomputation at tile boundaries"),
    ("search", "Explain and replay a search"),
    ("parameters", "Which input closes the cycle?"),
    ("budget", "Fit a clock to a memory budget"),
    ("improve", "Rank schedules and improve a seed"),
    ("guards", "Runtime bounds and conditional work"),
    ("storage", "Check an external buffer layout"),
    ("meaning", "What must a transformation preserve?"),
    ("spaces", "Tuple spaces and set algebra"),
    ("functions", "When is a relation a function?"),
    ("composition", "Composing and restricting relations"),
    ("products", "Products, wrapped pairs and distances"),
    ("formulas", "The language of integer loops"),
    ("projection", "Existence, projection and elimination"),
    ("universal", "Proving a condition for every access"),
    ("division", "Floors, remainders and negative indices"),
    ("extrema", "Lexicographic order and extreme points"),
    ("context", "Parameters, context and simplification"),
    ("hulls", "Sampling, scanning and safe approximations"),
    ("quasi", "From affine lines to staircases"),
    ("pieces", "Piecewise functions and their graphs"),
    ("pullback", "Changing coordinates by substitution"),
    ("periods", "Periodic counts and weighted work"),
    ("extraction", "Extracting a model from a loop nest"),
    ("aliases", "Aliases, records and physical layout"),
    ("tags", "Access sites and phases within a statement"),
    ("optional", "Possible and definite last writers"),
    ("kills", "Erasing a value without replacing it"),
    ("boundary", "Which values cross a region boundary?"),
    ("ambiguity", "Unordered writes and ambiguous sources"),
    ("coordinates", "Building a clock one coordinate at a time"),
    ("ranges", "Range maxima by wavefront"),
    ("streaming", "Streaming a two-stage filter"),
    ("distributed", "A filter across two devices"),
    ("powers", "How far along a path?"),
    ("constraints", "Reading the constraints of a relation"),
    ("affine", "Which equalities survive a hull?"),
    ("vertices", "When a vertex is not a visit"),
    ("fibers", "Strides that depend on the row"),
    ("guarded", "Missing costs and zero costs"),
    ("folds", "Choosing the cheapest available plan"),
    ("dense", "When every reader needs every writer"),
    ("rewrites", "Editing a schedule without breaking its promises"),
    ("bands", "Tiling one band of a schedule"),
    ("expansion", "Replicating a read safely"),
    ("extension", "Adding work with explicit effects"),
    ("scans", "Reading a generated loop tree"),
]


def filename(number):
    if number == 0:
        return "00_start.py"
    return f"{number:02}_{LESSONS[number - 1][0]}.py"


def _companion():
    return sys.platform == "emscripten" and mo.query_params().get("companion") == "1"


def _link(number, text):
    name = filename(number)
    href = f"?file={name}"
    if sys.platform == "emscripten":
        href = "./index.html" if number == 0 else f"./{name[:-3]}.html"
        if _companion():
            href += "?companion=1"
    return (
        f'<a href="{href}" target="_self" '
        f'style="text-decoration:underline;text-underline-offset:0.23em;'
        f'text-decoration-color:#adb6c0">{text}</a>'
    )


def contents():
    sections = []
    for position, number in enumerate(ORDER, 1):
        title = LESSONS[number - 1][1]
        part = next(title for title, group in PARTS.items() if number in group)
        if number == PARTS[part][0]:
            sections.append(
                [
                    (
                        '<h3 style="border-top:1px solid #adb6c0;padding:12px 0 4px;'
                        f'font-size:1.13rem;font-weight:600">{part}</h3>'
                    )
                ]
            )
        sections[-1].append(
            f'<p style="line-height:1.9"><small>{position:02}</small> &nbsp; {_link(number, title)}</p>'
        )
    grid = "".join(f"<section>{''.join(rows)}</section>" for rows in sections)
    return mo.Html(
        '<div style="display:grid;grid-template-columns:repeat(auto-fit,minmax(min(345px,100%),1fr));'
        f'gap:22px 40px">{grid}</div>'
    )


@dataclass(frozen=True)
class Lesson:
    number: int

    @staticmethod
    def read(text):
        """Resolve links to sibling notebooks in both marimo and the web export."""
        by_file = {filename(n): n for n in ORDER}

        def resolve(match):
            label, name = match.groups()
            return _link(by_file[name], " ".join(label.split()))

        return mo.md(re.sub(r"\[([^\]]+)\]\((\w+\.py)\)", resolve, dedent(text)))

    def intro(self, introduction):
        number = self.number
        part = next(title for title, group in PARTS.items() if number in group)
        position = ORDER.index(number)
        title = LESSONS[number - 1][1]
        links = [_link(0, "Contents")]
        if _companion():
            slug = LESSONS[number - 1][0]
            links.extend(
                [
                    f'<a href="/projects/icosa/guide/{slug}/">Reading edition</a>',
                    f'<a href="/projects/icosa/?example={slug}">Playground</a>',
                ]
            )
        if position:
            links.append(_link(ORDER[position - 1], "← Previous"))
        if position + 1 < len(ORDER):
            links.append(_link(ORDER[position + 1], "Next →"))
        return mo.vstack(
            [
                mo.Html(
                    '<div data-navigation style="display:flex;justify-content:space-between;'
                    'flex-wrap:wrap;gap:0.5rem">'
                    f"<small>{part} &nbsp; / &nbsp; Chapter {position + 1:02}</small>"
                    f"<small>{' &nbsp; '.join(links)}</small></div>"
                ),
                mo.md(f"# {title}\n\n{dedent(introduction).strip()}"),
            ]
        )

    def feedback(self, choice, expected, explanation, hint):
        if choice is None:
            return mo.md("*Choose an answer to check your reasoning.*")
        if choice != expected:
            return mo.callout(mo.md(f"**Try again.** {hint}"), kind="warn")
        position = ORDER.index(self.number)
        if position + 1 == len(ORDER):
            link = _link(0, "Return to course contents")
        else:
            following = ORDER[position + 1]
            link = _link(following, f"Next · {LESSONS[following - 1][1]} →")
        if _companion():
            slug = LESSONS[self.number - 1][0]
            link = (
                f'<a href="/projects/icosa/guide/{slug}/#practice-{slug}">'
                "Try the follow-up exercise</a> &nbsp; " + link
            )
        content = [mo.callout(mo.md(f"**Correct.** {explanation}"), kind="success")]
        exercise = practice.notebook(LESSONS[self.number - 1][0])
        if exercise is not None:
            content.append(exercise)
        return mo.vstack([*content, mo.Html(link)])
