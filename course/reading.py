"""Turn the notebooks and the playground programs into the data of the website."""

import ast
import json
import runpy
from pathlib import Path
from textwrap import indent, wrap

from bs4 import BeautifulSoup
from lesson import CHAPTERS, filename

HERE = Path(__file__).parent
DEFAULT_PROGRAM = "product"

# The lessons of the earlier course that each notebook replaces. The website redirects them.
REPLACES = {
    "sets": "01_sites 02_strides 38_spaces 42_formulas",
    "relations": "03_relations 39_functions 40_composition 41_products 64_powers",
    "programs": "05_accesses 08_schedules 35_guards 37_meaning 53_extraction 54_aliases",
    "dependences": (
        "06_dependences 07_order 55_tags 56_optional 57_kills 58_boundary 59_ambiguity "
        "71_dense"
    ),
    "transformations": (
        "09_transform 10_tiles 11_fusion 12_trees 72_rewrites 73_bands 74_expansion "
        "75_extension"
    ),
    "scheduling": (
        "15_waves 20_objectives 22_conflicts 32_parameters 61_ranges"
    ),
    "solvers": "13_farkas 14_solvers 60_coordinates",
    "projection": (
        "43_projection 44_universal 46_extrema 47_context 48_hulls 65_constraints "
        "66_affine 67_vertices"
    ),
    "counting": (
        "04_counting 45_division 49_quasi 50_pieces 51_pullback 52_periods 69_guarded "
        "70_folds"
    ),
    "memory": "18_memory 19_reuse 36_storage 62_streaming",
    "footprints": (
        "16_demand 17_precision 27_shards 28_events 29_footprints "
        "30_recomputation 63_distributed"
    ),
    "code": "23_rust 24_c 25_cuda 26_layouts 68_fibers 76_scans",
    "costs": "21_frontier 31_search 33_budget 34_improve",
}


def _comment(solution):
    """Return the exercise above a solution as Python comments."""
    start = solution.find_previous(lambda tag: tag.string == "Exercise.").parent
    lines = []
    for block in [start, *start.find_next_siblings()]:
        text = block.get_text().strip()
        lines += text.splitlines() if block.name == "div" else wrap(text, 78)
    return indent("\n".join(lines), "# ", lambda line: True)


def _exercises(doc):
    """Mark every solution. Return for each one the code before it and its exercise."""
    code, exercises = [], []
    for element in doc.select("div.language-python, marimo-accordion"):
        if element.name == "marimo-accordion":
            exercises.append("\n\n".join([*code, _comment(element)]) + "\n")
            element.insert_before(
                doc.new_tag("div", attrs={"data-exercise": len(exercises) - 1})
            )
        elif not element.find_parent("marimo-accordion"):
            code.append(element.get_text().strip())
    return exercises


def _simplify(doc):
    """Replace marimo's elements by plain HTML."""
    for element in doc.select("h1, nav"):
        element.decompose()
    for accordion in doc.select("marimo-accordion"):
        (label,) = json.loads(accordion["data-labels"])
        accordion.name = "details"
        accordion.attrs = {}
        summary = doc.new_tag("summary")
        summary.string = BeautifulSoup(label, "html5lib").get_text()
        accordion.insert(0, summary)
    for code in doc.select("div.language-python > pre"):
        code["class"] = "python"
    for wrapper in doc.select("div[style], span.markdown, div.codehilite"):
        wrapper.unwrap()
    for paragraph in doc.select("span.paragraph"):
        paragraph.name = "p"
        paragraph.attrs = {}
    for chart in doc.select("svg"):
        chart.attrs.pop("style", None)
        chart.wrap(doc.new_tag("figure"))
    for result in doc.select("pre.result"):
        result.attrs = {"class": "result"}
    for heading in doc.select("h2"):
        heading.attrs = {}
    slugs = {title: slug for slug, title in CHAPTERS}
    for name in doc.select("em"):
        title = " ".join(name.get_text().split())
        if title in slugs:
            name.name = "a"
            name.attrs = {"data-chapter": slugs[title]}
    for math in doc.select("marimo-tex"):
        value = math.get_text()
        block = value.startswith("||[")
        if value[:3] + value[-3:] != ("||[||]" if block else "||(||)"):
            raise ValueError(f"unknown math delimiters in {value!r}")
        math.name = "span"
        math.attrs = {"data-math": "block" if block else "inline"}
        math.string = value[3:-3]
    if unknown := doc.find(lambda tag: tag.name.startswith("marimo-")):
        raise ValueError(f"no reading view for {unknown.name}")


def _chapter(number):
    slug, title = CHAPTERS[number - 1]
    outputs, _ = runpy.run_path(str(HERE / f"{filename(number)}.py"))["app"].run()
    cells = [output.text for output in outputs if output is not None]
    doc = BeautifulSoup("\n".join(cells), "html5lib")
    exercises = _exercises(doc)
    _simplify(doc)
    return {
        "slug": slug,
        "lesson": filename(number),
        "number": f"{number:02}",
        "title": title,
        "body": doc.body.decode_contents().strip(),
        "replaces": REPLACES[slug].split(),
        "exercises": exercises,
    }


def _program(path):
    """Read a program. Its docstring holds the title and a hint."""
    source = path.read_text()
    number, name = path.stem.split("_", 1)
    title, hint = ast.get_docstring(ast.parse(source)).split("\n\n", 1)
    code = source.split('"""\n', 1)[1].strip()
    lesson = filename(int(number))
    return {
        "id": name,
        "title": title.rstrip("."),
        "hint": " ".join(hint.split()),
        "lesson": lesson,
        "code": code,
    }


def course():
    """Run the course and return its chapters and programs."""
    return {
        "default_program": DEFAULT_PROGRAM,
        "chapters": [_chapter(number) for number in range(1, len(CHAPTERS) + 1)],
        "programs": [_program(p) for p in sorted((HERE / "programs").glob("*.py"))],
    }
