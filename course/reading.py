"""Turn a trusted marimo run into a reading copy, without its UI runtime."""

import json
import runpy
from pathlib import Path
from types import SimpleNamespace

import icosa as ic
from bs4 import BeautifulSoup
from classroom import LESSONS, ORDER, filename

SLUGS = {filename(n): LESSONS[n - 1][0] for n in ORDER}


def _fragment(markup):
    return BeautifulSoup(markup, "html5lib").body


def _label(widget):
    return _fragment(json.loads(widget["data-label"])).get_text()


def _illustrations(doc):
    for element in doc.select("details[data-inspection], style[data-figures]"):
        element.decompose()
    for frame in doc.select("iframe"):
        contents = _fragment(frame["srcdoc"])
        study = contents.select_one(".ic-figure")
        if study:
            study.select_one(".playback").decompose()
            for other in study.select("[data-frame][hidden]"):
                other.decompose()
            frame.replace_with(study)
            continue
        charts = contents.select("svg")
        if not charts:
            raise ValueError("A notebook frame needs a printable diagram")
        for chart in charts:
            frame.insert_before(chart)
        frame.decompose()
    for chart in doc.select("svg"):
        if chart.find_parent(class_="ic-figure"):
            continue
        chart.attrs.pop("style", None)
        if "width" not in chart.attrs:
            chart["width"] = chart["viewBox"].split()[2]
            chart["font-family"] = "system-ui, sans-serif"
            chart["font-size"] = "14"
        if "viewBox" not in chart.attrs:
            chart["viewBox"] = f"0 0 {chart['width']} {chart['height']}"
        for script in chart.select("script"):
            script.decompose()
        figure = doc.new_tag("figure")
        chart.wrap(figure)
        caption = chart.get("aria-label")
        if caption and caption != "Icosa diagram":
            previous = figure.find_previous_sibling()
            if previous and previous.get_text() == caption:
                previous.decompose()
            label = doc.new_tag("figcaption")
            label.string = caption
            figure.append(label)


def _controls(doc, control):
    for wrapper in doc.select("marimo-ui-element"):
        widget = wrapper.find()
        value = json.loads(widget["data-initial-value"])
        if widget.name == "marimo-code-editor":
            replacement = doc.new_tag("pre")
            code = doc.new_tag("code")
            code.string = value
            replacement.append(code)
        else:
            replacement = doc.new_tag("div", attrs={"class": "setting"})
            if widget.name == "marimo-anywidget":
                a, b = control["coefficients"]
                replacement["data-farkas"] = json.dumps(control)
                replacement.string = f"a = {a}, b = {b}"
            elif widget.name in ("marimo-slider", "marimo-checkbox"):
                setting = str(value)
                if widget.name == "marimo-checkbox":
                    setting = "on" if value else "off"
                replacement.string = f"{_label(widget)} · {setting}"
            else:
                raise ValueError(f"No reading view for {widget.name}")
        wrapper.replace_with(replacement)
    for accordion in doc.select("marimo-accordion"):
        (title,) = json.loads(accordion["data-labels"])
        accordion.name = "details"
        accordion.attrs = {}
        summary = doc.new_tag("summary")
        summary.string = _fragment(title).get_text()
        accordion.insert(0, summary)


def _body(outputs, control):
    cells = []
    for output in outputs:
        if isinstance(output, ic.Figure):
            cells.append(output.svg())
        elif output is not None:
            cells.append(output.text)
    doc = BeautifulSoup("\n".join(cells), "html5lib")
    doc.select_one("[data-navigation]").decompose()
    doc.h1.decompose()
    _controls(doc, control)
    for wrap in doc.select("div[style], span.markdown, div.codehilite"):
        wrap.unwrap()
    for para in doc.select("span.paragraph"):
        para.name = "p"
        para.attrs = {}
    _illustrations(doc)
    for link in doc.select("a[href]"):
        name = link["href"].removeprefix("?file=")
        link.attrs = {"data-chapter": SLUGS[name]}
    for heading in doc.select("h2"):
        heading.attrs = {}
    for math in doc.select("marimo-tex"):
        value = math.get_text()
        if not (
            value.startswith("||(")
            and value.endswith("||)")
            or value.startswith("||[")
            and value.endswith("||]")
        ):
            raise ValueError(f"Unknown math delimiters in {value!r}")
        math.name = "span"
        math.attrs = {"data-math": "block" if value.startswith("||[") else "inline"}
        math.string = value[3:-3]
    if doc.find(lambda tag: tag.name.startswith("marimo-")):
        raise ValueError("Unhandled marimo output")
    return doc.body.decode_contents().strip()


def read_chapter(number):
    """Run the chapter at its published settings, then check the quiz answer."""
    path = Path(__file__).parent / filename(number)
    app = runpy.run_path(str(path))["app"]
    outputs, defaults = app.run()
    answer = defaults["answer"]
    expected = defaults["expected"]
    question = _label(_fragment(answer.text).find("marimo-radio"))
    checked, _ = app.run(
        defs={"answer": SimpleNamespace(value=expected), "expected": expected}
    )
    callout = _fragment(checked[-1].text).find("marimo-callout-output")
    solution = _fragment(json.loads(callout["data-html"])).get_text()
    return {
        "body": _body(outputs[: outputs.index(answer)], defaults["control"].value),
        "quiz": {
            "question": question,
            "options": list(answer.options),
            "correct": expected,
            "explanation": solution.removeprefix("Correct. ").strip(),
        },
    }
