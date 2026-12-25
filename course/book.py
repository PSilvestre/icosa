"""Pair executable chapters with their follow-up problems in reading order."""

from pathlib import Path

import practice
from bs4 import BeautifulSoup
from classroom import LESSONS, ORDER, PARTS, filename
from playground import execute
from reading import read_chapter

BOOK = Path(__file__).parent / "book"


def chapters():
    files = sorted(BOOK.glob("*.md"))
    for (part, numbers), path in zip(PARTS.items(), files, strict=True):
        intro, *sections = path.read_text().strip().split("\n## ")
        for n, section in zip(numbers, sections, strict=True):
            heading, body = section.split("\n", 1)
            label, title = heading.split(" · ")
            slug, lab = LESSONS[n - 1]
            if int(label) != n:
                raise ValueError(f"{path}: expected lab {n}, found {heading}")
            prose, example = body.split("```python\n")
            code, exercise = example.split("\n```\n")
            question, answer = exercise.strip().removeprefix("### ").split("\n", 1)
            yield {
                **read_chapter(n),
                "part": part,
                "intro": intro.strip(),
                "slug": slug,
                "number": f"{ORDER.index(n) + 1:02}",
                "lesson": filename(n)[:-3],
                "lab": lab,
                "title": title,
                "prose": prose.strip(),
                "code": code,
                "question": question,
                "answer": answer.strip(),
            }


def render(directory):
    book = list(chapters())
    for chapter in book:
        result = execute(chapter["code"])
        images = []
        for index, svg in enumerate(result.pop("figures")):
            chart = BeautifulSoup(svg, "html5lib").svg
            chart.attrs.pop("style", None)
            if str(chart) in chapter["body"]:
                continue
            name = f"{chapter['slug']}-{index}.svg"
            (directory / name).write_text(svg)
            images.append(name)
        chapter["practice"] = practice.render(chapter["slug"])
        chapter["result"] = {**result, "images": images}
    return book
