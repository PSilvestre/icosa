"""Export the course to a single static directory with shared WASM assets."""

import json
import os
import shutil
import subprocess
import sys
import tomllib
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory
from zipfile import ZipFile

from lesson import CHAPTERS, filename
from reading import course

COURSE = Path("course")
BUILD = Path("target/course")


def browser_source(notebook, wheel):
    source = notebook.read_text()
    header, cell, body = source.partition("@app.cell\ndef _():\n")
    if not cell:
        raise ValueError(f"{notebook} needs an import cell")
    setup = """@app.cell
async def _():
    import marimo as _mo
    from pyodide.http import pyfetch as _fetch

    _root = _mo.notebook_location()
    _files = await _fetch(str(_root / "classroom.zip"))
    await _files.unpack_archive(format="zip")
"""
    setup += f"""
    import micropip as _pip

    await _pip.install(str(_root / "{wheel}"))
"""
    return header + setup + body


def export(notebooks, wheel, page, output):
    """Export notebooks one by one into `page`, which keeps their shared assets."""
    for notebook in notebooks:
        staged = page.with_name(notebook.name)
        staged.write_text(browser_source(notebook, wheel))
        subprocess.run(
            [
                sys.executable,
                "-m",
                "marimo",
                "export",
                "html-wasm",
                str(staged),
                "--mode",
                "run",
                "-o",
                str(page),
                "--force",
            ],
            check=True,
        )
        (page / "index.html").rename(output / f"{notebook.stem}.html")


def contents():
    """List the notebooks on a plain page."""
    items = "".join(
        f'<li><a href="{filename(number)}.html">{title}</a></li>'
        for number, (_, title) in enumerate(CHAPTERS, 1)
    )
    return (
        '<!doctype html><html lang="en"><meta charset="utf-8">'
        f"<title>Icosa course</title><h1>Icosa course</h1><ol>{items}</ol></html>"
    )


def main():
    manifest = tomllib.loads(Path("Cargo.toml").read_text())
    version = manifest["workspace"]["package"]["version"]
    (wheel,) = (BUILD / "wheels").glob(f"icosa-{version}-cp314-*-*wasm32.whl")
    site = BUILD / "web"
    with TemporaryDirectory(dir=BUILD) as tmp:
        work = Path(tmp)
        output = work / "web"
        output.mkdir()
        with ZipFile(output / "classroom.zip", "w") as archive:
            for name in ("lesson.py", "playground.py"):
                archive.write(COURSE / name, name)
        shutil.copy(wheel, output)
        (output / "index.html").write_text(contents())
        catalog = {"version": version, "wheel": wheel.name, **course()}
        (output / "book.json").write_text(json.dumps(catalog, ensure_ascii=False))
        notebooks = sorted(COURSE.glob("[0-9][0-9]_*.py"))
        workers = os.cpu_count() or 1
        pages = [work / f"page-{i}" for i in range(workers)]
        with ThreadPoolExecutor(workers) as pool:
            exports = [
                pool.submit(export, notebooks[i::workers], wheel.name, page, output)
                for i, page in enumerate(pages)
            ]
            for done in exports:
                done.result()
        for entry in pages[0].iterdir():
            if entry.name == "assets" or entry.suffix in {".ico", ".png", ".json"}:
                entry.rename(output / entry.name)
        if site.exists():
            site.rename(work / "previous")
        output.rename(site)
    print(f"Serve {site} over HTTP to open the course.")


if __name__ == "__main__":
    main()
