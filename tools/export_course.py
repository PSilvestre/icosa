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

from book import render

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
    if "import icosa" in body:
        setup += f"""
    import micropip as _pip

    await _pip.install(str(_root / "{wheel}"))
"""
    if "import anywidget" in body:
        setup += '    await _pip.install("anywidget==0.11.0")\n'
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
        name = "index" if notebook.stem == "00_start" else notebook.stem
        (page / "index.html").rename(output / f"{name}.html")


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
            for path in [
                COURSE / "classroom.py",
                COURSE / "diagrams.py",
                COURSE / "figures.py",
                COURSE / "foundations.py",
                COURSE / "schedules.py",
                COURSE / "systems.py",
                *(COURSE / "practice").glob("*.py"),
                *(COURSE / "public").glob("*.css"),
                COURSE / "models.py",
                COURSE / "playground.py",
                *(COURSE / "public").glob("*.js"),
            ]:
                archive.write(path, path.relative_to(COURSE))
        shutil.copy(wheel, output)
        for asset in ("figures.css", "player.js", "practice.css", "practice.js"):
            shutil.copy(COURSE / "public" / asset, output)
        shutil.copy(COURSE / "public" / "farkas.js", output / "farkas.mjs")
        catalog = {"version": version, "wheel": wheel.name, "chapters": render(output)}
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
