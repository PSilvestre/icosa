# Polyhedral compilation with Icosa

Twelve [marimo](https://marimo.io/) notebooks. They need basic Python and no knowledge of
compilers.

| | Notebook | Content |
|--:|:--|:--|
| 1 | [Sets](01_sets.py) | Integer sets, Presburger formulas, parameters |
| 2 | [Relations](02_relations.py) | Images, composition, lexicographic order, closure |
| 3 | [Modelling a program](03_programs.py) | Domains, schedules, accesses |
| 4 | [Dependences](04_dependences.py) | Which orders keep the result of a program |
| 5 | [Loop transformations](05_transformations.py) | Interchange, fusion, skewing, tiling, schedule trees |
| 6 | [Scheduling a program](06_scheduling.py) | Solvers, goals, cycles |
| 7 | [Inside the scheduler](07_solvers.py) | Farkas' lemma, Pluto, Feautrier |
| 8 | [Projection and bounds](08_projection.py) | Projection, first and last points, hulls |
| 9 | [Functions and counting](09_counting.py) | Piecewise functions, symbolic counts |
| 10 | [Memory](10_memory.py) | Live values, shared storage |
| 11 | [Footprints and communication](11_footprints.py) | Recomputation, data exchange |
| 12 | [Code generation](12_code.py) | Loop bounds, a complete program |

Read the first five in order. After that you can choose, but *Inside the scheduler* follows
*Scheduling a program*.

## Run the notebooks

You need [uv](https://docs.astral.sh/uv/), [just](https://just.systems/) and the Rust
toolchain. From the repository root, run

```sh
just course
```

This builds Icosa and opens copies of the notebooks in the editor. You can change them
freely. Delete `target/course/work/` to start again. Run `just course-setup` after changing
Icosa itself.

`just course-web` exports the notebooks for the browser to `target/course/web/`. It also
writes `book.json`, from which the website builds its pages.

## Change the course

- [lesson.py](lesson.py) holds the contents and the helpers `show` and `solution`. `show`
  displays the code of its cell and the value. `solution` folds them together with a reason.
- [reading.py](reading.py) turns a run of the notebooks into `book.json`.
- [programs](programs/) are the examples of the website's editor, and
  [playground.py](playground.py) runs them. The number in a file name is the notebook to read.
- [test_notebooks.py](test_notebooks.py) compares every printed result and every plot with
  plain Python loops. A new result needs an entry. Run it with `just course-test`.

The course follows the style of
[Hands-on Polyhedral](https://github.com/PSilvestre/polyhedral-model-tutorials).
