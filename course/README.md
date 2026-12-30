# Polyhedral compilation with Icosa

This course shows how to describe loops with sets of integers, how to change their order
safely, and how to generate code from the result. It consists of 13
[marimo](https://marimo.io/) notebooks. You need basic Python, but no knowledge of compilers.

Read it on the [website](https://pedrosilvestre.com/projects/icosa/guide/), where every
notebook also runs in the browser. This folder holds the sources.

| | Chapter | Content |
|--:|:--|:--|
| 1 | [Sets](https://pedrosilvestre.com/projects/icosa/guide/sets/) | Integer sets, Presburger formulas, parameters |
| 2 | [Relations](https://pedrosilvestre.com/projects/icosa/guide/relations/) | Images, composition, lexicographic order, closure |
| 3 | [Modelling a program](https://pedrosilvestre.com/projects/icosa/guide/programs/) | Domains, schedules, accesses |
| 4 | [Dependences](https://pedrosilvestre.com/projects/icosa/guide/dependences/) | Which orders keep the result of a program |
| 5 | [Loop transformations](https://pedrosilvestre.com/projects/icosa/guide/transformations/) | Interchange, fusion, skewing, tiling, schedule trees |
| 6 | [Scheduling a program](https://pedrosilvestre.com/projects/icosa/guide/scheduling/) | Solvers, goals, cycles |
| 7 | [Inside the scheduler](https://pedrosilvestre.com/projects/icosa/guide/solvers/) | Farkas' lemma, Pluto, Feautrier |
| 8 | [Projection and bounds](https://pedrosilvestre.com/projects/icosa/guide/projection/) | Projection, first and last points, hulls |
| 9 | [Functions and counting](https://pedrosilvestre.com/projects/icosa/guide/counting/) | Piecewise functions, symbolic counts |
| 10 | [Memory](https://pedrosilvestre.com/projects/icosa/guide/memory/) | Live values, shared storage |
| 11 | [Footprints and communication](https://pedrosilvestre.com/projects/icosa/guide/footprints/) | Recomputation, data exchange |
| 12 | [Code generation](https://pedrosilvestre.com/projects/icosa/guide/code/) | Loop bounds, a complete program |
| 13 | [Choosing a schedule by cost](https://pedrosilvestre.com/projects/icosa/guide/costs/) | Ranking, time against memory, saved problems |

Read the first five in order. After that you can choose, but read *Scheduling a program*
before *Inside the scheduler* and *Memory*, and *Memory* before *Choosing a schedule by
cost*.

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
- [programs](programs/) holds the examples of the website's editor, and
  [playground.py](playground.py) runs them. A file name starts with the number of the notebook
  that explains the idea. Some programs use functions that the notebooks do not show.
- [test_notebooks.py](test_notebooks.py) checks every printed result and every plot, with plain
  Python loops where this is practical. A new result needs an entry. Run it with `just course-test`.

The course follows the style of
[Hands-on Polyhedral](https://github.com/PSilvestre/polyhedral-model-tutorials).
