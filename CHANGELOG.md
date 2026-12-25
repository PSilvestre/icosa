# Changelog

Icosa is experimental. A 0.x minor release can break the API. Work counts can
change in any release, so measure tight limits again after an upgrade.

## 0.22.2

Initial public release of Icosa for Rust and Python. It includes exact integer
relations, dependence analysis, checked scheduling, code generation, SVG
plots and an interactive [course](course/README.md).

### Solver improvements

- Pluto uses dependence order to plan its search, reducing the effect of
  statement names on pipeline scheduling.
- Dense flow analysis indexes repeated lookups by tuple space.
- Count overlapping regions with shared floor expressions more efficiently.
- Subtraction merges consecutive points even when some use equal lower and
  upper bounds and others use explicit equalities.
- Small difference graphs keep up to two outgoing edges per vertex inline.
