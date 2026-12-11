# Vendored subset of Clifford Analysis in Lean

The upstream source modules needed by the division-by-x note, copied without
modification from Michael Brackx's
[`clifford-analysis-lean`](https://github.com/brackxm/clifford-analysis-lean)
at revision

```text
7238bc30a193e5fd3f8b8a7b123d51e91bd880b5
```

the release 0.5.0 (tag `v0.5.0`).

The subset is the transitive import closure of the ten library modules that
the note's Lean files import: 163 Lean modules, 79 under
`ClassicalAnalysis/` and 84 under `CliffordAnalysis/`. `SOURCE_MANIFEST.json`
lists them, and its `scope.basis` names the ten roots. The Lean sources are unmodified;
`lakefile.lean`
is adapted to build this subset (its header says how). Building the project
from `lean/` needs no separate checkout of the upstream repository.

Licensed under Apache-2.0; `LICENSE`, `lake-manifest.json` and `lean-toolchain` are upstream's,
unchanged.
