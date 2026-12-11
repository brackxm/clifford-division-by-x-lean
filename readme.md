# Division by the vector variable in Clifford distribution theory

Lean formalization of the note *Division by the vector variable in Clifford distribution
theory*: the null-solutions of `x` and the division problem `xS = T` for
Clifford-algebra-valued distributions.

- `paper/division-by-x.tex`: the manuscript. Build with
  `tectonic division-by-x.tex` from `paper/`.
- `lean/DivisionByX.lean`: 138 restatements, in paper order: every result of the note with its
  full statement (citation keys such as [Bra24b] as in the paper's bibliography).
- `lean/DivisionByX/`: the proofs new to this repository, 47 modules in eight folders, each
  importing only from itself and the folders before it:
  - `Kernel`: Lemma 3.1 as identities of distributions and the coset reading, Remark 3.5 (every
    null-solution of `x` is continuous if and only if m = 1), Proposition 5.1 and the
    null-solutions of degree −m − 1;
  - `Tempered`: the Fourier reading of Theorems 3.2–3.3, the tempered solutions
    (Proposition 4.2), continuity of tempered distributions and of T_λ, U_λ;
  - `Uniqueness`: Corollary 5.2, the uniqueness half of Theorem 5.4, Theorem 5.9;
  - `Powers`: §6 (Theorems 6.1, 6.2, 6.5 with the affine space at an exceptional degree, 6.6,
    Proposition 6.3, Corollary 6.4 for every cutoff) and Theorem 5.10 as n = 1;
  - `Existence`: Propositions 5.5–5.6, Corollary 5.7, Example 5.8, the equivalence of
    Theorem 5.4;
  - `Sources`: §7 and Table 2, rows 1–5: the printed lemma and uniqueness claims refuted by
    continuous distributions, also for the operators defined by these divisions; the corrected
    [Bra24b, Proposition 3]; Corollary 7.1; Lemma 7.2 and the poles; values and identities for
    r⁻²δ, r⁻⁴δ;
  - `Signum`: Theorem 8.1, Propositions 8.2–8.3 (row 6);
  - `DimensionOne`: Appendix A (Corollary A.1, Propositions A.2–A.6, with the parity of
    [Bra24a, Definition 10] and d₁, d₁²).
- `scripts/`: the checks, all run by `scripts/check_all.sh` (runnable from any directory):
  - `check_axioms.lean`: the axioms each result uses (only `propext`,
    `Classical.choice`, `Quot.sound`), for every theorem of `DivisionByX.lean`, found in the
    environment, and some declarations they use; `check_all.sh` checks the count against the paper;
  - `check_paper_names.py`: the Lean names the paper cites are exactly the restatements;
  - `check_lint.lean`: Mathlib's linters on every declaration;
  - `check_duplicates.lean`: no theorem restates another of the repository or the
    library, no definition repeats one, and no name hides a library declaration;
  - `check_layers.py`: the folder layering above;
  - `check_unused.lean`, `check_unused.py`: every declaration is used by a proof term, or named
    in the code (a `simp` lemma proved by `rfl`);
  - `check_shake.py`: no import that `lake shake` would remove (its `add` requests are ignored, and
    unrecognised output fails);
  - and, in `check_all.sh` itself, lines of at most 100 characters.
- `lean/vendor/clifford-analysis-lean/`: the import closure of the
  [`clifford-analysis-lean`](https://github.com/brackxm/clifford-analysis-lean)
  modules the note uses, copied without modification at a pinned revision
  (see its `readme.md` and `SOURCE_MANIFEST.json`).

## Build

Requires Git, [elan](https://lean-lang.org/install/manual/) (it selects Lean v4.36.0 from
`lean/lean-toolchain`) and Python ≥ 3.7. `lake exe cache get` downloads mathlib's compiled
files; the 163 vendored and 47 new modules are compiled locally. `lake build` alone builds
without the checks.

```bash
(cd lean && lake exe cache get)
scripts/check_all.sh   # builds, then runs every check; stops at the first failure
```

The same checks run on GitHub Actions in the workflow "Lean checks" (manual trigger,
`.github/workflows/lean.yml`; action versions pinned in `.github/workflows/actions.lock`).

## Citing

Cite the archived release, DOI
[10.5281/zenodo.25051467](https://doi.org/10.5281/zenodo.25051467); metadata in
[CITATION.cff](CITATION.cff).

## Contact

Corrections and questions: GitHub issues of this repository. AI assistance is acknowledged in
the paper.

## License

Copyright (c) 2026 Michael Brackx. The Lean code, the check scripts and the manuscript source
are licensed under Apache-2.0 (see [LICENSE](LICENSE)); the vendored library in
`lean/vendor/clifford-analysis-lean/` is Apache-2.0 under its own LICENSE.
