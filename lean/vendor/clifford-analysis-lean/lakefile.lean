/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx

Adapted for the vendored source subset. The package name, Mathlib pin, library names and
warning policy are retained. Explicit submodule globs build the copied closure without the full
repository's umbrella modules; the Comparator and Open targets are omitted. Proof sources are
copied without modification. See readme.md and SOURCE_MANIFEST.json for provenance.
-/

import Lake
open Lake DSL

package «clifford-analysis-lean»

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @
    "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"

@[default_target]
lean_lib ClassicalAnalysis where
  globs := #[.submodules `ClassicalAnalysis]
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target]
lean_lib CliffordAnalysis where
  globs := #[.submodules `CliffordAnalysis]
  leanOptions := #[⟨`warningAsError, true⟩]
