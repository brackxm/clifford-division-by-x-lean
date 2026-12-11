/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

import Lake
open Lake DSL

package divisionByX

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @
    "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"

require «clifford-analysis-lean» from "vendor/clifford-analysis-lean"

@[default_target]
lean_lib DivisionByX where
  globs := #[.andSubmodules `DivisionByX]
  leanOptions := #[⟨`warningAsError, true⟩]
