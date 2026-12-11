/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
import DivisionByX

/-! Every statement of the note uses only `propext`, `Classical.choice` and `Quot.sound`. -/

-- Every theorem of `DivisionByX.lean`, the restatements, found in the environment (so none can
-- be left out), printed in the format of `#print axioms`.
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let some idx := env.getModuleIdx? `DivisionByX | throwError "module DivisionByX not loaded"
  let mut names : Array Name := #[]
  for (n, ci) in env.constants.toList do
    if env.getModuleIdxFor? n == some idx && ci matches .thmInfo _ && !n.isInternalDetail then
      names := names.push n
  for n in names.qsort (·.toString < ·.toString) do
    let axs ← liftCoreM (collectAxioms n)
    if axs.isEmpty then logInfo m!"'{n}' does not depend on any axioms"
    else logInfo m!"'{n}' depends on axioms: [{", ".intercalate (axs.toList.map toString)}]"

-- Library and repository declarations the restatements rest on. `scripts/check_all.sh` counts
-- the lines printed by this file, one per restatement above and one per `#print axioms` below, and
-- compares the count with the "(N declarations," of the paper.
#print axioms DivisionByX.eulerD_pointD
#print axioms CliffordAnalysis.IsScalarD.lmulD_eq
#print axioms CliffordAnalysis.mem_radialDerivD_signumFourierD
#print axioms CliffordAnalysis.exists_mem_radialDerivD_signumFourierD_ne
#print axioms CliffordAnalysis.momentD_vecMulD_pointD
#print axioms CliffordAnalysis.momentD_normSqMulD_pointD
#print axioms CliffordAnalysis.exists_isContinuousD_normSqMulD_eq
#print axioms CliffordAnalysis.vecMulD_fueterStepD_pow_deltaD
#print axioms CliffordAnalysis.eulerD_fueterStepD_pow_deltaD
#print axioms CliffordAnalysis.fueterStepD_pow_deltaD_ne_zero
#print axioms CliffordAnalysis.divX_nonempty
