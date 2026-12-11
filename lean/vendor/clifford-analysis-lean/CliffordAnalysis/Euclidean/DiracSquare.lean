/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Euclidean.Dirac
public import CliffordAnalysis.Euclidean.FrameDiracSquare

/-!
# The Euclidean Dirac-square identity

This file states the abstract identity `D² = -Δ` through the standard Euclidean Dirac and
Laplacian API on `Fin n → ℝ`.
-/

@[expose] public section

namespace CliffordAnalysis

variable {n : ℕ}
variable {X : Type*}
variable [AddCommGroup X]
variable [Module (CliffordAlgebra (euclideanQuadraticForm n)) X]
variable [Module ℝ X]

/-- The Dirac-square identity for the standard Euclidean Clifford frame. -/
theorem euclideanDirac_sq
    (d : Fin n → X →ₗ[CliffordAlgebra (euclideanQuadraticForm n)] X)
    (hcomm : ∀ i j f, d i (d j f) = d j (d i f))
    (f : X) :
    euclideanDirac d (euclideanDirac d f) = -euclideanLaplacian d f := by
  simpa [euclideanDirac, euclideanLaplacian] using
    (dirac_sq (standardCliffordFrame n) d hcomm f)

end CliffordAnalysis
