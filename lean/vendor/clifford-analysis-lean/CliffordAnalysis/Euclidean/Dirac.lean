/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Euclidean.Frame
public import CliffordAnalysis.Euclidean.FrameDirac

/-!
# The Euclidean Dirac operator

This file packages the abstract Dirac operator and coordinate Laplacian using the canonical
negative orthonormal Clifford frame on `Fin n → ℝ`.

The coordinate operators remain abstract. Concrete realizations, such as polynomial partial
derivatives, can instantiate this API later without changing the Clifford-algebra calculation.
-/

@[expose] public section

namespace CliffordAnalysis

variable {n : ℕ}
variable {X : Type*} [AddCommGroup X]
variable [Module (CliffordAlgebra (euclideanQuadraticForm n)) X]

/-- The Dirac operator for the standard Euclidean Clifford frame. -/
def euclideanDirac
    (d : Fin n → X →ₗ[CliffordAlgebra (euclideanQuadraticForm n)] X)
    (f : X) : X :=
  dirac (standardCliffordFrame n) d f

/-- The coordinate Laplacian paired with the Euclidean Dirac operator. -/
def euclideanLaplacian
    (d : Fin n → X →ₗ[CliffordAlgebra (euclideanQuadraticForm n)] X)
    (f : X) : X :=
  coordinateLaplacian d f

end CliffordAnalysis
