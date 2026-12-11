/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Euclidean.FrameDiracSquare

/-!
# Monogenic functions are harmonic

At the algebraic level, a vector `f` is monogenic when `D f = 0` and harmonic when
`Δ f = 0`. The identity `D² = -Δ` immediately implies that every monogenic vector is
harmonic.
-/

@[expose] public section

namespace CliffordAnalysis

variable {M : Type*} [AddCommGroup M] [Module ℝ M]
variable {ι : Type*} [Fintype ι]
variable {Q : QuadraticForm ℝ M}
variable {X : Type*} [AddCommGroup X] [Module ℝ X] [Module (CliffordAlgebra Q) X]

/-- A vector annihilated by the Dirac operator. -/
def Monogenic
    (F : CliffordFrame Q ι)
    (d : ι → X →ₗ[CliffordAlgebra Q] X)
    (f : X) : Prop :=
  dirac F d f = 0

/-- A vector annihilated by the coordinate Laplacian. -/
def Harmonic
    (d : ι → X →ₗ[CliffordAlgebra Q] X)
    (f : X) : Prop :=
  coordinateLaplacian d f = 0

/-- Every monogenic vector is harmonic when the coordinate operators commute. -/
theorem Monogenic.harmonic
    (F : CliffordFrame Q ι)
    (d : ι → X →ₗ[CliffordAlgebra Q] X)
    (hcomm : ∀ i j f, d i (d j f) = d j (d i f))
    (f : X)
    (hf : Monogenic F d f) :
    Harmonic d f := by
  unfold Monogenic at hf
  unfold Harmonic
  have hsq := dirac_sq F d hcomm f
  rw [hf] at hsq
  exact neg_eq_zero.mp (by simpa [dirac] using hsq.symm)

end CliffordAnalysis
