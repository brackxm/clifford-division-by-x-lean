/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.CliffordAlgebra.Basic

/-!
# Clifford frames

A small abstraction for the algebraic relations needed by the Euclidean Dirac operator.
For a negative orthonormal frame we require

* `eᵢ² = -1`, and
* `eᵢeⱼ + eⱼeᵢ = 0` for `i ≠ j`.

The second relation is derived from the polarization identity already available for
`CliffordAlgebra.ι` in mathlib.

## References

The sign convention `eₐ² = −1` and the anticommutation of distinct generators are those of
[BDS10, §2], [BCRS89, p. 299], [DSS92, II.0.1.2, p. 134] and [BDS82, 1.10, p. 7]; all
verified. See the reference key in `references.md`.
-/

@[expose] public section

namespace CliffordAnalysis

variable {M : Type*} [AddCommGroup M] [Module ℝ M]

/-- An orthonormal frame for a negative-definite real Clifford algebra. -/
structure CliffordFrame (Q : QuadraticForm ℝ M) (ι : Type*) where
  /-- The frame vectors themselves, indexed by `ι`.  Their images under
  `CliffordAlgebra.ι Q` are the Clifford generators `eᵢ`. -/
  vec : ι → M
  sq : ∀ i, Q (vec i) = -1
  orth : ∀ {i j}, i ≠ j → QuadraticMap.polar Q (vec i) (vec j) = 0

namespace CliffordFrame

variable {ι : Type*} {Q : QuadraticForm ℝ M}

/-- Each generator of a Clifford frame squares to `-1`. -/
theorem gen_sq (F : CliffordFrame Q ι) (i : ι) :
    CliffordAlgebra.ι Q (F.vec i) * CliffordAlgebra.ι Q (F.vec i) = -1 := by
  rw [CliffordAlgebra.ι_sq_scalar, F.sq]
  simp

/-- Distinct generators of a Clifford frame anticommute. -/
theorem gen_anticommute (F : CliffordFrame Q ι) {i j : ι} (hij : i ≠ j) :
    CliffordAlgebra.ι Q (F.vec i) * CliffordAlgebra.ι Q (F.vec j) +
      CliffordAlgebra.ι Q (F.vec j) * CliffordAlgebra.ι Q (F.vec i) = 0 := by
  have h :=
    CliffordAlgebra.mul_add_swap_eq_polar_of_forall_mul_self_eq
      (Q := Q)
      (CliffordAlgebra.ι Q)
      (fun x => CliffordAlgebra.ι_sq_scalar Q x)
      (F.vec i) (F.vec j)
  simpa [F.orth hij] using h

end CliffordFrame
end CliffordAnalysis
