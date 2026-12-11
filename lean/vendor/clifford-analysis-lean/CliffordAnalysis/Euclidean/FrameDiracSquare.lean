/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Euclidean.FrameDirac

/-!
# Squaring the Dirac operator

The target identity is

`D² = -Δ`.

At the algebraic level the proof has two ingredients:

1. coordinate derivatives commute, so the Hessian is symmetric;
2. distinct Clifford generators anticommute, while `eᵢ² = -1`.

The off-diagonal terms therefore cancel in pairs and the diagonal contributes
`-∑ i, ∂ᵢ²`.
-/

@[expose] public section

open scoped BigOperators

namespace CliffordAnalysis

variable {M : Type*} [AddCommGroup M] [Module ℝ M]
variable {ι : Type*} [Fintype ι]
variable {Q : QuadraticForm ℝ M}
variable {X : Type*} [AddCommGroup X] [Module (CliffordAlgebra Q) X]

/-- Expand `D (D f)` as a double sum. -/
private theorem dirac_dirac_expand
    (F : CliffordFrame Q ι)
    (d : ι → X →ₗ[CliffordAlgebra Q] X)
    (f : X) :
    dirac F d (dirac F d f) =
      ∑ i, ∑ j,
        (CliffordAlgebra.ι Q (F.vec i) * CliffordAlgebra.ι Q (F.vec j)) •
          d i (d j f) := by
  simp [dirac, Finset.smul_sum, mul_smul]

variable [Module ℝ X]

/--
Contracting a symmetric matrix against a negative orthonormal Clifford frame leaves
only the negative trace.

The proof symmetrizes the full double sum. Since `h i j = h j i`, the sum is equal
to its transpose. Adding the two forms introduces the factor
`eᵢeⱼ + eⱼeᵢ`; this is zero when `i ≠ j`, while the diagonal is `-2`.
Cancelling the scalar `2 : ℝ` gives the result.

This is the Clifford-algebra half of the Dirac-square identity, proved once.  `dirac_sq`
applies it to a commuting family of Clifford-linear endomorphisms.  It is public for the one
consumer that has no such family: the `C²` Dirac square `smoothDirac_sq_of_cliffordContDiff`,
where `∂ᵢ` sends `C²` to `C¹` and so is not an endomorphism of any module of `C²` functions.
-/
theorem CliffordFrame.contract_symmetric
    (F : CliffordFrame Q ι)
    (h : ι → ι → X)
    (hsymm : ∀ i j, h i j = h j i) :
    (∑ i, ∑ j,
        (CliffordAlgebra.ι Q (F.vec i) * CliffordAlgebra.ι Q (F.vec j)) • h i j) =
      -(∑ i, h i i) := by
  classical
  have htranspose :
      (∑ i, ∑ j,
          (CliffordAlgebra.ι Q (F.vec i) * CliffordAlgebra.ι Q (F.vec j)) • h i j) =
        ∑ i, ∑ j,
          (CliffordAlgebra.ι Q (F.vec j) * CliffordAlgebra.ι Q (F.vec i)) • h i j := by
    calc
      (∑ i, ∑ j,
          (CliffordAlgebra.ι Q (F.vec i) * CliffordAlgebra.ι Q (F.vec j)) • h i j) =
          ∑ j, ∑ i,
            (CliffordAlgebra.ι Q (F.vec i) * CliffordAlgebra.ι Q (F.vec j)) • h i j := by
              rw [Finset.sum_comm]
      _ = ∑ j, ∑ i,
            (CliffordAlgebra.ι Q (F.vec i) * CliffordAlgebra.ι Q (F.vec j)) • h j i := by
              apply Finset.sum_congr rfl
              intro j hj
              apply Finset.sum_congr rfl
              intro i hi
              rw [hsymm i j]
      _ = ∑ i, ∑ j,
            (CliffordAlgebra.ι Q (F.vec j) * CliffordAlgebra.ι Q (F.vec i)) • h i j := rfl

  suffices htwo :
      (∑ i, ∑ j,
          (CliffordAlgebra.ι Q (F.vec i) * CliffordAlgebra.ι Q (F.vec j)) • h i j) +
        (∑ i, ∑ j,
          (CliffordAlgebra.ι Q (F.vec i) * CliffordAlgebra.ι Q (F.vec j)) • h i j) =
      -(∑ i, h i i) + -(∑ i, h i i) by
    apply smul_right_injective X (show (2 : ℝ) ≠ 0 by norm_num)
    simpa only [two_smul] using htwo

  calc
    (∑ i, ∑ j,
        (CliffordAlgebra.ι Q (F.vec i) * CliffordAlgebra.ι Q (F.vec j)) • h i j) +
        (∑ i, ∑ j,
          (CliffordAlgebra.ι Q (F.vec i) * CliffordAlgebra.ι Q (F.vec j)) • h i j) =
      (∑ i, ∑ j,
        (CliffordAlgebra.ι Q (F.vec i) * CliffordAlgebra.ι Q (F.vec j)) • h i j) +
        (∑ i, ∑ j,
          (CliffordAlgebra.ι Q (F.vec j) * CliffordAlgebra.ι Q (F.vec i)) • h i j) := by
            exact congrArg
              (fun z =>
                (∑ i, ∑ j,
                  (CliffordAlgebra.ι Q (F.vec i) * CliffordAlgebra.ι Q (F.vec j)) • h i j) + z)
              htranspose
    _ = ∑ i, ∑ j,
          ((CliffordAlgebra.ι Q (F.vec i) * CliffordAlgebra.ι Q (F.vec j)) • h i j +
            (CliffordAlgebra.ι Q (F.vec j) * CliffordAlgebra.ι Q (F.vec i)) • h i j) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro i hi
          rw [← Finset.sum_add_distrib]
    _ = ∑ i, ∑ j,
          (CliffordAlgebra.ι Q (F.vec i) * CliffordAlgebra.ι Q (F.vec j) +
            CliffordAlgebra.ι Q (F.vec j) * CliffordAlgebra.ι Q (F.vec i)) • h i j := by
          apply Finset.sum_congr rfl
          intro i hi
          apply Finset.sum_congr rfl
          intro j hj
          rw [add_smul]
    _ = ∑ i, (-h i i + -h i i) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [Fintype.sum_eq_single i]
          · rw [F.gen_sq i, add_smul, neg_smul, one_smul]
          · intro j hji
            have hij : i ≠ j := Ne.symm hji
            rw [F.gen_anticommute hij]
            simp
    _ = -(∑ i, h i i) + -(∑ i, h i i) := by
          rw [Finset.sum_add_distrib]
          simp

/-- The algebraic Dirac-square identity `D² = -Δ`. -/
theorem dirac_sq
    (F : CliffordFrame Q ι)
    (d : ι → X →ₗ[CliffordAlgebra Q] X)
    (hcomm : ∀ i j f, d i (d j f) = d j (d i f))
    (f : X) :
    dirac F d (dirac F d f) = -coordinateLaplacian d f := by
  rw [dirac_dirac_expand]
  rw [F.contract_symmetric (fun i j => d i (d j f)) (fun i j => hcomm i j f)]
  rfl

/-- The frame contraction with **real** coefficients: for a symmetric real matrix `c`,
`∑ᵢⱼ cᵢⱼ eᵢeⱼ = −(∑ᵢ cᵢᵢ)`.  This is `contract_symmetric` with `X` the Clifford algebra itself,
so the Clifford computation is still proved once; it is stated for consumers whose symmetric
family is a scalar Jacobian rather than a family of operators, the Cauchy kernel
(`Smooth/CauchyKernel.lean`) being the first. -/
theorem CliffordFrame.sum_smul_mul_of_symm
    (F : CliffordFrame Q ι) (c : ι → ι → ℝ) (hc : ∀ i j, c i j = c j i) :
    ∑ i, ∑ j, c i j • (CliffordAlgebra.ι Q (F.vec i) * CliffordAlgebra.ι Q (F.vec j)) =
      -algebraMap ℝ (CliffordAlgebra Q) (∑ i, c i i) := by
  have h := F.contract_symmetric (X := CliffordAlgebra Q)
    (fun i j => algebraMap ℝ (CliffordAlgebra Q) (c i j)) (fun i j => by rw [hc])
  rw [map_sum, ← h]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [smul_eq_mul, Algebra.smul_def, Algebra.commutes]

end CliffordAnalysis
