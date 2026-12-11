/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Polynomial.PositionDirac

/-!
# Radial multiplication on Clifford-valued polynomials

Multiplication by the squared Euclidean radius is represented intrinsically as
the negative square of the Clifford position operator, `|x|² := -X²`.  This file
earns that name by identifying the operator with multiplication by the scalar
polynomial `∑ i, xᵢ²` (`polynomialRadiusSq_tmul`), which is where the
Clifford anticommutation relations do the work.

Keeping radial multiplication here rather than inside the Fischer development
lets `CliffordAnalysis.Polynomial.OperatorRelations` state the operator-algebra
identity `X² = -|x|²` without depending on the whole Fischer decomposition.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace CliffordAnalysis

/-- Multiplication by the squared Euclidean radius, represented intrinsically as
the negative square of the Clifford position operator. -/
def polynomialRadiusSqLinearMap {n : ℕ} :
    CliffordPolynomial n →ₗ[ℝ] CliffordPolynomial n :=
  -((polynomialPositionLinearMap (n := n)).comp
    (polynomialPositionLinearMap (n := n)))

/-- Multiply a Clifford polynomial by the squared Euclidean radius. -/
def polynomialRadiusSq {n : ℕ} (f : CliffordPolynomial n) :
    CliffordPolynomial n :=
  polynomialRadiusSqLinearMap f

/-- Radial multiplication unfolds to minus the square of the position operator.

**True by `rfl`, and no Clifford relation is used**: `polynomialRadiusSqLinearMap`
is *defined* as `-(X ∘ X)`, so this is the definition read back, not the classical
identity `X² = -|x|²` in any substantive sense.

The earned content is `polynomialRadiusSq_tmul`, which identifies this operator
with multiplication by the scalar polynomial `∑ i, xᵢ²`; that proof is where
`eᵢ² = -1` and `eᵢeⱼ + eⱼeᵢ = 0` actually do the work. -/
@[simp]
theorem polynomialRadiusSq_apply
    {n : ℕ} (f : CliffordPolynomial n) :
    polynomialRadiusSq f =
      -polynomialPosition (polynomialPosition f) :=
  rfl

/-- Expansion of `X (X f)` as a Clifford double sum, in the same shape as the
Dirac-position double sums. -/
private theorem polynomialPosition_sq_expand
    {n : ℕ} (f : CliffordPolynomial n) :
    polynomialPosition (polynomialPosition f) =
      ∑ i, ∑ j,
        (euclideanCliffordGenerator (n := n) j *
            euclideanCliffordGenerator (n := n) i) •
          polynomialCoordinateMultiplication j
            (polynomialCoordinateMultiplication i f) := by
  classical
  rw [polynomialPosition_eq_sum, polynomialPosition_eq_sum]
  change
    (∑ j, euclideanCliffordGenerator (n := n) j •
      polynomialCoordinateMultiplication j
        (∑ i, euclideanCliffordGenerator (n := n) i •
          polynomialCoordinateMultiplication i f)) = _
  simp_rw [map_sum, map_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]

/-- The square of the position operator is minus the sum of the squared coordinate
multiplications. The coefficient double sum is symmetric, so the off-diagonal terms
are killed by the Clifford anticommutator and only the diagonal squares `eᵢ² = -1`
survive. -/
private theorem polynomialPosition_sq_eq_neg_sum
    {n : ℕ} (f : CliffordPolynomial n) :
    polynomialPosition (polynomialPosition f) =
      -∑ i, polynomialCoordinateMultiplication i
        (polynomialCoordinateMultiplication i f) := by
  classical
  have hhalf : ∀ x y : CliffordPolynomial n, x + x = y + y → x = y := by
    intro x y hxy
    have hsmul : (2 : ℝ) • x = (2 : ℝ) • y := by
      rw [two_smul, two_smul]
      exact hxy
    have hinv := congrArg (fun z : CliffordPolynomial n => (2 : ℝ)⁻¹ • z) hsmul
    simpa [smul_smul] using hinv
  have hcomm : ∀ i j : Fin n,
      polynomialCoordinateMultiplication i
          (polynomialCoordinateMultiplication j f) =
        polynomialCoordinateMultiplication j
          (polynomialCoordinateMultiplication i f) := by
    intro i j
    have hscalar :
        (LinearMap.mulLeft ℝ (MvPolynomial.X i : MvPolynomial (Fin n) ℝ)).comp
            (LinearMap.mulLeft ℝ (MvPolynomial.X j : MvPolynomial (Fin n) ℝ)) =
          (LinearMap.mulLeft ℝ (MvPolynomial.X j : MvPolynomial (Fin n) ℝ)).comp
            (LinearMap.mulLeft ℝ (MvPolynomial.X i : MvPolynomial (Fin n) ℝ)) := by
      ext p
      simp [mul_left_comm]
    have ht := congrArg
      (fun T : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ =>
        TensorProduct.AlgebraTensorModule.lTensor
          (EuclideanCliffordAlgebra n) (EuclideanCliffordAlgebra n) T f)
      hscalar
    simpa [polynomialCoordinateMultiplication, LinearMap.comp_apply,
      TensorProduct.AlgebraTensorModule.lTensor_comp] using ht
  have hsum := cliffordPosition_anticommutator_sum
    (fun i j : Fin n => polynomialCoordinateMultiplication j
      (polynomialCoordinateMultiplication i f))
  have hA :
      (∑ i, ∑ j,
        (euclideanCliffordGenerator (n := n) i *
            euclideanCliffordGenerator (n := n) j) •
          polynomialCoordinateMultiplication j
            (polynomialCoordinateMultiplication i f)) =
        ∑ i, ∑ j,
          (euclideanCliffordGenerator (n := n) j *
              euclideanCliffordGenerator (n := n) i) •
            polynomialCoordinateMultiplication j
              (polynomialCoordinateMultiplication i f) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro i _
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [hcomm i j]
  rw [hA] at hsum
  rw [polynomialPosition_sq_expand f]
  refine hhalf _ _ ?_
  rw [hsum, two_nsmul]
  abel

/-- Coordinate-sum formula for radial multiplication: `-X²` really is multiplication
by `∑ i, xᵢ²`. -/
theorem polynomialRadiusSq_eq_sum
    {n : ℕ} (f : CliffordPolynomial n) :
    polynomialRadiusSq f =
      ∑ i, polynomialCoordinateMultiplication i
        (polynomialCoordinateMultiplication i f) := by
  rw [polynomialRadiusSq_apply, polynomialPosition_sq_eq_neg_sum, neg_neg]

/-- Pure-tensor formula for radial multiplication. This identifies the intrinsic
definition `-X²` with multiplication by the scalar polynomial `∑ i, xᵢ²`, which is
the squared Euclidean radius. -/
theorem polynomialRadiusSq_tmul
    {n : ℕ} (a : EuclideanCliffordAlgebra n) (p : MvPolynomial (Fin n) ℝ) :
    polynomialRadiusSq (CliffordPolynomial.tmul a p) =
      CliffordPolynomial.tmul a ((∑ i : Fin n, MvPolynomial.X i ^ 2) * p) := by
  classical
  rw [polynomialRadiusSq_eq_sum, Finset.sum_mul]
  simp_rw [polynomialCoordinateMultiplication_tmul]
  show (∑ i : Fin n, a ⊗ₜ[ℝ] (MvPolynomial.X i * (MvPolynomial.X i * p))) =
    a ⊗ₜ[ℝ] ∑ i : Fin n, MvPolynomial.X i ^ 2 * p
  rw [TensorProduct.tmul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [sq, mul_assoc]

/-- Radial multiplication raises homogeneous degree by two. -/
theorem polynomialRadiusSq_mem_homogeneous
    {n k : ℕ} {f : CliffordPolynomial n}
    (hf : f ∈ homogeneousCliffordSubmodule n k) :
    polynomialRadiusSq f ∈ homogeneousCliffordSubmodule n (k + 2) := by
  rw [polynomialRadiusSq_apply]
  apply (homogeneousCliffordSubmodule n (k + 2)).neg_mem
  simpa [Nat.add_assoc] using
    polynomialPosition_mem_homogeneous
      (polynomialPosition_mem_homogeneous hf)

end CliffordAnalysis
