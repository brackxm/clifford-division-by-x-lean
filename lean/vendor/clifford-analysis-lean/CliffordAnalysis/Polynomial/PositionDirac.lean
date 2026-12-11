/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Polynomial.Position

/-!
# Dirac-position identities on Clifford polynomials

This file proves the basic anticommutator relation between the Euclidean Dirac operator
and multiplication by the position vector:

`D (X f) + X (D f) = -2 E f - n f`,

where `E = ∑ i, xᵢ ∂ᵢ` is the Euler operator. On homogeneous polynomials of degree `k`
this becomes

`D (X f) + X (D f) = -(2k+n) f`.

For a homogeneous monogenic polynomial, the second term vanishes and therefore
`D (X f) = -(2k+n) f`. This is one of the main algebraic inputs for Fischer decomposition.

## References

The anticommutator `DX + XD = −2E − n` follows in two lines from [DSS92, II.1.12.1, (1.39)(iv)
and the Corollary to Proposition 1, pp. 215–217] (`x∂ = −r∂_r − Γ`, `x∂ − ∂x = (m+1) − 2Γ`); it is
not displayed there as such. Its monogenic case `D(xP_k) = −(2k+m+1)P_k` is [DSS92, II.1.12.1,
Corollary 1, p. 219] and [BCRS89, p. 299] (`D(x m_{j−1}) = (2−n−2j) m_{j−1}`), both verified with
`n = m + 1`. See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace CliffordAnalysis

/-- The Euler operator `E = ∑ i, xᵢ ∂ᵢ` on Clifford-valued polynomials. -/
def polynomialEulerLinearMap {n : ℕ} :
    CliffordPolynomial n →ₗ[EuclideanCliffordAlgebra n] CliffordPolynomial n :=
  ∑ i, (polynomialCoordinateMultiplication i).comp (polynomialPartialDerivative i)

/-- Apply the polynomial Euler operator. -/
def polynomialEuler {n : ℕ} (f : CliffordPolynomial n) : CliffordPolynomial n :=
  polynomialEulerLinearMap f

/-- The Euler operator unfolds to the coordinate sum `∑ i, xᵢ ∂ᵢ`.  Definitional:
`polynomialEulerLinearMap` is *defined* as that sum, and the proof only unfolds it.
Euler's identity `E f = k f` on the degree-`k` piece is the earned statement; see
`polynomialEuler_eq_nsmul_of_mem_homogeneous`. -/
theorem polynomialEuler_eq_sum
    {n : ℕ} (f : CliffordPolynomial n) :
    polynomialEuler f =
      ∑ i, polynomialCoordinateMultiplication i (polynomialPartialDerivative i f) := by
  classical
  simp [polynomialEuler, polynomialEulerLinearMap]

/-- On the degree-`k` homogeneous piece, the Euler operator is multiplication by `k`. -/
theorem polynomialEuler_comp_homogeneousCliffordInclusion
    {n k : ℕ} :
    (polynomialEulerLinearMap (n := n)).comp (homogeneousCliffordInclusion n k) =
      k • homogeneousCliffordInclusion n k := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro a p
  change polynomialEuler (CliffordPolynomial.tmul a p.1) =
    k • CliffordPolynomial.tmul a p.1
  rw [polynomialEuler_eq_sum]
  simp_rw [polynomialPartialDerivative_tmul, polynomialCoordinateMultiplication_tmul]
  let T : MvPolynomial (Fin n) ℝ →ₗ[ℝ] CliffordPolynomial n :=
    TensorProduct.mk ℝ (EuclideanCliffordAlgebra n) (MvPolynomial (Fin n) ℝ) a
  change (∑ i, T (MvPolynomial.X i * MvPolynomial.pderiv i p.1)) = k • T p.1
  rw [← map_sum, p.2.sum_X_mul_pderiv, map_nsmul]

/-- Euler's identity for a homogeneous Clifford-valued polynomial. -/
theorem polynomialEuler_eq_nsmul_of_mem_homogeneous
    {n k : ℕ} {f : CliffordPolynomial n}
    (hf : f ∈ homogeneousCliffordSubmodule n k) :
    polynomialEuler f = k • f := by
  rcases hf with ⟨z, rfl⟩
  have h := congrArg
    (fun T : HomogeneousCliffordTensor n k →ₗ[EuclideanCliffordAlgebra n] CliffordPolynomial n =>
      T z)
    (polynomialEuler_comp_homogeneousCliffordInclusion (n := n) (k := k))
  simpa [polynomialEuler, LinearMap.comp_apply] using h

/-- Scalar linear-map form of the diagonal coordinate product rule. -/
private theorem mvPolynomial_pderiv_comp_mulLeft_self
    {n : ℕ} (i : Fin n) :
    (MvPolynomial.pderiv i).toLinearMap.comp
        (LinearMap.mulLeft ℝ (MvPolynomial.X i)) =
      (LinearMap.mulLeft ℝ (MvPolynomial.X i)).comp
          (MvPolynomial.pderiv i).toLinearMap + LinearMap.id := by
  ext p
  simp

/-- Scalar linear-map form of the product rule for distinct coordinates. -/
private theorem mvPolynomial_pderiv_comp_mulLeft_of_ne
    {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    (MvPolynomial.pderiv i).toLinearMap.comp
        (LinearMap.mulLeft ℝ (MvPolynomial.X j)) =
      (LinearMap.mulLeft ℝ (MvPolynomial.X j)).comp
        (MvPolynomial.pderiv i).toLinearMap := by
  ext p
  simp [hij]

/-- Clifford-linear map form of the diagonal coordinate product rule. -/
theorem polynomialPartialDerivative_comp_coordinateMultiplication_self
    {n : ℕ} (i : Fin n) :
    (polynomialPartialDerivative i).comp (polynomialCoordinateMultiplication i) =
      (polynomialCoordinateMultiplication i).comp (polynomialPartialDerivative i) +
        LinearMap.id := by
  have hscalar := mvPolynomial_pderiv_comp_mulLeft_self (n := n) i
  have ht := congrArg
    (fun T : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ =>
      TensorProduct.AlgebraTensorModule.lTensor
        (EuclideanCliffordAlgebra n) (EuclideanCliffordAlgebra n) T)
    hscalar
  simpa [polynomialPartialDerivative, polynomialCoordinateMultiplication,
    TensorProduct.AlgebraTensorModule.lTensor_comp] using ht

/-- Clifford-linear map form of the product rule for distinct coordinates. -/
theorem polynomialPartialDerivative_comp_coordinateMultiplication_of_ne
    {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    (polynomialPartialDerivative i).comp (polynomialCoordinateMultiplication j) =
      (polynomialCoordinateMultiplication j).comp (polynomialPartialDerivative i) := by
  have hscalar := mvPolynomial_pderiv_comp_mulLeft_of_ne (n := n) i j hij
  have ht := congrArg
    (fun T : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ =>
      TensorProduct.AlgebraTensorModule.lTensor
        (EuclideanCliffordAlgebra n) (EuclideanCliffordAlgebra n) T)
    hscalar
  simpa [polynomialPartialDerivative, polynomialCoordinateMultiplication,
    TensorProduct.AlgebraTensorModule.lTensor_comp] using ht

/-- Pointwise product rule for a partial derivative and coordinate multiplication. -/
theorem polynomialPartialDerivative_coordinateMultiplication_apply
    {n : ℕ} (i j : Fin n) (f : CliffordPolynomial n) :
    polynomialPartialDerivative i (polynomialCoordinateMultiplication j f) =
      polynomialCoordinateMultiplication j (polynomialPartialDerivative i f) +
        (if i = j then f else 0) := by
  by_cases hij : i = j
  · subst j
    have h := congrArg
      (fun T : CliffordPolynomial n →ₗ[EuclideanCliffordAlgebra n] CliffordPolynomial n => T f)
      (polynomialPartialDerivative_comp_coordinateMultiplication_self (n := n) i)
    simpa [LinearMap.comp_apply] using h
  · have h := congrArg
      (fun T : CliffordPolynomial n →ₗ[EuclideanCliffordAlgebra n] CliffordPolynomial n => T f)
      (polynomialPartialDerivative_comp_coordinateMultiplication_of_ne (n := n) i j hij)
    simpa [LinearMap.comp_apply, hij] using h

/-- The Kronecker-delta contribution in the Dirac derivative of the position operator. -/
private theorem cliffordPosition_delta_sum
    {n : ℕ} (i : Fin n) (f : CliffordPolynomial n) :
    (∑ j,
      (euclideanCliffordGenerator (n := n) i * euclideanCliffordGenerator (n := n) j) •
        (if i = j then f else 0)) =
      (euclideanCliffordGenerator (n := n) i * euclideanCliffordGenerator (n := n) i) • f := by
  classical
  rw [Fintype.sum_eq_single i]
  · simp
  · intro j hji
    have hij : i ≠ j := Ne.symm hji
    simp [hij]

/-- Double-sum form of the Kronecker-delta contribution. -/
private theorem cliffordPosition_delta_double_sum
    {n : ℕ} (f : CliffordPolynomial n) :
    (∑ i, ∑ j,
      (euclideanCliffordGenerator (n := n) i * euclideanCliffordGenerator (n := n) j) •
        (if i = j then f else 0)) =
      ∑ i, (euclideanCliffordGenerator (n := n) i * euclideanCliffordGenerator (n := n) i) • f := by
  classical
  apply Finset.sum_congr rfl
  intro i hi
  exact cliffordPosition_delta_sum i f

/-- Contract a full double sum against the Clifford anticommutator. -/
theorem cliffordPosition_anticommutator_sum
    {n : ℕ} (h : Fin n → Fin n → CliffordPolynomial n) :
    (∑ i, ∑ j,
      (euclideanCliffordGenerator (n := n) i * euclideanCliffordGenerator (n := n) j) • h i j) +
      (∑ i, ∑ j,
        (euclideanCliffordGenerator (n := n) j * euclideanCliffordGenerator (n := n) i) • h i j) =
      -((2 : ℕ) • ∑ i, h i i) := by
  classical
  calc
    (∑ i, ∑ j,
      (euclideanCliffordGenerator (n := n) i * euclideanCliffordGenerator (n := n) j) • h i j) +
      (∑ i, ∑ j,
        (euclideanCliffordGenerator (n := n) j * euclideanCliffordGenerator (n := n) i) • h i j) =
      ∑ i, ∑ j,
        ((euclideanCliffordGenerator (n := n) i * euclideanCliffordGenerator (n := n) j) • h i j +
          (euclideanCliffordGenerator (n := n) j * euclideanCliffordGenerator (n := n) i) •
            h i j) := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro i hi
            rw [← Finset.sum_add_distrib]
    _ = ∑ i, ∑ j,
        (euclideanCliffordGenerator (n := n) i * euclideanCliffordGenerator (n := n) j +
          euclideanCliffordGenerator (n := n) j * euclideanCliffordGenerator (n := n) i) •
            h i j := by
          apply Finset.sum_congr rfl
          intro i hi
          apply Finset.sum_congr rfl
          intro j hj
          rw [add_smul]
    _ = ∑ i, (-h i i + -h i i) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [Fintype.sum_eq_single i]
          · rw [euclideanCliffordGenerator_sq (n := n) i, add_smul, neg_smul, one_smul]
          · intro j hji
            have hij : i ≠ j := Ne.symm hji
            rw [euclideanCliffordGenerator_anticommute (n := n) hij]
            simp
    _ = -((2 : ℕ) • ∑ i, h i i) := by
          simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, two_nsmul]
          abel

/-- The sum of the diagonal Clifford squares is `-n`. -/
theorem cliffordPosition_sum_sq_smul
    {n : ℕ} (f : CliffordPolynomial n) :
    (∑ i,
      (euclideanCliffordGenerator (n := n) i * euclideanCliffordGenerator (n := n) i) • f) =
      -(n • f) := by
  calc
    (∑ i,
      (euclideanCliffordGenerator (n := n) i * euclideanCliffordGenerator (n := n) i) • f) =
        ∑ _i : Fin n, -f := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [euclideanCliffordGenerator_sq (n := n) i]
          exact neg_one_smul (EuclideanCliffordAlgebra n) f
    _ = n • (-f) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    _ = -(n • f) := by
      rw [neg_nsmul]

/-- Expansion of `D (X f)` into the derivative and Kronecker-delta terms. -/
private theorem polynomialDirac_polynomialPosition_expand
    {n : ℕ} (f : CliffordPolynomial n) :
    polynomialDirac (polynomialPosition f) =
      (∑ i, ∑ j,
        (euclideanCliffordGenerator (n := n) i * euclideanCliffordGenerator (n := n) j) •
          polynomialCoordinateMultiplication j (polynomialPartialDerivative i f)) +
      ∑ i, (euclideanCliffordGenerator (n := n) i * euclideanCliffordGenerator (n := n) i) • f := by
  classical
  rw [polynomialDirac_eq_sum, polynomialPosition_eq_sum]
  change
    (∑ i, euclideanCliffordGenerator (n := n) i •
      polynomialPartialDerivative i
        (∑ j, euclideanCliffordGenerator (n := n) j • polynomialCoordinateMultiplication j f)) = _
  simp_rw [map_sum, map_smul, Finset.smul_sum, smul_smul]
  simp_rw [polynomialPartialDerivative_coordinateMultiplication_apply, smul_add]
  simp_rw [Finset.sum_add_distrib]
  rw [cliffordPosition_delta_double_sum]

/-- Expansion of `X (D f)` as the transposed Clifford double sum. -/
private theorem polynomialPosition_dirac_expand
    {n : ℕ} (f : CliffordPolynomial n) :
    polynomialPosition (polynomialDirac f) =
      ∑ i, ∑ j,
        (euclideanCliffordGenerator (n := n) j * euclideanCliffordGenerator (n := n) i) •
          polynomialCoordinateMultiplication j (polynomialPartialDerivative i f) := by
  classical
  rw [polynomialPosition_eq_sum, polynomialDirac_eq_sum]
  change
    (∑ j, euclideanCliffordGenerator (n := n) j •
      polynomialCoordinateMultiplication j
        (∑ i, euclideanCliffordGenerator (n := n) i • polynomialPartialDerivative i f)) = _
  simp_rw [map_sum, map_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]

/-- The polynomial Dirac-position anticommutator identity. -/
theorem polynomialDirac_polynomialPosition_anticomm
    {n : ℕ} (f : CliffordPolynomial n) :
    polynomialDirac (polynomialPosition f) + polynomialPosition (polynomialDirac f) =
      -((2 : ℕ) • polynomialEuler f) - n • f := by
  rw [polynomialDirac_polynomialPosition_expand, polynomialPosition_dirac_expand]
  have hanti := cliffordPosition_anticommutator_sum
    (fun i j => polynomialCoordinateMultiplication j (polynomialPartialDerivative i f))
  rw [← polynomialEuler_eq_sum] at hanti
  have hsq := cliffordPosition_sum_sq_smul f
  rw [hsq]
  rw [← hanti]
  abel

/-- On a degree-`k` homogeneous piece, `D X + X D` is the scalar `-(2k+n)`. -/
theorem polynomialDirac_polynomialPosition_anticomm_homogeneous
    {n k : ℕ} {f : CliffordPolynomial n}
    (hf : f ∈ homogeneousCliffordSubmodule n k) :
    polynomialDirac (polynomialPosition f) + polynomialPosition (polynomialDirac f) =
      -((2 * k + n) • f) := by
  rw [polynomialDirac_polynomialPosition_anticomm]
  rw [polynomialEuler_eq_nsmul_of_mem_homogeneous hf]
  rw [smul_smul, add_nsmul]
  abel

/-- For a homogeneous monogenic polynomial, `D (X f) = -(2k+n) f`. -/
theorem polynomialDirac_polynomialPosition_of_homogeneous_monogenic
    {n k : ℕ} {f : CliffordPolynomial n}
    (hf : f ∈ homogeneousCliffordSubmodule n k)
    (hmono : PolynomialMonogenic f) :
    polynomialDirac (polynomialPosition f) = -((2 * k + n) • f) := by
  have h := polynomialDirac_polynomialPosition_anticomm_homogeneous hf
  unfold PolynomialMonogenic at hmono
  rw [hmono] at h
  simpa [polynomialPosition] using h

/-- The Dirac-position identity on the packaged degree-`k` monogenic space. -/
theorem polynomialDirac_polynomialPosition_homogeneousMonogenic
    {n k : ℕ} (f : HomogeneousMonogenicPolynomial n k) :
    polynomialDirac (polynomialPosition f.1) = -((2 * k + n) • f.1) := by
  have hf := (mem_homogeneousMonogenicSubmodule f.1).mp f.2
  exact polynomialDirac_polynomialPosition_of_homogeneous_monogenic hf.1 hf.2

end CliffordAnalysis
