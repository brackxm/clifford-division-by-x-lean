/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Polynomial.HomogeneousDirac

/-!
# The polynomial position-vector operator

The Euclidean position vector is

`X = ∑ i, eᵢ xᵢ`.

Coordinate multiplication acts only on the scalar polynomial tensor factor and is
therefore Clifford-linear. Multiplication by the Clifford generator on the left is
only real-linear, so the full position-vector operator is packaged as a real-linear map.

The position operator raises homogeneous degree by one.

## References

For the vector variable `X = ∑ eₐ Xₐ` and `X² = −‖X‖²` see [BDS10, §2] and [BCRS89, p. 299]. Its
interaction with polynomial degree is [DSS92, II.1.12.1, (1.39) and Proposition 4, pp. 215–220].
All verified; see the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace CliffordAnalysis

open ClassicalAnalysis

/-- `Cl_{0,m} → Cl_{0,m+1}`, `eⱼ ↦ eⱼ₊₁`: the algebra of `ℝ^m` in that of `ℝ^{m+1} = ℝ × ℝ^m`. -/
def cliffordShift (m : ℕ) : EuclideanCliffordAlgebra m →ₐ[ℝ] EuclideanCliffordAlgebra (m + 1) :=
  CliffordAlgebra.map
    { toLinearMap := (Fin.consLinearEquiv ℝ fun _ : Fin (m + 1) => ℝ).toLinearMap ∘ₗ
        LinearMap.inr ℝ ℝ (Fin m → ℝ)
      map_app' := fun v => by
        simp [euclideanQuadraticForm, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_succ] }

theorem cliffordShift_gen {m : ℕ} (j : Fin m) :
    cliffordShift m (euclideanCliffordGenerator j) = euclideanCliffordGenerator j.succ := by
  rw [euclideanCliffordGenerator, cliffordShift, CliffordAlgebra.map_apply_ι]
  change CliffordAlgebra.ι _ (Fin.cons (0 : ℝ) (standardBasisVector j) : Fin (m + 1) → ℝ) = _
  congr 1
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [standardBasisVector, Fin.succ_ne_zero]
  · simp [standardBasisVector, Pi.single_apply]

/-- Distinct standard Euclidean Clifford generators anticommute. -/
theorem euclideanCliffordGenerator_anticommute
    {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    euclideanCliffordGenerator i * euclideanCliffordGenerator j +
      euclideanCliffordGenerator j * euclideanCliffordGenerator i = 0 := by
  exact (standardCliffordFrame n).gen_anticommute hij

/-- `(e_{i₀} e_{i₁})² = −1` for distinct generators. -/
theorem planeVar_bivector_sq {m : ℕ} {i₀ i₁ : Fin m} (h01 : i₀ ≠ i₁) :
    euclideanCliffordGenerator i₀ * euclideanCliffordGenerator i₁ *
      (euclideanCliffordGenerator i₀ * euclideanCliffordGenerator i₁) = -1 := by
  have ha : euclideanCliffordGenerator i₁ * euclideanCliffordGenerator i₀ =
      -(euclideanCliffordGenerator i₀ * euclideanCliffordGenerator i₁ : EuclideanCliffordAlgebra m) :=
    eq_neg_of_add_eq_zero_left (euclideanCliffordGenerator_anticommute (Ne.symm h01))
  rw [mul_assoc, ← mul_assoc (euclideanCliffordGenerator i₁), ha, neg_mul, mul_neg, mul_assoc,
    euclideanCliffordGenerator_sq, ← mul_assoc, mul_neg_one, euclideanCliffordGenerator_sq, neg_neg]

/-- `eᵢ e_j + e_j eᵢ = −2δᵢⱼ` in the Clifford algebra. -/
theorem euclideanCliffordGenerator_anticommutator {n : ℕ} (i j : Fin n) :
    euclideanCliffordGenerator i * euclideanCliffordGenerator j +
        euclideanCliffordGenerator j * euclideanCliffordGenerator i =
      if i = j then -2 else 0 := by
  split_ifs with h
  · subst h
    rw [euclideanCliffordGenerator_sq]
    norm_num
  · exact euclideanCliffordGenerator_anticommute h

/-- `(e₁e₂)² = −1` in `Cl_{0,2}`. -/
theorem planeBivector_mul_self :
    euclideanCliffordGenerator (n := 2) 0 * euclideanCliffordGenerator 1 *
      (euclideanCliffordGenerator 0 * euclideanCliffordGenerator 1) = -1 := by
  have h10 : euclideanCliffordGenerator (n := 2) 1 * euclideanCliffordGenerator 0 =
      -(euclideanCliffordGenerator 0 * euclideanCliffordGenerator 1) :=
    eq_neg_of_add_eq_zero_left (euclideanCliffordGenerator_anticommute (by decide))
  rw [mul_assoc, ← mul_assoc (euclideanCliffordGenerator 1), h10, neg_mul, mul_neg, ← mul_assoc,
    ← mul_assoc, euclideanCliffordGenerator_sq, neg_one_mul, neg_mul, euclideanCliffordGenerator_sq,
    neg_neg]

/-- Multiplication by the `i`th coordinate on Clifford-valued polynomials. -/
def polynomialCoordinateMultiplication {n : ℕ} (i : Fin n) :
    CliffordPolynomial n →ₗ[EuclideanCliffordAlgebra n] CliffordPolynomial n :=
  TensorProduct.AlgebraTensorModule.lTensor
    (EuclideanCliffordAlgebra n)
    (EuclideanCliffordAlgebra n)
    (LinearMap.mulLeft ℝ (MvPolynomial.X i))

/-- Value of coordinate multiplication on a pure tensor.  True by `rfl`:
`polynomialCoordinateMultiplication i` is *defined* as `lTensor` of
`LinearMap.mulLeft ℝ (X i)`. -/
@[simp]
theorem polynomialCoordinateMultiplication_tmul
    {n : ℕ} (i : Fin n)
    (a : EuclideanCliffordAlgebra n)
    (p : MvPolynomial (Fin n) ℝ) :
    polynomialCoordinateMultiplication i (CliffordPolynomial.tmul a p) =
      CliffordPolynomial.tmul a (MvPolynomial.X i * p) := by
  rfl

/-- The `i`th summand `eᵢ xᵢ` of the position-vector operator, as a real-linear map. -/
def polynomialPositionTermLinearMap {n : ℕ} (i : Fin n) :
    CliffordPolynomial n →ₗ[ℝ] CliffordPolynomial n :=
  (leftCliffordMulRealLinear (euclideanCliffordGenerator i)).comp
    ((polynomialCoordinateMultiplication i).restrictScalars ℝ)

/-- The Euclidean position-vector operator `X = ∑ i, eᵢ xᵢ`. -/
def polynomialPositionLinearMap {n : ℕ} :
    CliffordPolynomial n →ₗ[ℝ] CliffordPolynomial n :=
  ∑ i, polynomialPositionTermLinearMap i

/-- Apply the Euclidean position-vector operator to a Clifford polynomial. -/
def polynomialPosition {n : ℕ} (f : CliffordPolynomial n) : CliffordPolynomial n :=
  polynomialPositionLinearMap f

/-- The position-vector operator unfolds to the coordinate sum `∑ i, eᵢ xᵢ`.  Definitional:
`polynomialPositionLinearMap` is *defined* as that sum of term maps, and the proof only
unfolds it.  The pure-tensor value `polynomialPosition_tmul` is the form downstream
computations use. -/
theorem polynomialPosition_eq_sum
    {n : ℕ} (f : CliffordPolynomial n) :
    polynomialPosition f =
      ∑ i, euclideanCliffordGenerator i • polynomialCoordinateMultiplication i f := by
  classical
  simp [polynomialPosition, polynomialPositionLinearMap,
    polynomialPositionTermLinearMap, leftCliffordMulRealLinear]

/-- Pure-tensor formula for the position-vector operator. -/
theorem polynomialPosition_tmul
    {n : ℕ}
    (a : EuclideanCliffordAlgebra n)
    (p : MvPolynomial (Fin n) ℝ) :
    polynomialPosition (CliffordPolynomial.tmul a p) =
      ∑ i, CliffordPolynomial.tmul
        (euclideanCliffordGenerator i * a) (MvPolynomial.X i * p) := by
  classical
  rw [polynomialPosition_eq_sum]
  apply Finset.sum_congr rfl
  intro i hi
  change
    euclideanCliffordGenerator i •
        (a ⊗ₜ[ℝ] (MvPolynomial.X i * p)) =
      (euclideanCliffordGenerator i * a) ⊗ₜ[ℝ] (MvPolynomial.X i * p)
  rw [TensorProduct.smul_tmul', smul_eq_mul]

/-- Multiplication by a coordinate restricted between scalar homogeneous pieces. -/
def scalarHomogeneousCoordinateMultiplication
    {n k : ℕ} (i : Fin n) :
    ScalarHomogeneousPolynomial n k →ₗ[ℝ]
      ScalarHomogeneousPolynomial n (k + 1) :=
  ((LinearMap.mulLeft ℝ (MvPolynomial.X i)).domRestrict
    (MvPolynomial.homogeneousSubmodule (Fin n) ℝ k)).codRestrict
      (MvPolynomial.homogeneousSubmodule (Fin n) ℝ (k + 1))
      (fun p => by
        change (MvPolynomial.X i * p.1).IsHomogeneous (k + 1)
        simpa [Nat.add_comm] using
          (MvPolynomial.isHomogeneous_X (R := ℝ) i).mul p.2)

/-- Coordinate multiplication on the tensor presentation of homogeneous Clifford polynomials. -/
def homogeneousTensorCoordinateMultiplication
    {n k : ℕ} (i : Fin n) :
    HomogeneousCliffordTensor n k →ₗ[EuclideanCliffordAlgebra n]
      HomogeneousCliffordTensor n (k + 1) :=
  TensorProduct.AlgebraTensorModule.lTensor
    (EuclideanCliffordAlgebra n)
    (EuclideanCliffordAlgebra n)
    (scalarHomogeneousCoordinateMultiplication (k := k) i)

/-- Coordinate multiplication commutes with the inclusions of homogeneous pieces. -/
theorem polynomialCoordinateMultiplication_comp_homogeneousCliffordInclusion
    {n k : ℕ} (i : Fin n) :
    (polynomialCoordinateMultiplication i).comp (homogeneousCliffordInclusion n k) =
      (homogeneousCliffordInclusion n (k + 1)).comp
        (homogeneousTensorCoordinateMultiplication (k := k) i) := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro a p
  rfl

/-- Multiplication by a coordinate raises homogeneous degree by one. -/
theorem polynomialCoordinateMultiplication_mem_homogeneous
    {n k : ℕ} (i : Fin n) {f : CliffordPolynomial n}
    (hf : f ∈ homogeneousCliffordSubmodule n k) :
    polynomialCoordinateMultiplication i f ∈ homogeneousCliffordSubmodule n (k + 1) := by
  rcases hf with ⟨z, rfl⟩
  refine ⟨homogeneousTensorCoordinateMultiplication (k := k) i z, ?_⟩
  simpa [LinearMap.comp_apply] using congrArg
    (fun T : HomogeneousCliffordTensor n k →ₗ[EuclideanCliffordAlgebra n] CliffordPolynomial n =>
      T z)
    (polynomialCoordinateMultiplication_comp_homogeneousCliffordInclusion (k := k) i).symm

/-- The position-vector operator raises homogeneous degree by one. -/
theorem polynomialPosition_mem_homogeneous
    {n k : ℕ} {f : CliffordPolynomial n}
    (hf : f ∈ homogeneousCliffordSubmodule n k) :
    polynomialPosition f ∈ homogeneousCliffordSubmodule n (k + 1) := by
  classical
  rw [polynomialPosition_eq_sum]
  apply Submodule.sum_mem
  intro i hi
  exact (homogeneousCliffordSubmodule n (k + 1)).smul_mem _
    (polynomialCoordinateMultiplication_mem_homogeneous i hf)

end CliffordAnalysis
