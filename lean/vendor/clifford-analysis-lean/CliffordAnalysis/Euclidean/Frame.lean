/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Algebra.CliffordFrame
public import ClassicalAnalysis.Sphere.EuclideanPoint

/-!
# The standard Euclidean Clifford frame

This file constructs the canonical negative orthonormal frame on `Fin n → ℝ`.
The quadratic form is

`Q(x) = -∑ i, x i ^ 2`,

so the standard coordinate vectors have square `-1` and are pairwise orthogonal; their images
`euclideanCliffordGenerator i` in `Cl_{0,n}` are the standard generators.

The standard coordinate vectors `standardBasisVector i = Pi.single i 1` are defined in
`ClassicalAnalysis/Sphere/EuclideanPoint.lean` (moved there on 2026-12-02, decision D26).
-/

@[expose] public section

open scoped BigOperators

open ClassicalAnalysis

namespace CliffordAnalysis

/-- The negative-definite Euclidean quadratic form on `Fin n → ℝ`. -/
def euclideanQuadraticForm (n : ℕ) : QuadraticForm ℝ (Fin n → ℝ) :=
  QuadraticMap.weightedSumSquares ℝ (fun _ : Fin n => (-1 : ℝ))

/-- The Euclidean Clifford algebra `Cl_{0,n}`.

Defined here rather than in `Polynomial/Basic.lean`, where it used to live.  It is a statement
about the quadratic form directly above and says nothing about polynomials; keeping it in the
polynomial layer forced `Euclidean/Basis.lean` to import that layer, which was the single
public import making `Euclidean` and `Polynomial` mutually dependent. -/
abbrev EuclideanCliffordAlgebra (n : ℕ) :=
  CliffordAlgebra (euclideanQuadraticForm n)

/-- The Euclidean quadratic form in coordinates: `Q(v) = −∑ vₖ²`. -/
theorem euclideanQuadraticForm_eq_neg_sum {n : ℕ} (v : Fin n → ℝ) :
    euclideanQuadraticForm n v = -∑ k, v k ^ 2 := by
  rw [euclideanQuadraticForm, QuadraticMap.weightedSumSquares_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- `Q(v) = −∑ vₖ vₖ`. -/
theorem euclideanQuadraticForm_eq_neg_sum_mul {n : ℕ} (v : Fin n → ℝ) :
    euclideanQuadraticForm n v = -∑ k, v k * v k := by
  simp only [euclideanQuadraticForm_eq_neg_sum, sq]

@[simp]
theorem euclideanQuadraticForm_standardBasisVector {n : ℕ} (i : Fin n) :
    euclideanQuadraticForm n (standardBasisVector i) = -1 := by
  classical
  rw [euclideanQuadraticForm, QuadraticMap.weightedSumSquares_apply]
  rw [Fintype.sum_eq_single i]
  · simp [standardBasisVector]
  · intro j hji
    simp [standardBasisVector, hji]

/-- A vector is the sum of its coordinates against the generators. -/
theorem ι_eq_sum_smul_generator {n : ℕ} (v : Fin n → ℝ) :
    CliffordAlgebra.ι (euclideanQuadraticForm n) v =
      ∑ i, v i • CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) := by
  classical
  have hbasis : v = ∑ i, v i • standardBasisVector (n := n) i := by
    funext k
    simp [standardBasisVector, Pi.single_apply, Finset.sum_ite_eq]
  conv_lhs => rw [hbasis]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => map_smul _ _ _

/-- Distinct standard coordinate vectors are orthogonal for the negative Euclidean form. -/
theorem euclideanQuadraticForm_polar_standardBasisVector
    {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    QuadraticMap.polar (euclideanQuadraticForm n)
      (standardBasisVector i) (standardBasisVector j) = 0 := by
  classical
  simp only [QuadraticMap.polar, euclideanQuadraticForm,
    QuadraticMap.weightedSumSquares_apply, smul_eq_mul, Pi.add_apply]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_eq_zero
  intro k hk
  by_cases hik : i = k
  · subst k
    simp [standardBasisVector, hij]
  · simp [standardBasisVector, Pi.single_apply, hik]

/-- The canonical negative orthonormal Clifford frame indexed by `Fin n`. -/
def standardCliffordFrame (n : ℕ) :
    CliffordFrame (euclideanQuadraticForm n) (Fin n) where
  vec := standardBasisVector
  sq := euclideanQuadraticForm_standardBasisVector
  orth := euclideanQuadraticForm_polar_standardBasisVector

/-- The frame vectors of the standard Clifford frame are the standard coordinate vectors.
True by `rfl`: `vec := standardBasisVector` is how the frame is defined.  The content of
`standardCliffordFrame` is in its `sq` and `orth` fields. -/
@[simp]
theorem standardCliffordFrame_vec {n : ℕ} (i : Fin n) :
    (standardCliffordFrame n).vec i = standardBasisVector i :=
  rfl

/-- The polar form of `Cl_{0,n}`: `polar(u, w) = −2 ∑ uᵢ wᵢ`. -/
theorem polar_euclideanQuadraticForm_eq_sum {n : ℕ} (u w : Fin n → ℝ) :
    QuadraticMap.polar (euclideanQuadraticForm n) u w = -2 * ∑ i, u i * w i := by
  simp only [QuadraticMap.polar, euclideanQuadraticForm, QuadraticMap.weightedSumSquares_apply,
    Pi.add_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **`ab + ba = −2⟨a, b⟩`** in `Cl_{0,n}`: the anticommutator of two vectors is the polar form of
`Q = −|·|²` [DSS92, 0.4.3.2, (4.6), p. 22]. -/
theorem ι_mul_ι_add_ι_mul_ι {n : ℕ} (a b : Fin n → ℝ) :
    CliffordAlgebra.ι (euclideanQuadraticForm n) a * CliffordAlgebra.ι (euclideanQuadraticForm n) b +
        CliffordAlgebra.ι (euclideanQuadraticForm n) b * CliffordAlgebra.ι (euclideanQuadraticForm n) a =
      algebraMap ℝ _ (-2 * dotProduct a b) := by
  rw [CliffordAlgebra.ι_mul_ι_add_swap, polar_euclideanQuadraticForm_eq_sum]
  rfl

/-- `eᵢ² = -1`. -/
theorem gen_mul_gen_self {n : ℕ} (i : Fin n) :
    CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) *
      CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) = -1 :=
  (standardCliffordFrame n).gen_sq i

/-- A vector of `ℝ³` in the generators: `v = v₀e₀ + v₁e₁ + v₂e₂`. -/
theorem ι_three_eq (v : Fin 3 → ℝ) :
    CliffordAlgebra.ι (euclideanQuadraticForm 3) v =
      v 0 • CliffordAlgebra.ι (euclideanQuadraticForm 3) (standardBasisVector 0) +
        v 1 • CliffordAlgebra.ι (euclideanQuadraticForm 3) (standardBasisVector 1) +
        v 2 • CliffordAlgebra.ι (euclideanQuadraticForm 3) (standardBasisVector 2) := by
  have hv : v = v 0 • standardBasisVector 0 + v 1 • standardBasisVector 1 +
      v 2 • standardBasisVector 2 := by
    funext i; fin_cases i <;> simp [standardBasisVector]
  conv_lhs => rw [hv]
  simp only [map_add, map_smul]

/-- `eₖ eₗ = −eₗ eₖ`, `k ≠ l`. -/
theorem ι_standardBasisVector_mul_comm {n : ℕ} {k l : Fin n} (h : k ≠ l) :
    CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector k) *
        CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector l) =
      -(CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector l) *
        CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector k)) :=
  eq_neg_of_add_eq_zero_left ((standardCliffordFrame n).gen_anticommute h)

/-- The `i`th standard Clifford generator. -/
def euclideanCliffordGenerator {n : ℕ} (i : Fin n) : EuclideanCliffordAlgebra n :=
  CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i)

@[simp]
theorem euclideanCliffordGenerator_sq {n : ℕ} (i : Fin n) :
    euclideanCliffordGenerator i * euclideanCliffordGenerator i = -1 := by
  exact (standardCliffordFrame n).gen_sq i

end CliffordAnalysis
