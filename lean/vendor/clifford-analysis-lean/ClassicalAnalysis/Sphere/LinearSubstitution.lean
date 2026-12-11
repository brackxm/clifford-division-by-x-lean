/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module
public import ClassicalAnalysis.Sphere.EuclideanPoint
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Linear substitutions in real polynomials and points

A real matrix `A : Fin n → Fin n → ℝ` acts on real polynomials by the substitution
`xⱼ ↦ ∑ₖ Aⱼₖ xₖ` (`scalarLinearSubst A`, an algebra homomorphism with the chain rule
`pderiv_scalarLinearSubst` and `scalarLinearSubst_comp` for the product `matrixMul A B`) and on
points by `linearSubstMap A x = A x`, with `idMatrix`, the reflections
`reflectionMatrix w = 1 − 2wwᵀ` (symmetric, involutive on points for `|w| = 1`).  Split out of
`CliffordAnalysis/Polynomial/LinearSubstitution.lean`, `Polynomial/SpinAction.lean` and
`Smooth/LinearSubstitution.lean` on 2026-12-02 (decision D26): the Clifford substitutions and the
spin action are built on them there.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open MvPolynomial

namespace ClassicalAnalysis

variable {n : ℕ}

/-- Substitution of the linear forms `∑ₖ Aⱼₖ xₖ` for the variables `xⱼ`. -/
def scalarLinearSubst (A : Fin n → Fin n → ℝ) :
    MvPolynomial (Fin n) ℝ →ₐ[ℝ] MvPolynomial (Fin n) ℝ :=
  aeval fun j => ∑ k, C (A j k) * X k

@[simp]
theorem scalarLinearSubst_X (A : Fin n → Fin n → ℝ) (j : Fin n) :
    scalarLinearSubst A (X j) = ∑ k, C (A j k) * X k := by
  simp [scalarLinearSubst]

/-- Constants are fixed.  Not a `simp` lemma: `simp` already knows it, from
`MvPolynomial.algHom_C`. -/
theorem scalarLinearSubst_C (A : Fin n → Fin n → ℝ) (r : ℝ) :
    scalarLinearSubst A (C r) = C r := by
  simp [scalarLinearSubst]

/-- **The chain rule for a linear substitution**: `∂ᵢ (p ∘ A) = ∑ⱼ Aⱼᵢ ((∂ⱼ p) ∘ A)`. -/
theorem pderiv_scalarLinearSubst (A : Fin n → Fin n → ℝ) (i : Fin n)
    (p : MvPolynomial (Fin n) ℝ) :
    pderiv i (scalarLinearSubst A p) =
      ∑ j, C (A j i) * scalarLinearSubst A (pderiv j p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib, mul_add]
  | mul_X p k hp =>
      have hX : (pderiv i) (∑ l, C (A k l) * X l) = C (A k i) := by
        rw [map_sum, Finset.sum_eq_single i]
        · simp
        · intro l _ hl
          simp [Derivation.leibniz, pderiv_X, Ne.symm hl]
        · simp
      have hR : ∀ j, (pderiv j) (p * X k) =
          p * (if j = k then (1 : MvPolynomial (Fin n) ℝ) else 0) + X k * (pderiv j) p := by
        intro j
        rw [Derivation.leibniz, pderiv_X]
        simp only [smul_eq_mul, Pi.single_apply]
        by_cases h : j = k
        · simp [h]
        · simp [h, Ne.symm h]
      have hsum1 : ∑ j, C (A j i) *
          (scalarLinearSubst A) (p * (if j = k then (1 : MvPolynomial (Fin n) ℝ) else 0)) =
          C (A k i) * scalarLinearSubst A p := by
        rw [Finset.sum_eq_single k]
        · simp
        · intro l _ hl
          simp [hl]
        · simp
      have hsum2 : ∑ j, C (A j i) * (scalarLinearSubst A) (X k * (pderiv j) p) =
          (scalarLinearSubst A) (X k) * (pderiv i) ((scalarLinearSubst A) p) := by
        rw [hp, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by rw [map_mul]; ring
      rw [map_mul, scalarLinearSubst_X, Derivation.leibniz, hX]
      simp only [hR, map_add, mul_add, Finset.sum_add_distrib, hsum1, hsum2,
        scalarLinearSubst_X, smul_eq_mul]
      ring

/-- The matrix product, in the convention `(A B)ⱼₗ = ∑ₖ Aⱼₖ Bₖₗ`. -/
def matrixMul (A B : Fin n → Fin n → ℝ) : Fin n → Fin n → ℝ :=
  fun j l => ∑ k, A j k * B k l

/-- **Substitutions compose**: `(p ∘ A) ∘ B = p ∘ (A B)`.  Reading both sides as functions,
`y ↦ p(A (B y))`. -/
theorem scalarLinearSubst_comp (A B : Fin n → Fin n → ℝ) (p : MvPolynomial (Fin n) ℝ) :
    scalarLinearSubst B (scalarLinearSubst A p) = scalarLinearSubst (matrixMul A B) p := by
  have h : ((scalarLinearSubst B).comp (scalarLinearSubst A)) =
      scalarLinearSubst (matrixMul A B) := by
    apply MvPolynomial.algHom_ext
    intro j
    rw [AlgHom.comp_apply, scalarLinearSubst_X, scalarLinearSubst_X, map_sum]
    simp only [map_mul, scalarLinearSubst_C, scalarLinearSubst_X, matrixMul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by rw [map_mul, mul_assoc]
  exact congrArg (fun T : MvPolynomial (Fin n) ℝ →ₐ[ℝ] MvPolynomial (Fin n) ℝ => T p) h

/-- The matrix of the reflection `x ↦ x − 2⟨x, w⟩ w` in the hyperplane `w^⊥`.  For a unit `w`
this is the map `x ↦ w x w` of the Clifford algebra; see `cliffordSandwich_standardBasisVector`. -/
def reflectionMatrix (w : Fin n → ℝ) : Fin n → Fin n → ℝ :=
  fun j k => (if j = k then (1 : ℝ) else 0) - 2 * w j * w k

/-- The reflection matrix is symmetric. -/
theorem reflectionMatrix_symm (w : Fin n → ℝ) (j k : Fin n) :
    reflectionMatrix w j k = reflectionMatrix w k j := by
  by_cases h : j = k
  · subst h; rfl
  · simp only [reflectionMatrix, h, Ne.symm h, ite_false]
    ring

/-- The identity matrix, in this file's convention. -/
def idMatrix (n : ℕ) : Fin n → Fin n → ℝ := fun j i => if j = i then 1 else 0

/-- The linear change of variables `x ↦ A x`, with `(A x)ⱼ = ∑ₖ Aⱼₖ xₖ` as in
`scalarLinearSubst`. -/
def linearSubstMap (A : Fin n → Fin n → ℝ) : EuclideanPoint n →L[ℝ] EuclideanPoint n :=
  LinearMap.toContinuousLinearMap (Matrix.of A).mulVecLin

theorem linearSubstMap_apply (A : Fin n → Fin n → ℝ) (y : EuclideanPoint n) (j : Fin n) :
    linearSubstMap A y j = ∑ k, A j k * y k := by
  simp [linearSubstMap, Matrix.mulVec, dotProduct]

/-- Substitutions compose as the matrices multiply: `(A B) y = A (B y)`. -/
theorem linearSubstMap_matrixMul (A B : Fin n → Fin n → ℝ) (y : EuclideanPoint n) :
    linearSubstMap (matrixMul A B) y = linearSubstMap A (linearSubstMap B y) := by
  funext j
  simp only [linearSubstMap_apply, matrixMul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

theorem linearSubstMap_idMatrix (y : EuclideanPoint n) : linearSubstMap (idMatrix n) y = y := by
  classical
  funext j
  simp [linearSubstMap_apply, idMatrix]

/-- **A reflection is an involution**: `x ↦ x − 2⟨x, w⟩ w` applied twice is the identity for a
unit `w`. -/
theorem linearSubstMap_reflectionMatrix_involutive {w : Fin n → ℝ} (hw : ∑ k, w k ^ 2 = 1) :
    Function.Involutive (linearSubstMap (reflectionMatrix w)) := by
  have hR : ∀ y : EuclideanPoint n, ∀ j, linearSubstMap (reflectionMatrix w) y j =
      y j - 2 * (∑ k, w k * y k) * w j := by
    intro y j
    rw [linearSubstMap_apply]
    have h1 : ∀ k, reflectionMatrix w j k * y k =
        (if j = k then y k else 0) - 2 * w j * (w k * y k) := fun k => by
      simp only [reflectionMatrix]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl fun k _ => h1 k, Finset.sum_sub_distrib, Finset.sum_ite_eq,
      ← Finset.mul_sum]
    simp only [Finset.mem_univ, ite_true]
    ring
  intro y
  funext j
  set S := ∑ k, w k * y k with hS
  have hsum : ∑ k, w k * linearSubstMap (reflectionMatrix w) y k = -S := by
    simp only [hR]
    rw [Finset.sum_congr rfl fun k _ =>
        show w k * (y k - 2 * S * w k) = w k * y k - 2 * S * w k ^ 2 by ring,
      Finset.sum_sub_distrib, ← Finset.mul_sum, hw, ← hS]
    ring
  rw [hR, hsum, hR]
  ring

/-- **A linear substitution preserves homogeneity**: every linear form `∑ₖ Aⱼₖ xₖ` is
homogeneous of degree one (mathlib's `MvPolynomial.IsHomogeneous.aeval`). -/
theorem isHomogeneous_scalarLinearSubst (A : Fin n → Fin n → ℝ) {p : MvPolynomial (Fin n) ℝ}
    {k : ℕ} (hp : p.IsHomogeneous k) : (scalarLinearSubst A p).IsHomogeneous k := by
  have h := hp.aeval (fun j => ∑ l, MvPolynomial.C (A j l) * MvPolynomial.X l) fun j =>
    MvPolynomial.IsHomogeneous.sum _ _ _ fun l _ => MvPolynomial.isHomogeneous_C_mul_X _ _
  rwa [one_mul] at h

end ClassicalAnalysis
