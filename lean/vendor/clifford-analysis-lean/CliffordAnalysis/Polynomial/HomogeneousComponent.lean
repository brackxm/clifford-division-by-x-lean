/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Polynomial.PositionDirac

/-!
# Homogeneous components of Clifford polynomials, and eigenvectors of `E`

mathlib's `MvPolynomial.homogeneousComponent k` extracts the degree-`k` part of a scalar
polynomial.  Tensoring it with the identity on `Cl_{0,n}` gives the degree-`k` component of a
Clifford polynomial (`cliffordHomogeneousComponent`), with the three properties one expects:

* it lands in the degree-`k` piece (`cliffordHomogeneousComponent_mem`);
* the components add up to the polynomial (`exists_sum_cliffordHomogeneousComponent`);
* the Euler operator acts on the `k`-th component by `k` (`cliffordHomogeneousComponent_euler`).

The payoff is the step [DSS92, II.1.12.1, p. 220] opens the proof of Proposition 4 with: a
nonzero eigenvector of `E` is homogeneous, of degree its eigenvalue
(`exists_mem_homogeneous_of_polynomialEuler_eq_smul`).
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace CliffordAnalysis

open MvPolynomial

/-- The scalar Euler operator on a homogeneous component: `E(p_k) = k p_k`, read off after
extracting the component: `(E p)_k = k p_k`. -/
theorem homogeneousComponent_sum_X_mul_pderiv {n : ℕ} (k : ℕ) (p : MvPolynomial (Fin n) ℝ) :
    homogeneousComponent k (∑ i, X i * pderiv i p) = k • homogeneousComponent k p := by
  have hsplit : ∑ i, X i * pderiv i p =
      ∑ j ∈ Finset.range (p.totalDegree + 1), j • homogeneousComponent j p := by
    conv_lhs => rw [← sum_homogeneousComponent p]
    simp only [map_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact (homogeneousComponent_isHomogeneous j p).sum_X_mul_pderiv
  have hcomp : ∀ j, homogeneousComponent k (homogeneousComponent j p) =
      if k = j then homogeneousComponent j p else 0 := fun j =>
    homogeneousComponent_of_mem (homogeneousComponent_isHomogeneous j p)
  rw [hsplit, map_sum]
  simp only [map_nsmul, hcomp, smul_ite, smul_zero]
  rw [Finset.sum_ite_eq]
  split_ifs with hk
  · rfl
  · rw [homogeneousComponent_eq_zero k p (by simpa [Nat.lt_succ_iff] using hk), smul_zero]

/-- The degree-`k` homogeneous component of a Clifford polynomial. -/
def cliffordHomogeneousComponent {n : ℕ} (k : ℕ) :
    CliffordPolynomial n →ₗ[EuclideanCliffordAlgebra n] CliffordPolynomial n :=
  TensorProduct.AlgebraTensorModule.lTensor
    (EuclideanCliffordAlgebra n) (EuclideanCliffordAlgebra n)
    (homogeneousComponent k : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ)

@[simp]
theorem cliffordHomogeneousComponent_tmul {n : ℕ} (k : ℕ) (a : EuclideanCliffordAlgebra n)
    (p : MvPolynomial (Fin n) ℝ) :
    cliffordHomogeneousComponent k (CliffordPolynomial.tmul a p) =
      CliffordPolynomial.tmul a (homogeneousComponent k p) :=
  rfl

/-- The degree-`k` component lies in the degree-`k` piece. -/
theorem cliffordHomogeneousComponent_mem {n : ℕ} (k : ℕ) (f : CliffordPolynomial n) :
    cliffordHomogeneousComponent k f ∈ homogeneousCliffordSubmodule n k := by
  induction f using TensorProduct.inductionOn with
  | tmul a p =>
      exact CliffordPolynomial.tmul_mem_homogeneous a (homogeneousComponent_isHomogeneous k p)
  | add f g hf hg => rw [map_add]; exact Submodule.add_mem _ hf hg

/-- A Clifford polynomial is the sum of its homogeneous components up to any large enough
degree. -/
theorem exists_sum_cliffordHomogeneousComponent {n : ℕ} (f : CliffordPolynomial n) :
    ∃ N, ∀ D, N ≤ D →
      ∑ k ∈ Finset.range (D + 1), cliffordHomogeneousComponent k f = f := by
  induction f using TensorProduct.inductionOn with
  | tmul a p =>
      refine ⟨p.totalDegree, fun D hD => ?_⟩
      change ∑ k ∈ Finset.range (D + 1),
          cliffordHomogeneousComponent k (CliffordPolynomial.tmul a p) = CliffordPolynomial.tmul a p
      simp only [cliffordHomogeneousComponent_tmul]
      rw [← TensorProduct.tmul_sum]
      congr 1
      rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_succ hD), sum_homogeneousComponent,
        Finset.sum_eq_zero, add_zero]
      intro k hk
      exact homogeneousComponent_eq_zero k p (by simp at hk; omega)
  | add f g hf hg =>
      obtain ⟨N, hN⟩ := hf
      obtain ⟨M, hM⟩ := hg
      refine ⟨max N M, fun D hD => ?_⟩
      simp only [map_add, Finset.sum_add_distrib]
      rw [hN D (le_of_max_le_left hD), hM D (le_of_max_le_right hD)]

/-- **The Euler operator on components**: `(E f)_k = k f_k`. -/
theorem cliffordHomogeneousComponent_euler {n : ℕ} (k : ℕ) (f : CliffordPolynomial n) :
    cliffordHomogeneousComponent k (polynomialEuler f) = k • cliffordHomogeneousComponent k f := by
  induction f using TensorProduct.inductionOn with
  | tmul a p =>
      change cliffordHomogeneousComponent k (polynomialEuler (CliffordPolynomial.tmul a p)) =
        k • cliffordHomogeneousComponent k (CliffordPolynomial.tmul a p)
      rw [polynomialEuler_eq_sum]
      simp_rw [polynomialPartialDerivative_tmul, polynomialCoordinateMultiplication_tmul]
      let T : MvPolynomial (Fin n) ℝ →ₗ[ℝ] CliffordPolynomial n :=
        TensorProduct.mk ℝ (EuclideanCliffordAlgebra n) (MvPolynomial (Fin n) ℝ) a
      change cliffordHomogeneousComponent k (∑ i, T (X i * pderiv i p)) =
        k • cliffordHomogeneousComponent k (T p)
      rw [← map_sum]
      change T (homogeneousComponent k (∑ i, X i * pderiv i p)) = k • T (homogeneousComponent k p)
      rw [homogeneousComponent_sum_X_mul_pderiv, map_nsmul]
  | add f g hf hg =>
      rw [show polynomialEuler (f + g) = polynomialEuler f + polynomialEuler g from map_add _ _ _,
        map_add, map_add, hf, hg, smul_add]

/-- **A nonzero eigenvector of the Euler operator is homogeneous**, of degree its eigenvalue
([DSS92, II.1.12.1, p. 220], the first step of the proof of Proposition 4). -/
theorem exists_mem_homogeneous_of_polynomialEuler_eq_smul {n : ℕ} {f : CliffordPolynomial n}
    (hf : f ≠ 0) {c : ℝ} (hE : polynomialEuler f = c • f) :
    ∃ l : ℕ, (l : ℝ) = c ∧ f ∈ homogeneousCliffordSubmodule n l := by
  have hc : ∀ k : ℕ, (c - k) • cliffordHomogeneousComponent k f = 0 := by
    intro k
    have h := cliffordHomogeneousComponent_euler k f
    rw [hE, LinearMap.map_smul_of_tower, ← Nat.cast_smul_eq_nsmul ℝ] at h
    have hs : (c - k) • cliffordHomogeneousComponent k f =
        c • cliffordHomogeneousComponent k f - (k : ℝ) • cliffordHomogeneousComponent k f := by
      module
    rw [hs, h, sub_self]
  obtain ⟨N, hN⟩ := exists_sum_cliffordHomogeneousComponent f
  obtain ⟨l, hl⟩ : ∃ l, cliffordHomogeneousComponent l f ≠ 0 := by
    by_contra h
    push Not at h
    exact hf (by rw [← hN N le_rfl]; exact Finset.sum_eq_zero fun k _ => h k)
  have hcl : (l : ℝ) = c := (sub_eq_zero.mp ((smul_eq_zero.mp (hc l)).resolve_right hl)).symm
  have hzero : ∀ k, k ≠ l → cliffordHomogeneousComponent k f = 0 := by
    intro k hk
    refine (smul_eq_zero.mp (hc k)).resolve_left fun h => hk ?_
    have : (k : ℝ) = l := (sub_eq_zero.mp h).symm.trans hcl.symm
    exact_mod_cast this
  refine ⟨l, hcl, ?_⟩
  have hsum := hN (max N l) (le_max_left _ _)
  rw [Finset.sum_eq_single l (fun k _ hk => hzero k hk)
    (fun h => absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (le_max_right N l))) h)] at hsum
  rw [← hsum]
  exact cliffordHomogeneousComponent_mem l f

end CliffordAnalysis
