/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

import DivisionByX.Kernel.HomogeneousPoint
import DivisionByX.Kernel.PointMultiplication
public import CliffordAnalysis.Distribution.DeltaMultiplication
public import CliffordAnalysis.Distribution.PointSupportClasses

/-!
# The null-solutions of `x` of degree `−m − 1`

* `vecMulD_eq_zero_and_eulerD_degree_one_iff` — the continuous null-solutions of `x` homogeneous
  of degree `−m − 1` are the `∑ₖ ∂ₖδ cₖ` with `∑ₖ eₖcₖ = 0`.
-/

@[expose] public section

namespace DivisionByX

open CliffordAnalysis

variable {m : ℕ}

private theorem single_one_injective : Function.Injective fun k : Fin m =>
    (Pi.single k 1 : Fin m → ℕ) :=
  Pi.single_left_injective one_ne_zero

/-- `∇^{εₖ} = ∂ₖ`. -/
theorem coordDerivPowD_single (k : Fin m) :
    coordDerivPowD (Pi.single k 1) = (coordDerivD k : Module.End ℂ (CliffordDist m)) := by
  rw [coordDerivPowD, List.prod_map_eq_pow_single k]
  · rw [List.count_eq_one_of_mem (List.nodup_finRange m) (List.mem_finRange k)]
    simp
  · intro j hj _
    simp [hj]

/-- The coefficients `∑ₖ ξₖcₖ` of a linear polynomial. -/
private noncomputable def linCoeff (c : Fin m → ComplexClifford m) :
    (Fin m → ℕ) → ComplexClifford m :=
  fun β => ∑ k, if β = Pi.single k 1 then c k else 0

/-- The multi-indices of degree one. -/
private noncomputable def degOne (m : ℕ) : Finset (Fin m → ℕ) :=
  Finset.univ.image fun k : Fin m => (Pi.single k 1 : Fin m → ℕ)

private theorem linCoeff_single (c : Fin m → ComplexClifford m) (k : Fin m) :
    linCoeff c (Pi.single k 1) = c k := by
  simp only [linCoeff, (single_one_injective (m := m)).eq_iff]
  simp

private theorem linCoeff_eq_zero (c : Fin m → ComplexClifford m) (β : Fin m → ℕ)
    (hβ : β ∉ degOne m) :
    linCoeff c β = 0 :=
  Finset.sum_eq_zero fun k _ => ite_eq_right fun h =>
    hβ (Finset.mem_image.2 ⟨k, Finset.mem_univ _, h.symm⟩)

private theorem pointD_linCoeff (c : Fin m → ComplexClifford m) :
    pointD (degOne m) (linCoeff c) = ∑ k, rmulD (c k) (coordDerivD k (deltaD m)) := by
  rw [pointD, degOne, Finset.sum_image fun a _ b _ h => single_one_injective h]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [linCoeff_single, coordDerivPowD_single]

/-- A multi-index of degree one is some `εₖ`. -/
private theorem exists_eq_single_of_sum_eq_one {γ : Fin m → ℕ} (h : ∑ j, γ j = 1) :
    ∃ k, γ = Pi.single k 1 := by
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h.symm ▸ one_ne_zero :
    ∑ j, γ j ≠ 0)
  have hsplit := Finset.add_sum_erase Finset.univ γ (Finset.mem_univ k)
  rw [h] at hsplit
  have hk1 : γ k = 1 := by omega
  have hrest : ∑ j ∈ Finset.univ.erase k, γ j = 0 := by omega
  refine ⟨k, funext fun j => ?_⟩
  by_cases hj : j = k
  · subst hj; simp [hk1]
  · rw [Pi.single_apply, ite_eq_right hj]
    exact (Finset.sum_eq_zero_iff.1 hrest) j (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)

/-- **The null-solutions of `x` of degree `−m − 1`**: a continuous `S` solves `xS = 0` and is
homogeneous of degree `−m − 1` if and only if `S = ∑ₖ ∂ₖδ cₖ` with `∑ₖ eₖcₖ = 0`. -/
theorem vecMulD_eq_zero_and_eulerD_degree_one_iff {S : CliffordDist m} (hS : IsContinuousD S) :
    (vecMulD S = 0 ∧ eulerD S = (-(m : ℂ) - 1) • S) ↔
      ∃ c : Fin m → ComplexClifford m, ∑ k, cliffordE k * c k = 0 ∧
        S = ∑ k, rmulD (c k) (coordDerivD k (deltaD m)) := by
  rw [vecMulD_eq_zero_and_eulerD_iff hS]
  constructor
  · rintro ⟨s, c, hc, hmono, hdeg, rfl⟩
    have hsupp : ∀ γ, c γ ≠ 0 → ∃ k, γ = Pi.single k 1 := fun γ hγ => by
      have h1 := hdeg γ hγ
      have h2 : ((∑ j, γ j : ℕ) : ℂ) = 1 := by push_cast; linear_combination h1
      exact exists_eq_single_of_sum_eq_one (by exact_mod_cast h2)
    refine ⟨fun k => c (Pi.single k 1), ?_, ?_⟩
    · have := hmono 0
      simpa using this
    · rw [← pointD_linCoeff]
      refine pointD_congr hc (linCoeff_eq_zero _) fun γ => ?_
      by_cases hmem : γ ∈ degOne m
      · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hmem
        rw [linCoeff_single]
      · rw [linCoeff_eq_zero _ _ hmem]
        by_contra hγ
        obtain ⟨k, rfl⟩ := hsupp γ hγ
        exact hmem (Finset.mem_image.2 ⟨k, Finset.mem_univ _, rfl⟩)
  · rintro ⟨c, hsum, rfl⟩
    refine ⟨degOne m, linCoeff c, linCoeff_eq_zero c, fun γ => ?_, fun β hβ => ?_,
      (pointD_linCoeff c).symm⟩
    · by_cases hγ : γ = 0
      · subst hγ
        simpa [linCoeff_single] using hsum
      · refine Finset.sum_eq_zero fun j _ => ?_
        rw [linCoeff_eq_zero, mul_zero, smul_zero]
        rintro hmem
        obtain ⟨k, -, hk⟩ := Finset.mem_image.1 hmem
        have hs := congrArg (fun β : Fin m → ℕ => ∑ i, β i) hk
        simp only [Finset.sum_pi_single', Finset.mem_univ, ite_true, Pi.add_apply,
          Finset.sum_add_distrib] at hs
        apply hγ
        funext i
        have := (Finset.sum_eq_zero_iff.1 (by omega : ∑ i, γ i = 0)) i (Finset.mem_univ i)
        simpa using this
    · by_cases hmem : β ∈ degOne m
      · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hmem
        have h1 : ((∑ x, (Pi.single k 1 : Fin m → ℕ) x : ℕ) : ℂ) = 1 := by
          simp [Finset.sum_pi_single']
        push_cast at h1
        rw [h1]
      · exact absurd (linCoeff_eq_zero c β hmem) hβ

end DivisionByX
