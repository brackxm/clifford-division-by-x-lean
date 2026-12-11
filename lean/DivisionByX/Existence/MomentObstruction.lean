/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Distribution.DivisionProblems
import DivisionByX.Powers.PowerMomentObstruction
import DivisionByX.Powers.NullSolutions
import DivisionByX.Uniqueness.HomogeneousSolutions

/-!
# Homogeneous solutions: existence and the obstruction (Propositions 5.5, 5.6), and Theorem 5.4

The case `n = 1` of Proposition 6.3 (`exists_homogeneous_vecMulD_iterate_iff`,
`exists_homogeneous_normSqMulD_iterate_iff` in `DivisionByX.Powers.PowerMomentObstruction`):

* `exists_homogeneous_mem_divX_iff` — with `S₀` a continuous solution of `xS = T`, `T` homogeneous
  of degree `k`, a continuous homogeneous solution of degree `k − 1` exists iff the moments of
  `R = (E − (k − 1))S₀` vanish in the degrees with `−m − |β| = k − 1`; the same for `r²`
  (`exists_homogeneous_mem_divNormSq_iff`);
* `existsUnique_homogeneous_mem_divX`, `existsUnique_homogeneous_mem_divNormSq` — off the
  exceptional degrees there are no such `β`, so with Theorems 5.3–5.4 there is exactly one
  continuous homogeneous solution (`existsUnique_homogeneous_vecMulD_iterate`,
  `existsUnique_homogeneous_normSqMulD_iterate` with `n = 1`);
* `subsingleton_divNormSq_isHomogeneousD_iff` — Theorem 5.4, with the witnesses `Wʲδ`.
-/

@[expose] public section

namespace DivisionByX

open CliffordAnalysis ClassicalAnalysis Finset

variable {m : ℕ}

/-- **Proposition 5.6, `x`** (`m ≥ 1`): with `S₀` a continuous solution of `xS = T`, `T`
homogeneous of degree `k`, a continuous solution homogeneous of degree `k − 1` exists iff the
moments of `(E − (k − 1))S₀` vanish in the degrees `−m − |β| = k − 1`; Proposition 6.3 with
`n = 1`. -/
theorem exists_homogeneous_mem_divX_iff (hm : 0 < m) {k : ℂ} {T S₀ : CliffordDist m}
    (h₀ : vecMulD S₀ = T) (hc₀ : IsContinuousD S₀) (hT : IsHomogeneousD k T) :
    (∃ S ∈ divX T, IsContinuousD S ∧ IsHomogeneousD (k - 1) S) ↔
      ∀ β : Fin m → ℕ, -(m : ℂ) - ∑ j, (β j : ℂ) = k - 1 →
        momentD β (eulerD S₀ - (k - 1) • S₀) = 0 := by
  have h := exists_homogeneous_vecMulD_iterate_iff hm 1 (T := T) h₀ hc₀ hT
  simp only [Nat.cast_one] at h
  rw [← h]
  exact ⟨fun ⟨S, hS, hc, hh⟩ => ⟨S, hS, hc, hh⟩, fun ⟨S, hS, hc, hh⟩ => ⟨S, hS, hc, hh⟩⟩

/-- **Proposition 5.6, `r²`** (`m ≥ 1`): Proposition 6.3 with `n = 1`. -/
theorem exists_homogeneous_mem_divNormSq_iff (hm : 0 < m) {k : ℂ} {T S₀ : CliffordDist m}
    (h₀ : normSqMulD S₀ = T) (hc₀ : IsContinuousD S₀) (hT : IsHomogeneousD k T) :
    (∃ S ∈ divNormSq T, IsContinuousD S ∧ IsHomogeneousD (k - 2) S) ↔
      ∀ β : Fin m → ℕ, -(m : ℂ) - ∑ j, (β j : ℂ) = k - 2 →
        momentD β (eulerD S₀ - (k - 2) • S₀) = 0 := by
  have h := exists_homogeneous_normSqMulD_iterate_iff hm 1 (T := T) h₀ hc₀ hT
  simp only [Nat.cast_one, mul_one] at h
  rw [← h]
  exact ⟨fun ⟨S, hS, hc, hh⟩ => ⟨S, hS, hc, hh⟩, fun ⟨S, hS, hc, hh⟩ => ⟨S, hS, hc, hh⟩⟩

/-- **Exactly one homogeneous solution of `xS = T`** (`m ≥ 1`, `T` continuous and homogeneous of
degree `k ∉ {1 − m, −m, …}`): `existsUnique_homogeneous_vecMulD_iterate` with `n = 1`. -/
theorem existsUnique_homogeneous_mem_divX (hm : 0 < m) {k : ℂ} (hk : ∀ j : ℕ, k ≠ 1 - m - j)
    {T : CliffordDist m} (hTc : IsContinuousD T) (hT : IsHomogeneousD k T) :
    ∃! S, S ∈ divX T ∧ IsContinuousD S ∧ IsHomogeneousD (k - 1) S := by
  simpa [mem_divX] using existsUnique_homogeneous_vecMulD_iterate hm 1 (by simpa using hk) hTc hT

/-- **Exactly one homogeneous solution of `r²S = T`** (`m ≥ 1`, `T` continuous and homogeneous of
degree `k ∉ {2 − m, 1 − m, …}`): `existsUnique_homogeneous_normSqMulD_iterate` with
`n = 1`. -/
theorem existsUnique_homogeneous_mem_divNormSq (hm : 0 < m) {k : ℂ}
    (hk : ∀ j : ℕ, k ≠ 2 - m - j) {T : CliffordDist m} (hTc : IsContinuousD T)
    (hT : IsHomogeneousD k T) :
    ∃! S, S ∈ divNormSq T ∧ IsContinuousD S ∧ IsHomogeneousD (k - 2) S := by
  simpa [mem_divNormSq] using
    existsUnique_homogeneous_normSqMulD_iterate hm 1 (by simpa using hk) hTc hT

/-! ## Theorem 5.4 -/

/-- **Uniqueness of `r⁻²` among the homogeneous solutions, exactly** (Theorem 5.4, `m ≥ 2`):
`[r⁻²T]` has at most one continuous member homogeneous of degree `k − 2` for every `T` homogeneous
of degree `k` iff `k ∉ {2 − m, 1 − m, −m, …}`; at `k = 2 − m − j` the class `[r⁻²0]` holds `0` and
`Wʲδ ≠ 0` (`iterate_fueterStepD_pow_deltaD_eq_zero_and_ne_zero`). This corrects [Bra18, Remark 3],
[Bra24a, §6 (iii)], [Bra24c, §15 (iii)] and [Bra25, §6 (iii)], which exclude only
`k = −m + 1, −m + 2`. -/
theorem subsingleton_divNormSq_isHomogeneousD_iff (hm : 2 ≤ m) (k : ℂ) :
    (∀ T : CliffordDist m, IsHomogeneousD k T →
      {S ∈ divNormSq T | IsContinuousD S ∧ IsHomogeneousD (k - 2) S}.Subsingleton) ↔
      ∀ j : ℕ, k ≠ 2 - m - j := by
  refine ⟨fun h j hk => ?_, fun hk T _ => subsingleton_divNormSq_isHomogeneousD hk T⟩
  obtain ⟨-, hr, hc, hh, hne⟩ := iterate_fueterStepD_pow_deltaD_eq_zero_and_ne_zero hm 1 j one_pos
  refine hne (h 0 (by simp [IsHomogeneousD]) ⟨hr, hc, ?_⟩
    ⟨by simp [mem_divNormSq], isContinuousD_zero, by simp [IsHomogeneousD]⟩)
  rw [hk, show (2 : ℂ) - m - j - 2 = -(m : ℂ) - j by ring]
  exact hh

end DivisionByX
