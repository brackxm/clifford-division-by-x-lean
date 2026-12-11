/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Distribution.PointSupportClasses
import CliffordAnalysis.Distribution.DivisionProblems

/-!
# The uniqueness statements with a symmetry condition (Theorem 5.9)

* `not_subsingleton_divNormSq_zero_deltaD`, `not_subsingleton_divNormSq_zero_diracDeltaPow_one` —
  the witnesses: `[r⁻²0]` holds `0` and `δ` at degree `−m`, `0` and `∂δ` at degree `−m − 1`;
* `subsingleton_divNormSq_isRadialD_iff`, `subsingleton_divNormSq_isSignumRadialD_iff` —
  Theorem 5.9 (iv), (v): [Bra24a, §6 (iv), (v)] as equivalences (part (i) is the library's
  `subsingleton_divX_isSignumRadialD`);

What the symmetry conditions remove, Theorem 5.9 at `T = 0`:

* `eq_zero_of_vecMulD_eq_zero_of_isSignumRadialD` — `x` has no continuous signum-radial
  null-solution but `0` (`m ≥ 2`);
* `eq_zero_of_normSqMulD_eq_zero_of_isRadialD`, `eq_zero_of_normSqMulD_eq_zero_of_isSignumRadialD` —
  radial (signum-radial) homogeneous null-solutions of `r²` have degree `−m` (`−m − 1`) (`m ≥ 2`);
* `eq_zero_of_vecMulD_eq_zero_of_isRadialD` — so do those of `x`, of degree `−m` (`m ≥ 2`).
-/

@[expose] public section

namespace DivisionByX

open CliffordAnalysis

variable {m : ℕ}

/-- **`[r⁻²0]` holds `0` and `δ` at degree `−m`**: for every property `P` of both, the continuous
`P`-members of `[r⁻²0]` homogeneous of degree `−m` are not a subsingleton. -/
theorem not_subsingleton_divNormSq_zero_deltaD {P : CliffordDist m → Prop} (hP0 : P 0)
    (hP : P (deltaD m)) {μ : ℂ} (hμ : μ = -(m : ℂ)) :
    ¬ {S ∈ divNormSq (0 : CliffordDist m) | IsContinuousD S ∧ P S ∧
      IsHomogeneousD μ S}.Subsingleton := fun h =>
  deltaD_ne_zero (h
    ⟨normSqMulD_eq_zero_of_vecMulD_eq_zero vecMulD_deltaD, isContinuousD_deltaD, hP,
      by rw [IsHomogeneousD, eulerD_deltaD, hμ]⟩
    ⟨by simp [mem_divNormSq], isContinuousD_zero, hP0, by simp [IsHomogeneousD]⟩)

/-- **`[r⁻²0]` holds `0` and `∂δ` at degree `−m − 1`** (`m ≥ 1`), as
`not_subsingleton_divNormSq_zero_deltaD`. -/
theorem not_subsingleton_divNormSq_zero_diracDeltaPow_one (hm : 0 < m)
    {P : CliffordDist m → Prop} (hP0 : P 0) (hP : P (diracDeltaPow m 1)) {μ : ℂ}
    (hμ : μ = -(m : ℂ) - 1) :
    ¬ {S ∈ divNormSq (0 : CliffordDist m) | IsContinuousD S ∧ P S ∧
      IsHomogeneousD μ S}.Subsingleton := fun h =>
  diracDeltaPow_one_ne_zero hm (h
    ⟨normSqMulD_diracDeltaPow_one, isContinuousD_diracDeltaPow 1, hP,
      by rw [IsHomogeneousD, eulerD_diracDeltaPow, hμ, Nat.cast_one, neg_add']⟩
    ⟨by simp [mem_divNormSq], isContinuousD_zero, hP0, by simp [IsHomogeneousD]⟩)

/-- **[Bra24a, §6 (iv)], exactly** (`m ≥ 2`): `[r⁻²T]` has at most one continuous radial member
homogeneous of degree `k − 2`, for every `T`, iff `k ≠ −m + 2`; at `k = −m + 2`, `0` and `δ`. -/
theorem subsingleton_divNormSq_isRadialD_iff (hm : 2 ≤ m) (k : ℂ) :
    (∀ T : CliffordDist m, {S ∈ divNormSq T | IsContinuousD S ∧ IsRadialD S ∧
      IsHomogeneousD (k - 2) S}.Subsingleton) ↔ k ≠ -(m : ℂ) + 2 := by
  refine ⟨fun h hk => ?_, fun hk T => subsingleton_divNormSq_isRadialD hm hk T⟩
  have hr : IsRadialD (deltaD m) := by simpa using isRadialD_lapD_iterate_deltaD (m := m) 0
  exact not_subsingleton_divNormSq_zero_deltaD (by simp [IsRadialD]) hr (by rw [hk]; ring) (h 0)

/-- **[Bra24a, §6 (v)], exactly** (`m ≥ 2`): `[r⁻²T]` has at most one continuous signum-radial
member homogeneous of degree `k − 2`, for every `T`, iff `k ≠ −m + 1`; at `k = −m + 1`, `0` and
`∂δ`. -/
theorem subsingleton_divNormSq_isSignumRadialD_iff (hm : 2 ≤ m) (k : ℂ) :
    (∀ T : CliffordDist m, {S ∈ divNormSq T | IsContinuousD S ∧ IsSignumRadialD S ∧
      IsHomogeneousD (k - 2) S}.Subsingleton) ↔ k ≠ -(m : ℂ) + 1 := by
  refine ⟨fun h hk => ?_, fun hk T => subsingleton_divNormSq_isSignumRadialD hm hk T⟩
  exact not_subsingleton_divNormSq_zero_diracDeltaPow_one (by omega) (by simp [IsSignumRadialD])
    isSignumRadialD_diracDeltaPow_one (by rw [hk]; ring) (h 0)

/-- **`x` has no continuous signum-radial null-solution but `0`** (`m ≥ 2`): Theorem 5.9 (i) at
`T = 0`. -/
theorem eq_zero_of_vecMulD_eq_zero_of_isSignumRadialD (hm : 2 ≤ m) {S : CliffordDist m}
    (hS : IsContinuousD S) (hx : vecMulD S = 0) (hsr : IsSignumRadialD S) : S = 0 :=
  subsingleton_divX_isSignumRadialD hm 0 ⟨hx, hS, hsr⟩
    ⟨map_zero _, isContinuousD_zero, by simp [IsSignumRadialD]⟩

/-- **Radial homogeneous null-solutions of `r²` have degree `−m`** (`m ≥ 2`): Theorem 5.9 (iv)
at `T = 0`. -/
theorem eq_zero_of_normSqMulD_eq_zero_of_isRadialD (hm : 2 ≤ m) {S : CliffordDist m} {μ : ℂ}
    (hμ : μ ≠ -(m : ℂ)) (hS : IsContinuousD S) (hr : normSqMulD S = 0) (hrad : IsRadialD S)
    (hh : IsHomogeneousD μ S) : S = 0 := by
  have hk : μ + 2 ≠ -(m : ℂ) + 2 := fun h => hμ (by linear_combination h)
  have h := (subsingleton_divNormSq_isRadialD_iff hm (μ + 2)).2 hk 0
  rw [add_sub_cancel_right] at h
  exact h ⟨hr, hS, hrad, hh⟩ ⟨map_zero _, isContinuousD_zero,
    fun j k => map_zero _, by simp [IsHomogeneousD]⟩

/-- **Signum-radial homogeneous null-solutions of `r²` have degree `−m − 1`** (`m ≥ 2`):
Theorem 5.9 (v) at `T = 0`. -/
theorem eq_zero_of_normSqMulD_eq_zero_of_isSignumRadialD (hm : 2 ≤ m) {S : CliffordDist m}
    {μ : ℂ} (hμ : μ ≠ -(m : ℂ) - 1) (hS : IsContinuousD S) (hr : normSqMulD S = 0)
    (hsr : IsSignumRadialD S) (hh : IsHomogeneousD μ S) : S = 0 := by
  have hk : μ + 2 ≠ -(m : ℂ) + 1 := fun h => hμ (by linear_combination h)
  have h := (subsingleton_divNormSq_isSignumRadialD_iff hm (μ + 2)).2 hk 0
  rw [add_sub_cancel_right] at h
  exact h ⟨hr, hS, hsr, hh⟩ ⟨map_zero _, isContinuousD_zero, by simp [IsSignumRadialD],
    by simp [IsHomogeneousD]⟩

/-- **A radial homogeneous null-solution of `x` has degree `−m`** (`m ≥ 2`): it is a null-solution
of `r² = −x²`, and Theorem 5.9 (iv) at `T = 0` applies. -/
theorem eq_zero_of_vecMulD_eq_zero_of_isRadialD (hm : 2 ≤ m) {S : CliffordDist m} {μ : ℂ}
    (hμ : μ ≠ -(m : ℂ)) (hS : IsContinuousD S) (hx : vecMulD S = 0) (hrad : IsRadialD S)
    (hh : IsHomogeneousD μ S) : S = 0 :=
  eq_zero_of_normSqMulD_eq_zero_of_isRadialD hm hμ hS
    (normSqMulD_eq_zero_of_vecMulD_eq_zero hx) hrad hh

end DivisionByX
