/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Distribution.PointSupportClasses
import DivisionByX.DimensionOne.HomogeneousUniqueness
import DivisionByX.Uniqueness.SymmetryConditions

/-!
# Theorem 5.9 in dimension one (Proposition A.3)

For `m = 1` every distribution is radial (there are no angular momenta `x_j∂_k − x_k∂_j`,
`j ≠ k`) and signum-radial (`Γ = 0` and `m − 1 = 0`), so the symmetry conditions of
Theorem 5.9 are void (`isRadialD_of_one`, `isSignumRadialD_of_one`) and its statements reduce to
plain uniqueness, which holds exactly for `k ≠ 0, 1` (`subsingleton_divNormSq_iff_of_one`; for `T`
homogeneous, `subsingleton_divNormSq_isHomogeneousD_iff_of_one` in
`DivisionByX.DimensionOne.HomogeneousUniqueness`). For `m = 1` these conditions
are weaker than [Bra24a, Definition 10] (even, respectively odd, `T`), so nothing here is a
statement about [Bra24a, §6 (i), (iv), (v)]. For `m = 1`:

* `zero_deltaD_mem_divX_isSignumRadialD_of_one` — Theorem 5.9 (i) fails: `0` and `δ`;
* `subsingleton_divNormSq_isRadialD_iff_of_one` — Theorem 5.9 (iv) holds exactly for `k ≠ 0, 1`;
  the condition `k ≠ −m + 2 = 1` misses `k = 0`;
* `subsingleton_divNormSq_isSignumRadialD_iff_of_one` — Theorem 5.9 (v) holds exactly for
  `k ≠ 0, 1`; the condition `k ≠ −m + 1 = 0` misses `k = 1`.
-/

@[expose] public section

namespace DivisionByX

open CliffordAnalysis ClassicalAnalysis

private theorem isRadialD_of_one (T : CliffordDist 1) : IsRadialD T := fun j k => by
  rw [Subsingleton.elim k j, angMomD]
  simp

private theorem isSignumRadialD_of_one (T : CliffordDist 1) : IsSignumRadialD T := by
  have h : (Finset.univ.filter fun p : Fin 1 × Fin 1 => p.1 < p.2) = ∅ :=
    Finset.filter_false_of_mem fun p _ => by simp [Subsingleton.elim p.1 p.2]
  simp [IsSignumRadialD, gammaD, h]

/-- **Theorem 5.9 (i) fails for `m = 1`**: `[x⁻¹0]` has the two continuous signum-radial
members `0` and `δ`. -/
theorem zero_deltaD_mem_divX_isSignumRadialD_of_one :
    ({0, deltaD 1} : Set (CliffordDist 1)) ⊆
        {S ∈ divX 0 | IsContinuousD S ∧ IsSignumRadialD S} ∧ deltaD 1 ≠ 0 := by
  refine ⟨?_, deltaD_ne_zero⟩
  rintro S (rfl | rfl)
  · exact ⟨by simp [mem_divX], isContinuousD_zero, isSignumRadialD_of_one _⟩
  · exact ⟨vecMulD_deltaD, isContinuousD_deltaD, isSignumRadialD_of_one _⟩

/-- Plain uniqueness for `m = 1`, with `k ∈ {0, 1}` refuted at `T = 0` by `∂δ` and `δ`. -/
private theorem subsingleton_divNormSq_iff_of_one (P : CliffordDist 1 → Prop) (hP : ∀ T, P T)
    (k : ℂ) :
    (∀ T : CliffordDist 1, {S ∈ divNormSq T | IsContinuousD S ∧ P S ∧
      IsHomogeneousD (k - 2) S}.Subsingleton) ↔ k ≠ 0 ∧ k ≠ 1 := by
  constructor
  · intro h
    refine ⟨fun hk => ?_, fun hk => ?_⟩
    · exact not_subsingleton_divNormSq_zero_diracDeltaPow_one one_pos (hP _) (hP _)
        (by rw [hk]; norm_num) (h 0)
    · exact not_subsingleton_divNormSq_zero_deltaD (hP _) (hP _) (by rw [hk]; norm_num) (h 0)
  · rintro ⟨hk0, hk1⟩ T S₁ ⟨h₁, hc₁, -, hh₁⟩ S₂ ⟨h₂, hc₂, -, hh₂⟩
    exact subsingleton_divNormSq_of_one hk0 hk1 T ⟨h₁, hc₁, hh₁⟩ ⟨h₂, hc₂, hh₂⟩

/-- **Theorem 5.9 (iv) for `m = 1`**: exactly for `k ≠ 0, 1`; the condition `k ≠ −m + 2` misses
`k = 0`. -/
theorem subsingleton_divNormSq_isRadialD_iff_of_one (k : ℂ) :
    (∀ T : CliffordDist 1, {S ∈ divNormSq T | IsContinuousD S ∧ IsRadialD S ∧
      IsHomogeneousD (k - 2) S}.Subsingleton) ↔ k ≠ 0 ∧ k ≠ 1 :=
  subsingleton_divNormSq_iff_of_one _ isRadialD_of_one k

/-- **Theorem 5.9 (v) for `m = 1`**: exactly for `k ≠ 0, 1`; the condition `k ≠ −m + 1` misses
`k = 1`. -/
theorem subsingleton_divNormSq_isSignumRadialD_iff_of_one (k : ℂ) :
    (∀ T : CliffordDist 1, {S ∈ divNormSq T | IsContinuousD S ∧ IsSignumRadialD S ∧
      IsHomogeneousD (k - 2) S}.Subsingleton) ↔ k ≠ 0 ∧ k ≠ 1 :=
  subsingleton_divNormSq_iff_of_one _ isSignumRadialD_of_one k

end DivisionByX
