/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Distribution.PointSupportClasses
import DivisionByX.DimensionOne.HomogeneousUniqueness
import DivisionByX.DimensionOne.DeltaNullSolutions
import DivisionByX.Existence.MomentObstruction
import DivisionByX.Kernel.HomogeneousPoint
import DivisionByX.Kernel.PredicateClosure

/-!
# Existence of homogeneous solutions in one variable (Appendix A)

* `existsUnique_homogeneous_mem_divX_of_one`, `existsUnique_homogeneous_mem_divNormSq_of_one` —
  for `m = 1` and `T` continuous and homogeneous of degree `k`, `xS = T` has exactly one continuous
  solution homogeneous of degree `k − 1` whenever `k ≠ 0`, and `r²S = T` exactly one of degree
  `k − 2` whenever `k ≠ 0, 1`.
-/

@[expose] public section

namespace DivisionByX

open CliffordAnalysis ClassicalAnalysis Finset

/-- **`m = 1`: homogeneous `x⁻¹T` exists off `k = 0`**: for `T` continuous and homogeneous of
degree `k ≠ 0`, `xS = T` has exactly one continuous solution homogeneous of degree `k − 1`. The
obstruction of `exists_homogeneous_mem_divX_iff` sits in degree `|β| = −k`, but a null-solution of
`x` in one variable is some `δc`, with no coefficients of positive degree. -/
theorem existsUnique_homogeneous_mem_divX_of_one {k : ℂ} (hk : k ≠ 0) {T : CliffordDist 1}
    (hTc : IsContinuousD T) (hT : IsHomogeneousD k T) :
    ∃! S, S ∈ divX T ∧ IsContinuousD S ∧ IsHomogeneousD (k - 1) S := by
  obtain ⟨S₀, h₀, hc₀⟩ := exists_isContinuousD_mem_divX one_pos hTc
  rw [mem_divX] at h₀
  have hRx : vecMulD (eulerD S₀ - (k - 1) • S₀) = 0 := by
    rw [map_sub, map_smul, vecMulD_eulerD, h₀, hT]; module
  obtain ⟨s, c, hcs, hmono, hR⟩ :=
    (vecMulD_eq_zero_iff (hc₀.eulerD.sub (hc₀.smul _))).1 hRx
  obtain ⟨S, hS, hSc, hSh⟩ := (exists_homogeneous_mem_divX_iff one_pos h₀ hc₀ hT).2 fun β hβ => by
    rw [hR, momentD_pointD hcs, hmono.eq_zero_of_one fun h0 => hk ?_, smul_zero]
    rw [Fin.sum_univ_one, h0] at hβ
    push_cast at hβ
    linear_combination -hβ
  exact ⟨S, ⟨hS, hSc, hSh⟩, fun S' hS' =>
    (subsingleton_divX_isHomogeneousD_iff_of_one k).2 hk T hT hS' ⟨hS, hSc, hSh⟩⟩

/-- **`m = 1`: homogeneous `r⁻²T` exists off `k ∈ {0, 1}`**: for `T` continuous and homogeneous of
degree `k ≠ 0, 1`, `r²S = T` has exactly one continuous solution homogeneous of degree `k − 2`; a
null-solution of `r²` in one variable is `δc + ∂δc'`. -/
theorem existsUnique_homogeneous_mem_divNormSq_of_one {k : ℂ} (hk0 : k ≠ 0) (hk1 : k ≠ 1)
    {T : CliffordDist 1} (hTc : IsContinuousD T) (hT : IsHomogeneousD k T) :
    ∃! S, S ∈ divNormSq T ∧ IsContinuousD S ∧ IsHomogeneousD (k - 2) S := by
  obtain ⟨S₀, hc₀, h₀⟩ := exists_isContinuousD_normSqMulD_eq one_pos hTc
  have hRr : normSqMulD (eulerD S₀ - (k - 2) • S₀) = 0 := by
    rw [map_sub, map_smul, normSqMulD_eulerD, h₀, hT]; module
  obtain ⟨s, c, hcs, hharm, hR⟩ :=
    (normSqMulD_eq_zero_iff (hc₀.eulerD.sub (hc₀.smul _))).1 hRr
  obtain ⟨S, hS, hSc, hSh⟩ :=
    (exists_homogeneous_mem_divNormSq_iff one_pos h₀ hc₀ hT).2 fun β hβ => by
    rw [Fin.sum_univ_one] at hβ
    have hβ2 : 2 ≤ β 0 := by
      by_contra hlt
      interval_cases h : β 0
      · push_cast at hβ; exact hk1 (by linear_combination -hβ)
      · push_cast at hβ; exact hk0 (by linear_combination -hβ)
    rw [hR, momentD_pointD hcs, hharm.eq_zero_of_one hβ2, smul_zero]
  exact ⟨S, ⟨hS, hSc, hSh⟩, fun S' hS' =>
    subsingleton_divNormSq_of_one hk0 hk1 T hS' ⟨hS, hSc, hSh⟩⟩

end DivisionByX
