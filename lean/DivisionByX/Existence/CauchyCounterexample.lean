/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

import DivisionByX.Existence.MomentObstruction
import DivisionByX.Kernel.PredicateClosure
import DivisionByX.Powers.NullSolutions
import DivisionByX.Tempered.FamilyContinuity
public import CliffordAnalysis.Distribution.PointSupportClasses

/-!
# Counterexamples at the first exceptional degree

The moment test of `exists_homogeneous_mem_divX_iff` and `exists_homogeneous_mem_divNormSq_iff`
(`DivisionByX.Existence.MomentObstruction`) fails for `T = U_{1−m} = xT_{−m}` (a multiple of the
Cauchy kernel) and for `T = T_{2−m} = r²T_{−m}`:
with `S₀ = T_{−m}` the defect is `(E + m)T_{−m} = a_m δ`, whose moment of order `0` is `a_m ≠ 0`
(`momentD_zero_defect_ne_zero`). So `xS = U_{1−m}` has no continuous solution homogeneous of
degree `−m` (`not_exists_homogeneous_mem_divX_distU`, Example 5.8), and `r²S = r^{2−m}` none of
degree `−m` (`not_exists_homogeneous_mem_divNormSq_distT`).
A homogeneous `xⁿS = T` would give the homogeneous `x(xⁿ⁻¹S) = T`, so the Cauchy kernel has no
homogeneous `x⁻ⁿ` for any `n ≥ 1` (`not_exists_homogeneous_vecMulD_iterate_distU`), and `r^{2−m}`
no homogeneous `r^{−2n}` (`not_exists_homogeneous_normSqMulD_iterate_distT`); Proposition 6.3.
-/

@[expose] public section

namespace DivisionByX

open CliffordAnalysis ClassicalAnalysis

variable {m : ℕ}

private theorem momentD_zero_smul_deltaD (a : ℂ) : momentD (0 : Fin m → ℕ)
    (a • deltaD m) = a • 1 := by
  have h := momentD_rmulD_coordDerivPowD_deltaD (m := m) 0 0 (a • 1)
  simp only [coordDerivPowD_zero, one_apply_eq_self, ↓reduceIte] at h
  rw [← rmulD_smul_one_eq_smul, h]
  simp [momentCoeff]

/-- **The defect of `T_{−m}`** (`m ≥ 1`): `(E + m)T_{−m} = a_m δ` has moment `a_m ≠ 0` of
order `0`. -/
private theorem momentD_zero_defect_ne_zero (hm : 0 < m) :
    momentD (0 : Fin m → ℕ)
      (eulerD (distT m (-(m : ℂ))) - (-(m : ℂ)) • distT m (-(m : ℂ))) ≠ 0 := by
  rw [eulerD_distT_neg hm, add_sub_cancel_left, momentD_zero_smul_deltaD, ne_eq, smul_eq_zero,
    not_or]
  exact ⟨by exact_mod_cast (sphereArea_pos hm).ne', one_ne_zero⟩

/-- **No homogeneous solution at the first exceptional degree** (`m ≥ 1`): the Cauchy-kernel
distribution `U_{1−m}` (`= x T_{−m}`, `ωr^{1−m}`) is continuous and homogeneous of degree `1 − m`,
but `xS = U_{1−m}` has no continuous solution homogeneous of degree `−m`. The obstruction is
`(E + m)T_{−m} = a_m δ ≠ 0`: `T_{−m}` is the finite part of `r^{−m}`, not homogeneous. -/
theorem not_exists_homogeneous_mem_divX_distU (hm : 0 < m) :
    IsContinuousD (distU m (1 - m)) ∧ IsHomogeneousD (1 - m) (distU m (1 - m)) ∧
      ¬ ∃ S ∈ divX (distU m (1 - m)), IsContinuousD S ∧ IsHomogeneousD (-(m : ℂ)) S := by
  have hcont : IsContinuousD (distT m (-(m : ℂ))) := isContinuousD_distT hm _
  have hx : vecMulD (distT m (-(m : ℂ))) = distU m (1 - m) := by
    rw [vecMulD_distT]; congr 1; ring
  have hT : IsHomogeneousD (1 - m) (distU m (1 - m)) := by
    rw [IsHomogeneousD, ← hx, eulerD_vecMulD, eulerD_distT_neg hm, map_add, map_smul, map_smul,
      vecMulD_deltaD, smul_zero, add_zero]
    module
  refine ⟨hx ▸ hcont.vecMulD, hT, fun hS => ?_⟩
  have hν : (1 : ℂ) - m - 1 = -(m : ℂ) := by ring
  refine momentD_zero_defect_ne_zero hm ?_
  simpa only [hν] using
    (exists_homogeneous_mem_divX_iff hm hx hcont hT).1 (by simpa [hν] using hS) 0 (by simp)

/-- **`r^{2−m}` has no homogeneous `r⁻²`** (`m ≥ 1`): `T_{2−m} = r²T_{−m}` (the function
`r^{2−m}`) is continuous and homogeneous of degree `2 − m`, but `r²S = T_{2−m}` has no continuous
solution homogeneous of degree `−m`; again the obstruction is `(E + m)T_{−m} = a_m δ ≠ 0`. -/
theorem not_exists_homogeneous_mem_divNormSq_distT (hm : 0 < m) :
    IsContinuousD (distT m (2 - m)) ∧ IsHomogeneousD (2 - m) (distT m (2 - m)) ∧
      ¬ ∃ S ∈ divNormSq (distT m (2 - m)), IsContinuousD S ∧ IsHomogeneousD (-(m : ℂ)) S := by
  have hcont : IsContinuousD (distT m (-(m : ℂ))) := isContinuousD_distT hm _
  have hr : normSqMulD (distT m (-(m : ℂ))) = distT m (2 - m) := by
    rw [normSqMulD_distT]; congr 1; ring
  have hT : IsHomogeneousD (2 - m) (distT m (2 - m)) :=
    eulerD_distT fun l h => by
      have : (2 : ℂ) + 2 * l = 0 := by linear_combination h
      have : ((2 + 2 * l : ℕ) : ℂ) = 0 := by push_cast; exact this
      have := Nat.cast_eq_zero.1 this
      omega
  refine ⟨isContinuousD_distT hm _, hT, fun hS => ?_⟩
  have hν : (2 : ℂ) - m - 2 = -(m : ℂ) := by ring
  refine momentD_zero_defect_ne_zero hm ?_
  simpa only [hν] using
    (exists_homogeneous_mem_divNormSq_iff hm hr hcont hT).1 (by simpa [hν] using hS) 0 (by simp)

/-! ## The Cauchy kernel and `r^{2−m}` -/

/-- **The Cauchy kernel has no homogeneous `x⁻ⁿ`** (`m ≥ 1`, `n ≥ 1`): `xⁿS = U_{1−m}` has no
continuous solution homogeneous of degree `1 − m − n`. -/
theorem not_exists_homogeneous_vecMulD_iterate_distU (hm : 0 < m) (n : ℕ) (hn : 0 < n) :
    ¬ ∃ S, vecMulD^[n] S = distU m (1 - m) ∧ IsContinuousD S ∧
      IsHomogeneousD (1 - m - n) S := by
  rintro ⟨S, hS, hc, hh⟩
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  refine (not_exists_homogeneous_mem_divX_distU hm).2.2
    ⟨vecMulD^[n] S, ?_, IsContinuousD.vecMulD_iterate hc n, ?_⟩
  · rw [mem_divX, ← Function.iterate_succ_apply' vecMulD]; exact hS
  · have := hh.vecMulD_iterate n
    convert this using 1
    push_cast; ring

/-- **`r^{2−m}` has no homogeneous `r^{−2n}`** (`m ≥ 1`, `n ≥ 1`): `r^{2n}S = r^{2−m}` has no
continuous solution homogeneous of degree `2 − m − 2n`. -/
theorem not_exists_homogeneous_normSqMulD_iterate_distT (hm : 0 < m) (n : ℕ) (hn : 0 < n) :
    ¬ ∃ S, normSqMulD^[n] S = distT m (2 - m) ∧ IsContinuousD S ∧
      IsHomogeneousD (2 - m - 2 * n) S := by
  rintro ⟨S, hS, hc, hh⟩
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  refine (not_exists_homogeneous_mem_divNormSq_distT hm).2.2
    ⟨normSqMulD^[n] S, ?_, IsContinuousD.normSqMulD_iterate hc n, ?_⟩
  · rw [mem_divNormSq, ← Function.iterate_succ_apply' normSqMulD]; exact hS
  · have := hh.normSqMulD_iterate n
    convert this using 1
    push_cast; ring

end DivisionByX
