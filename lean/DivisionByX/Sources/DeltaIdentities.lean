/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Distribution.PointSupportClasses
import CliffordAnalysis.Distribution.RadialDerivativeDeltaAgreement
import DivisionByX.Powers.PowerSymmetryConditions

/-!
# `r⁻⁴δ` and the delta identities of [Bra24a, §12.5], [Bra25, §11.5]

The sources compute `r⁻⁴δ = (1/8m(m + 2))∂⁴δ` and, from it, `ωᵢωⱼ r⁻²δ = xᵢxⱼ r⁻⁴δ`. Read on the
class of all solutions of `r⁴S = δ`, these values are those of its radial member:

* `normSqMulD_lapD_lapD_deltaD` — `r²Δ²δ = 4(m + 2)Δδ`, so `r⁴Δ²δ = 8m(m + 2)δ`;
* `coordMulD_coordMulD_lapD_lapD_deltaD` — `xᵢxⱼΔ²δ = 8∂ᵢ∂ⱼδ + 4[i = j]Δδ`;
* `radial_mem_normSqMulD_sq_deltaD` — `R = (1/8m(m + 2))Δ²δ` (`= (1/8m(m + 2))∂⁴δ`) is a continuous
  radial solution of `r⁴S = δ`, homogeneous of degree `−m − 4`, the only one (Theorem 6.2 (3)),
  and `xᵢxⱼR = (1/m(m + 2))∂ᵢ∂ⱼδ + [i = j](1/2m(m + 2))Δδ`, the identities of the sources.
-/

@[expose] public section

namespace DivisionByX

open CliffordAnalysis

variable {m : ℕ}

/-- `xⱼΔδ = −2∂ⱼδ`. -/
private theorem coordMulD_lapD_deltaD (j : Fin m) :
    coordMulD j (lapD (deltaD m)) = -((2 : ℂ) • coordDerivD j (deltaD m)) := by
  have h := lapD_coordMulD j (deltaD m)
  rw [coordMulD_deltaD, map_zero, eq_comm, add_eq_zero_iff_eq_neg] at h
  exact h

/-- `xⱼΔ²δ = −4∂ⱼΔδ`. -/
private theorem coordMulD_lapD_lapD_deltaD (j : Fin m) :
    coordMulD j (lapD (lapD (deltaD m))) = -((4 : ℂ) • coordDerivD j (lapD (deltaD m))) := by
  have h := lapD_coordMulD j (lapD (deltaD m))
  rw [coordMulD_lapD_deltaD, map_neg, map_smul, lapD_coordDerivD] at h
  linear_combination (norm := module) -h

/-- **`xᵢxⱼΔ²δ = 8∂ᵢ∂ⱼδ + 4[i = j]Δδ`**. -/
private theorem coordMulD_coordMulD_lapD_lapD_deltaD (i j : Fin m) :
    coordMulD i (coordMulD j (lapD (lapD (deltaD m)))) =
      (8 : ℂ) • coordDerivD i (coordDerivD j (deltaD m)) +
        if i = j then (4 : ℂ) • lapD (deltaD m) else 0 := by
  rw [coordMulD_lapD_lapD_deltaD, map_neg, map_smul, coordMulD_coordDerivD,
    coordMulD_lapD_deltaD, map_neg, map_smul, coordDerivD_comm j i]
  split_ifs <;> module

/-- **`r²Δ²δ = 4(m + 2)Δδ`**. -/
private theorem normSqMulD_lapD_lapD_deltaD :
    normSqMulD (lapD (lapD (deltaD m))) = (4 * ((m : ℂ) + 2)) • lapD (deltaD m) := by
  have h := lapD_normSqMulD (lapD (deltaD m))
  have hE : eulerD (lapD (deltaD m)) = -((m : ℂ) + 2) • lapD (deltaD m) := by
    simpa using eulerD_lapD_iterate_deltaD (m := m) 1
  rw [normSqMulD_lapD_deltaD, map_smul, hE] at h
  linear_combination (norm := module) -h

/-- **The radial `r⁻⁴δ` and the identities of [Bra24a, §12.5], [Bra25, §11.5]** (`m ≥ 2`):
`R = (1/8m(m + 2))Δ²δ` is a continuous radial solution of `r⁴S = δ` homogeneous of degree
`−m − 4`, it is the only one, and `xᵢxⱼR = (1/m(m + 2))∂ᵢ∂ⱼδ + [i = j](1/2m(m + 2))Δδ`. -/
theorem radial_mem_normSqMulD_sq_deltaD (hm : 2 ≤ m) :
    let R := (1 / (8 * (m : ℂ) * (m + 2))) • lapD (lapD (deltaD m))
    normSqMulD^[2] R = deltaD m ∧ IsContinuousD R ∧ IsRadialD R ∧
      IsHomogeneousD (-(m : ℂ) - 4) R ∧
      (∀ S, normSqMulD^[2] S = deltaD m → IsContinuousD S → IsRadialD S →
        IsHomogeneousD (-(m : ℂ) - 4) S → S = R) ∧
      ∀ i j : Fin m, coordMulD i (coordMulD j R) =
        (1 / ((m : ℂ) * (m + 2))) • coordDerivD i (coordDerivD j (deltaD m)) +
          if i = j then (1 / (2 * (m : ℂ) * (m + 2))) • lapD (deltaD m) else 0 := by
  intro R
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hm2 : (m : ℂ) + 2 ≠ 0 := by exact_mod_cast (show m + 2 ≠ 0 by omega)
  have hr : normSqMulD^[2] R = deltaD m := by
    simp only [R, Function.iterate_succ_apply', Function.iterate_zero_apply, map_smul,
      normSqMulD_lapD_lapD_deltaD, normSqMulD_lapD_deltaD, smul_smul]
    rw [show 1 / (8 * (m : ℂ) * (m + 2)) * (4 * ((m : ℂ) + 2)) * (2 * m) = 1 by field_simp; ring,
      one_smul]
  have hc : IsContinuousD R := (isContinuousD_deltaD.lapD.lapD).smul _
  have hrad : IsRadialD R := fun a b => by
    have h := isRadialD_lapD_iterate_deltaD (m := m) 2 a b
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply] at h
    rw [map_smul, h, smul_zero]
  have hh : IsHomogeneousD (-(m : ℂ) - 4) R := by
    have h := eulerD_lapD_iterate_deltaD (m := m) 2
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply] at h
    rw [IsHomogeneousD, map_smul, h, smul_comm]
    congr 1; push_cast; ring
  refine ⟨hr, hc, hrad, hh, fun S hS hSc hSr hSh => ?_, fun i j => ?_⟩
  · refine subsingleton_normSqMulD_iterate_isRadialD hm 2 (fun l hl h => ?_) (deltaD m)
      ⟨hS, hSc, hSr, hSh⟩ ⟨hr, hc, hrad, hh⟩
    interval_cases l
    · norm_num at h
    · norm_num at h
  · rw [map_smul, map_smul, coordMulD_coordMulD_lapD_lapD_deltaD]
    split_ifs
    · rw [smul_add, smul_smul, smul_smul]
      congr 2 <;> field_simp
      norm_num
    · rw [add_zero, add_zero, smul_smul]
      congr 1; field_simp

end DivisionByX
