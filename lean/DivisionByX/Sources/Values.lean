/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Distribution.PointSupportClasses
import DivisionByX.Kernel.HomogeneousPoint
import DivisionByX.Sources.PrintedClaims
import DivisionByX.Sources.SymmetricNull

/-!
# The values the sources compute with (§7.2)

* `divX_deltaD_signumRadial`, `radialSecondD_deltaD_radial` — `x⁻¹δ = (1/m)∂δ` and
  `∂_r²δ = ½(m + 1)Δδ` are the values selected by symmetry;
* `coordMulD_divNormSq_radial`, `coordMulD_coordDerivD_coordDerivD_ne_zero` — the components
  `−xⱼ/r²` of `x⁻¹` have one value on the radial member of `[r⁻²T]`, but not on the full class.
-/

@[expose] public section

namespace DivisionByX

open CliffordAnalysis

variable {m : ℕ}

/-- **`x⁻¹δ = (1/m)∂δ` by symmetry** (`m ≥ 2`): `(1/m)∂δ` is a continuous signum-radial solution
of `xS = δ`, and the only one (Theorem 5.9 (i)) — the value of [Bra24c, §7] and
[Bra19, Example 4]. -/
theorem divX_deltaD_signumRadial (hm : 2 ≤ m) :
    (1 / (m : ℂ)) • diracDeltaPow m 1 ∈ divX (deltaD m) ∧
      IsContinuousD ((1 / (m : ℂ)) • diracDeltaPow m 1) ∧
      IsSignumRadialD ((1 / (m : ℂ)) • diracDeltaPow m 1) ∧
      ∀ S ∈ divX (deltaD m), IsContinuousD S → IsSignumRadialD S →
        S = (1 / (m : ℂ)) • diracDeltaPow m 1 := by
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have h1 : (1 / (m : ℂ)) • diracDeltaPow m 1 ∈ divX (deltaD m) := by
    rw [mem_divX, map_smul, vecMulD_diracDeltaPow_one, smul_smul, one_div_mul_cancel hm0,
      one_smul]
  have h2 : IsSignumRadialD ((1 / (m : ℂ)) • diracDeltaPow m 1) := by
    rw [IsSignumRadialD, map_smul, isSignumRadialD_diracDeltaPow_one, smul_comm]
  exact ⟨h1, (isContinuousD_diracDeltaPow 1).smul _, h2, fun S hS hc hs =>
    subsingleton_divX_isSignumRadialD hm _ ⟨hS, hc, hs⟩ ⟨h1, (isContinuousD_diracDeltaPow 1).smul _,
      h2⟩⟩

/-- **`∂_r²δ = ½(m + 1)Δδ` by symmetry** (`m ≥ 2`): it lies in `∂_r²δ = [r⁻²E(E − 1)δ]`, is
continuous, radial and homogeneous of degree `−m − 2`, and is the only such member
(Theorem 5.9 (iv)) — the value of [BSV17, Proposition 1]. -/
theorem radialSecondD_deltaD_radial (hm : 2 ≤ m) :
    (((m : ℂ) + 1) / 2) • lapD (deltaD m) ∈ radialSecondD (deltaD m) ∧
      IsContinuousD ((((m : ℂ) + 1) / 2) • lapD (deltaD m)) ∧
      IsRadialD ((((m : ℂ) + 1) / 2) • lapD (deltaD m)) ∧
      IsHomogeneousD (-(m : ℂ) - 2) ((((m : ℂ) + 1) / 2) • lapD (deltaD m)) ∧
      ∀ S ∈ radialSecondD (deltaD m), IsContinuousD S → IsRadialD S →
        IsHomogeneousD (-(m : ℂ) - 2) S → S = (((m : ℂ) + 1) / 2) • lapD (deltaD m) := by
  have hE : eulerD (lapD (deltaD m)) = (-(m : ℂ) - 2) • lapD (deltaD m) :=
    isHomogeneousD_lapD_deltaD
  have hR : IsRadialD (lapD (deltaD m)) := isRadialD_lapD_deltaD
  have h1 := half_lapD_deltaD_mem_radialSecondD (m := m)
  have h2 : IsContinuousD ((((m : ℂ) + 1) / 2) • lapD (deltaD m)) :=
    isContinuousD_deltaD.lapD.smul _
  have h3 : IsRadialD ((((m : ℂ) + 1) / 2) • lapD (deltaD m)) := IsRadialD.smul hR _
  have h4 : IsHomogeneousD (-(m : ℂ) - 2) ((((m : ℂ) + 1) / 2) • lapD (deltaD m)) := by
    rw [IsHomogeneousD, map_smul, hE, smul_comm]
  have hk : (-(m : ℂ)) ≠ -(m : ℂ) + 2 := fun h => by
    have : (0 : ℂ) = 2 := by linear_combination h
    exact two_ne_zero this.symm
  refine ⟨h1, h2, h3, h4, fun S hS hc hr hh => ?_⟩
  have hsub := subsingleton_divNormSq_isRadialD hm hk
    (eulerD (eulerD (deltaD m)) - eulerD (deltaD m))
  exact hsub ⟨hS, hc, hr, hh⟩ ⟨h1, h2, h3, h4⟩

/-- **The components `−xⱼ/r²` of `x⁻¹`** (`m ≥ 2`): read with the radial member of `[r⁻²T]` they
have one value for every `T` (two radial members differ by `δc`, and `xⱼδ = 0`); on the full class
they do not, as `x_i(∂_i∂_kδ) = −∂_kδ ≠ 0` with `r²∂_i∂_kδ = 0` (`i ≠ k`). -/
theorem coordMulD_divNormSq_radial (hm : 2 ≤ m) (j : Fin m) (T : CliffordDist m) :
    {Y | ∃ B ∈ divNormSq T, IsContinuousD B ∧ IsRadialD B ∧ Y = coordMulD j B}.Subsingleton := by
  rintro _ ⟨B, hB, hc, hr, rfl⟩ _ ⟨B', hB', hc', hr', rfl⟩
  obtain ⟨c, hcd⟩ := (normSqMulD_eq_zero_and_isRadialD_iff hm (hc.sub hc')).1
    ⟨sub_mem_divNormSq_zero hB hB', hr.sub hr'⟩
  rw [← sub_eq_zero, ← map_sub, hcd, ← rmulD_coordMulD, coordMulD_deltaD, map_zero]

/-- **`r²` and `xᵢ` disagree on `∂ᵢ∂ₖδ`** (`i ≠ k`): `r²∂ᵢ∂ₖδ = 0` while `xᵢ∂ᵢ∂ₖδ ≠ 0`, as
`xₖxᵢ∂ᵢ∂ₖδ = δ` (`coordMulD_coordMulD_coordDerivD_coordDerivD_deltaD`). -/
theorem coordMulD_coordDerivD_coordDerivD_ne_zero {i k : Fin m} (hik : i ≠ k) :
    normSqMulD (coordDerivD i (coordDerivD k (deltaD m))) = 0 ∧
      coordMulD i (coordDerivD i (coordDerivD k (deltaD m))) ≠ 0 := by
  refine ⟨normSqMulD_coordDerivD_coordDerivD_deltaD hik, fun h => deltaD_ne_zero (m := m) ?_⟩
  rw [← coordMulD_coordMulD_coordDerivD_coordDerivD_deltaD hik, coordMulD_comm, h, map_zero]

end DivisionByX
