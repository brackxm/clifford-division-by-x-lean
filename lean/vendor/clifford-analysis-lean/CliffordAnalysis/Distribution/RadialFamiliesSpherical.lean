/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Distribution.RadialFamiliesSignum

/-!
# The spherical operators on `T_λ`, `U_λ`, `ˢT_λ`, `ˢU_λ`

[Bra24a, §§8.6–8.9]. An action that is an equivalence class (it involves a division by `x` or
`r²`) is stated as membership of the source's value; "for arbitrary constants `c`" becomes `∀ c`.

* §8.6 — `ωⱼ`: `omegaCoordD` on distributions, `sOmegaCoord` (`ωⱼ ˢU = xⱼ[r⁻¹ˢU]`) on
  signumdistributions; `ωⱼT_λ ∋ xⱼˢT_{λ−1}`, `ωⱼU_λ ∋ xⱼˢU_{λ−1}`, `ωⱼˢT_λ ∋ xⱼT_{λ−1}`,
  `ωⱼˢU_λ ∋ xⱼU_{λ−1}`, `ωˢT_λ = U_λ`, `ωˢU_λ = −T_λ` and the iterates `ωₖωⱼ`.
* §8.7 — `ω∂_r`, `r⁻¹∂_ω`, `∂_r` on the four families for all `λ`
  (`smul_distU_mem_radialDiracD_distT`, `mem_radialDiracD_distT_exceptional`,
  `radialDeriv_distT_signumU`, `angular_distT_signumU`, …), [Bra24a, (40)–(42)] with the
  entanglement condition `c₁ + c₂ = −a_m` (`entanglement_distU_one_sub`,
  `fixed_divX_distU_one_sub_ne`), the Laplace recoveries (`lapD_recovery_distT`, …) and the
  signum bullet lists; `radialDerivDelta` is `∂_rδ = −ω∂δ`.
* §8.8 — `D` and `Z`: [Bra24a, (43)–(82)] (`dirac_distT`, `dirac_signumU`, …), Definition 12
  (`radialDiracUOneSub`, `angularDiracUOneSub`, `sRadialDiracTOneSub`, `mem_diracClasses_distU_one_sub`,
  `mem_diracClasses_signumT_one_sub`, (83)–(90)), (91)–(104) (`signumLapD_distT`, `sLapClass_signumU`, …).
* §8.9 — `∂_r²`, `r⁻¹∂_r`, `r⁻²Δ*`, `r⁻²Z*` on the four families (`lapParts_distT`, …), the
  constants `c₃ = 0`, `c₄ = −a_m` fixed by entanglement (`entanglement_distT_two_sub_c₃`, for
  `m ≥ 3`, and `entanglement_distT_two_sub_c₄`), and [Bra24a, Remark 8]
  (`sRadialDiracTOneSub_apply_mem_sDiracClass`).

Misprints corrected here (ill-typed index signs): p. 42 `U_{−m+1}` for `U_{−m−2ℓ+1}` in the
`λ = −m − 2ℓ + 1` bullet; p. 44 `T_{m−2ℓ}`, `ˢU_{m−2ℓ}` for `T_{−m−2ℓ}`, `ˢU_{−m−2ℓ}`; p. 55
`r⁻²Z*U_{−m+2}` for `r⁻²Z*ˢU_{−m+2}`; p. 57 `U_{−m+2ℓ−1}` for `U_{−m−2ℓ−1}`; p. 58
`ˢT_{−m+2ℓ−1}` for `ˢT_{−m−2ℓ−1}`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open scoped Distributions

open ClassicalAnalysis

namespace CliffordAnalysis

variable {m : ℕ}

/-! ## Auxiliary calculus -/

/-- `x` commutes with `xⱼ`. -/
theorem vecMulD_coordMulD (j : Fin m) (T : CliffordDist m) :
    vecMulD (coordMulD j T) = coordMulD j (vecMulD T) := by
  simp only [vecMulD_apply, map_sum, lmulD_coordMulD]
  exact Finset.sum_congr rfl fun k _ => by rw [coordMulD_comm]

/-- `xⱼ` on signumdistributions acts on the associated distribution. -/
theorem wedge_sCoordMul (j : Fin m) (S : CliffordSignum m) :
    wedge (sCoordMul j S) = coordMulD j (wedge S) := by
  rw [sCoordMul, signumPartner_apply, wedge_vee]

theorem sCoordMul_vee (j : Fin m) (T : CliffordDist m) :
    sCoordMul j (vee T) = vee (coordMulD j T) := signumPartner_vee _ _

theorem sCoordMul_comm (j k : Fin m) (S : CliffordSignum m) :
    sCoordMul j (sCoordMul k S) = sCoordMul k (sCoordMul j S) := by
  simp only [sCoordMul, signumPartner_apply, wedge_vee, coordMulD_comm j k]

theorem smul_mem_divX {S T : CliffordDist m} (h : S ∈ divX T) (c : ℂ) : c • S ∈ divX (c • T) := by
  rw [mem_divX, map_smul, h]

/-- `x∂δ = mδ`. -/
theorem vecMulD_diracDeltaPow_one : vecMulD (diracDeltaPow m 1) = (m : ℂ) • deltaD m := by
  have h := vecMulD_diracDeltaPow_odd (m := m) 0
  simpa [diracDeltaPow_zero] using h

/-- `r²∂δ = 0`. -/
theorem normSqMulD_diracDeltaPow_one : normSqMulD (diracDeltaPow m 1) = 0 := by
  rw [normSqMulD_eq_neg_vecMulD_vecMulD, vecMulD_diracDeltaPow_one, map_smul, vecMulD_deltaD,
    smul_zero, neg_zero]

/-- `r²∂^{2l+2}δ = −(2l + 2)(m + 2l)∂^{2l}δ`. -/
theorem normSqMulD_diracDeltaPow_even (l : ℕ) :
    normSqMulD (diracDeltaPow m (2 * l + 2)) =
      -((2 * (l : ℂ) + 2) * ((m : ℂ) + 2 * l)) • diracDeltaPow m (2 * l) := by
  rw [normSqMulD_eq_neg_vecMulD_vecMulD, vecMulD_diracDeltaPow_even, map_smul,
    vecMulD_diracDeltaPow_odd, smul_smul, neg_smul]

/-- `r²∂^{2l+3}δ = −(m + 2l + 2)(2l + 2)∂^{2l+1}δ`. -/
theorem normSqMulD_diracDeltaPow_odd (l : ℕ) :
    normSqMulD (diracDeltaPow m (2 * l + 3)) =
      -(((m : ℂ) + 2 * l + 2) * (2 * l + 2)) • diracDeltaPow m (2 * l + 1) := by
  have h := vecMulD_diracDeltaPow_odd (m := m) (l + 1)
  rw [show 2 * (l + 1) + 1 = 2 * l + 3 by ring, show 2 * (l + 1) = 2 * l + 2 by ring] at h
  rw [normSqMulD_eq_neg_vecMulD_vecMulD, h, map_smul, vecMulD_diracDeltaPow_even, smul_smul,
    neg_smul]
  push_cast; ring_nf

/-- `rmulD c δ = 0` only for `c = 0`: test against a bump with `φ(0) = 1`. -/
theorem rmulD_deltaD_eq_zero_iff (c : ComplexClifford m) : rmulD c (deltaD m) = 0 ↔ c = 0 := by
  refine ⟨fun h => ?_, fun h => by subst h; ext φ; simp⟩
  have := congrArg (fun T : CliffordDist m => T (originBumpTest m)) h
  simpa [originBumpTest_zero] using this

theorem rmulD_smul_deltaD (c : ℂ) (a : ComplexClifford m) :
    rmulD (c • a) (deltaD m) = c • rmulD a (deltaD m) := by
  ext φ; simp

/-! ## §8.6: the operators `ωⱼ` -/

/-- **`ωⱼ ˢU = xⱼ[r⁻¹ˢU]`** [Bra24a, §8.6], `ωⱼ = xⱼ/r` on signumdistributions, with values
distributions. -/
def sOmegaCoord (j : Fin m) (S : CliffordSignum m) : Set (CliffordDist m) :=
  coordMulD j '' sRadialDiv S

/-- **[Bra24a, §8.6]**: `ωⱼT_λ ∋ xⱼˢT_{λ−1}` for every `λ ∈ ℂ`. -/
theorem sCoordMul_signumT_mem_omegaCoordD (j : Fin m) (s : ℂ) :
    sCoordMul j (signumT m (s - 1)) ∈ omegaCoordD j (distT m s) :=
  ⟨_, signumT_mem_radialDivD_distT s, rfl⟩

/-- **[Bra24a, §8.6]**: `ωⱼˢU_λ ∋ xⱼU_{λ−1}` for every `λ ∈ ℂ`. -/
theorem coordMulD_distU_mem_sOmegaCoord (j : Fin m) (s : ℂ) :
    coordMulD j (distU m (s - 1)) ∈ sOmegaCoord j (signumU m s) :=
  ⟨_, distU_mem_sRadialDiv_signumU s, rfl⟩

/-- **[Bra24a, §8.6]**: `ωⱼU_λ ∋ xⱼˢU_{λ−1}` for every `λ ∈ ℂ`. -/
theorem sCoordMul_signumU_mem_omegaCoordD (j : Fin m) (s : ℂ) :
    sCoordMul j (signumU m (s - 1)) ∈ omegaCoordD j (distU m s) :=
  ⟨_, signumU_mem_radialDivD_distU s, rfl⟩

/-- **[Bra24a, §8.6]**: `ωⱼˢT_λ ∋ xⱼT_{λ−1}` for every `λ ∈ ℂ`. -/
theorem coordMulD_distT_mem_sOmegaCoord (j : Fin m) (s : ℂ) :
    coordMulD j (distT m (s - 1)) ∈ sOmegaCoord j (signumT m s) :=
  ⟨_, distT_mem_sRadialDiv_signumT s, rfl⟩

/-- **[Bra24a, §8.6]**: `ωˢT_λ = Σⱼ eⱼxⱼT_{λ−1} = xT_{λ−1} = U_λ`. -/
theorem sum_cliffordE_coordMulD_distT (s : ℂ) :
    ∑ j, lmulD (cliffordE j) (coordMulD j (distT m (s - 1))) = vecMulD (distT m (s - 1)) ∧
      vecMulD (distT m (s - 1)) = distU m s ∧ sOmega (signumT m s) = distU m s := by
  refine ⟨(vecMulD_apply _).symm, by rw [vecMulD_distT, sub_add_cancel], ?_⟩
  rw [sOmega, wedge_signumT, neg_neg]

/-- **[Bra24a, §8.6]**: `ωˢU_λ = Σⱼ eⱼxⱼU_{λ−1} = xU_{λ−1} = −T_λ`. -/
theorem sum_cliffordE_coordMulD_distU (s : ℂ) :
    ∑ j, lmulD (cliffordE j) (coordMulD j (distU m (s - 1))) = vecMulD (distU m (s - 1)) ∧
      vecMulD (distU m (s - 1)) = -distT m s ∧ sOmega (signumU m s) = -distT m s := by
  refine ⟨(vecMulD_apply _).symm, by rw [vecMulD_distU, sub_add_cancel], ?_⟩
  rw [sOmega, wedge_signumU]

/-- **[Bra24a, §8.6]**: the components, `ωⱼ(xₖT_{λ−1}) ∋ xₖxⱼˢT_{λ−2}`. -/
theorem sCoordMul_sCoordMul_signumT_mem_omegaCoordD (j k : Fin m) (s : ℂ) :
    sCoordMul k (sCoordMul j (signumT m (s - 2))) ∈
      omegaCoordD j (coordMulD k (distT m (s - 1))) := by
  refine ⟨sCoordMul k (signumT m (s - 2)), ⟨coordMulD k (-distU m (s - 2)), ?_, ?_⟩, ?_⟩
  · rw [mem_divX, vecMulD_coordMulD, map_neg, vecMulD_distU, neg_neg,
      show s - 2 + 1 = s - 1 by ring]
  · rw [← sCoordMul_vee, map_neg, vee_distU, neg_neg]
  · exact sCoordMul_comm _ _ _

/-- **[Bra24a, §8.6]**: `ωₖωⱼT_λ ∋ xₖxⱼT_{λ−2}`, through `ωⱼT_λ ∋ xⱼˢT_{λ−1}`. -/
theorem omegaCoord_omegaCoord_distT (j k : Fin m) (s : ℂ) :
    sCoordMul j (signumT m (s - 1)) ∈ omegaCoordD j (distT m s) ∧
      coordMulD k (coordMulD j (distT m (s - 2))) ∈
        sOmegaCoord k (sCoordMul j (signumT m (s - 1))) := by
  refine ⟨sCoordMul_signumT_mem_omegaCoordD j s, _, ⟨-coordMulD j (distT m (s - 2)), ?_, neg_neg _⟩,
    rfl⟩
  rw [wedge_sCoordMul, wedge_signumT, mem_divX, map_neg, vecMulD_coordMulD, vecMulD_distT, map_neg,
    show s - 2 + 1 = s - 1 by ring]

/-- **[Bra24a, §8.6]**: `ωₖωⱼU_λ ∋ xₖxⱼU_{λ−2}`, through `ωⱼU_λ ∋ xⱼˢU_{λ−1}`. -/
theorem omegaCoord_omegaCoord_distU (j k : Fin m) (s : ℂ) :
    sCoordMul j (signumU m (s - 1)) ∈ omegaCoordD j (distU m s) ∧
      coordMulD k (coordMulD j (distU m (s - 2))) ∈
        sOmegaCoord k (sCoordMul j (signumU m (s - 1))) := by
  refine ⟨sCoordMul_signumU_mem_omegaCoordD j s, _, ⟨-coordMulD j (distU m (s - 2)), ?_, neg_neg _⟩,
    rfl⟩
  rw [wedge_sCoordMul, wedge_signumU, mem_divX, map_neg, vecMulD_coordMulD, vecMulD_distU, map_neg,
    neg_neg, show s - 2 + 1 = s - 1 by ring]

/-- **[Bra24a, §8.6]**: `ωₖωⱼˢT_λ ∋ xₖxⱼˢT_{λ−2}`, through `ωⱼˢT_λ ∋ xⱼT_{λ−1}`. -/
theorem omegaCoord_omegaCoord_signumT (j k : Fin m) (s : ℂ) :
    coordMulD j (distT m (s - 1)) ∈ sOmegaCoord j (signumT m s) ∧
      sCoordMul k (sCoordMul j (signumT m (s - 2))) ∈
        omegaCoordD k (coordMulD j (distT m (s - 1))) := by
  refine ⟨coordMulD_distT_mem_sOmegaCoord j s, _, ⟨-coordMulD j (distU m (s - 2)), ?_, ?_⟩, rfl⟩
  · rw [mem_divX, map_neg, vecMulD_coordMulD, vecMulD_distU, map_neg, neg_neg,
      show s - 2 + 1 = s - 1 by ring]
  · rw [map_neg, ← sCoordMul_vee, vee_distU, map_neg, neg_neg]

/-- **[Bra24a, §8.6]**: `ωₖωⱼˢU_λ ∋ xₖxⱼˢU_{λ−2}`, through `ωⱼˢU_λ ∋ xⱼU_{λ−1}`. -/
theorem omegaCoord_omegaCoord_signumU (j k : Fin m) (s : ℂ) :
    coordMulD j (distU m (s - 1)) ∈ sOmegaCoord j (signumU m s) ∧
      sCoordMul k (sCoordMul j (signumU m (s - 2))) ∈
        omegaCoordD k (coordMulD j (distU m (s - 1))) := by
  refine ⟨coordMulD_distU_mem_sOmegaCoord j s, _, ⟨coordMulD j (distT m (s - 2)), ?_, ?_⟩, rfl⟩
  · rw [mem_divX, vecMulD_coordMulD, vecMulD_distT, show s - 2 + 1 = s - 1 by ring]
  · rw [← sCoordMul_vee, vee_distT]

/-! ## `∂_rδ` -/

variable (m) in
/-- **`∂_rδ = −ω∂δ`** [Bra24a, p. 56], the radial derivative of `δ`, a signumdistribution. -/
def radialDerivDelta : CliffordSignum m := -omegaD (diracDeltaPow m 1)

/-- **`∂_rδ ∈ [∂_rδ] = [x⁻¹Eδ]^∨`**: `x(−∂δ) = −mδ = Eδ`. -/
theorem radialDerivDelta_mem_radialDerivD : radialDerivDelta m ∈ radialDerivD (deltaD m) :=
  ⟨-diracDeltaPow m 1, by rw [mem_divX, map_neg, vecMulD_diracDeltaPow_one, eulerD_deltaD,
    neg_smul], by rw [map_neg, radialDerivDelta, omegaD]⟩

/-! ## §8.7: `ω∂_r`, `r⁻¹∂_ω` and `∂_r` -/

theorem signumT_eq_vee (s : ℂ) : signumT m s = vee (-distU m s) := by
  rw [map_neg, vee_distU, neg_neg]

/-- `ET_{−m−2l−2}`, [Bra24a, (30)] at `l + 1`. -/
theorem eulerD_distT_exceptional_succ (hm : 0 < m) (l : ℕ) :
    eulerD (distT m (-(m : ℂ) - 2 * l - 2)) =
      -((m : ℂ) + 2 * l + 2) • distT m (-(m : ℂ) - 2 * l - 2) +
        (((-1) ^ (l + 1) * (m + 2 * l + 2) * sphereArea m / cmlCoeff m (l + 1) : ℝ) : ℂ) •
          diracDeltaPow m (2 * l + 2) := by
  have h := eulerD_distT_exceptional hm (m := m) (l + 1)
  rw [show -(m : ℂ) - 2 * ((l + 1 : ℕ) : ℂ) = -(m : ℂ) - 2 * l - 2 by push_cast; ring,
    show 2 * (l + 1) = 2 * l + 2 by ring] at h
  rw [h]
  match_scalars <;> scalar_close

theorem gammaD_diracDeltaPow_two_mul_add_two (l : ℕ) :
    gammaD (diracDeltaPow m (2 * l + 2)) = 0 := by
  rw [show 2 * l + 2 = 2 * (l + 1) by ring, gammaD_diracDeltaPow_even]

/-- A representative of `(ω∂_r)T` gives one of `[∂_rT] = [x⁻¹ET]^∨`: `S ↦ (−S)^∨`. -/
theorem vee_neg_mem_radialDerivD {S T : CliffordDist m} (h : S ∈ radialDiracD T) :
    vee (-S) ∈ radialDerivD T :=
  ⟨-S, by rw [mem_divX, map_neg, mem_divX.1 h, neg_neg], rfl⟩

/-- A representative of `(ω∂_r)T` is one of `∂_r T^∨ = −[x⁻¹ET]`. -/
theorem mem_sRadialDeriv_vee {S T : CliffordDist m} (h : S ∈ radialDiracD T) :
    S ∈ sRadialDeriv (vee T) :=
  ⟨-S, by rw [wedge_vee, mem_divX, map_neg, mem_divX.1 h, neg_neg], neg_neg S⟩

/-! ### The distributions `T_λ` -/

/-- **[Bra24a, §8.7, (43)]**: `(ω∂_r)T_λ ∋ λU_{λ−1}` for `λ ∉ {−m, −m − 2, …}`. -/
theorem smul_distU_mem_radialDiracD_distT {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l) :
    s • distU m (s - 1) ∈ radialDiracD (distT m s) := by
  rw [radialDiracD, mem_divX, map_smul, vecMulD_distU, sub_add_cancel, eulerD_distT hs, smul_neg]

/-- **[Bra24a, §8.7, (44), (52), (60)]**: `(r⁻¹∂_ω)T_λ ∋ 0` for every `λ ∈ ℂ`. -/
theorem zero_mem_angularDiracD_distT (s : ℂ) :
    (0 : CliffordDist m) ∈ angularDiracD (distT m s) := by
  rw [angularDiracD, mem_divX, map_zero, gammaD_distT, neg_zero]

/-- **[Bra24a, §8.7, (59)]**: `(ω∂_r)T_{−m−2l} ∋ −(m + 2l)U_{−m−2l−1} +
(−1)^{l+1} a_m/C(m, l) ∂^{2l+1}δ`. -/
theorem mem_radialDiracD_distT_exceptional (hm : 0 < m) (l : ℕ) :
    -((m : ℂ) + 2 * l) • distU m (-(m : ℂ) - 2 * l - 1) +
        (((-1) ^ (l + 1) * sphereArea m / cmlCoeff m l : ℝ) : ℂ) • diracDeltaPow m (2 * l + 1) ∈
      radialDiracD (distT m (-(m : ℂ) - 2 * l)) := by
  rw [radialDiracD, mem_divX, map_add, map_smul, map_smul, vecMulD_distU, sub_add_cancel,
    vecMulD_diracDeltaPow_odd, eulerD_distT_exceptional hm]
  have hC : (cmlCoeff m l : ℂ) ≠ 0 := by exact_mod_cast cmlCoeff_ne_zero hm l
  match_scalars <;> scalar_close

/-- **[Bra24a, §8.7, (51)]**: `(ω∂_r)T_{−m} ∋ −mU_{−m−1} − (1/m)a_m∂δ`. -/
theorem mem_radialDiracD_distT_neg (hm : 0 < m) :
    -(m : ℂ) • distU m (-(m : ℂ) - 1) - ((sphereArea m / m : ℝ) : ℂ) • diracDeltaPow m 1 ∈
      radialDiracD (distT m (-(m : ℂ))) := by
  rw [radialDiracD, mem_divX, map_sub, map_smul, map_smul, vecMulD_distU, sub_add_cancel,
    vecMulD_diracDeltaPow_one, eulerD_distT_neg hm]
  have : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  match_scalars <;> scalar_close

/-- **[Bra24a, §8.7]**, for `λ ∉ {−m, −m − 2, …}`: `∂_rT_λ ∋ λˢT_{λ−1}`, `∂_rˢU_λ ∋ λU_{λ−1}`,
`(ω∂_r)ˢU_λ ∋ −λˢT_{λ−1}` [(47)]. -/
theorem radialDeriv_distT_signumU {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l) :
    s • signumT m (s - 1) ∈ radialDerivD (distT m s) ∧
      s • distU m (s - 1) ∈ sRadialDeriv (signumU m s) ∧
      -s • signumT m (s - 1) ∈ signumPartnerSet radialDiracD (signumU m s) := by
  have h := smul_distU_mem_radialDiracD_distT hs
  refine ⟨?_, ?_, ?_⟩
  · have := vee_neg_mem_radialDerivD h
    rwa [map_neg, map_smul, vee_distU, smul_neg, neg_neg] at this
  · rw [← vee_distT]; exact mem_sRadialDeriv_vee h
  · have := vee_mem_signumPartnerSet h
    rwa [map_smul, vee_distU, smul_neg, ← neg_smul, vee_distT] at this

/-- **[Bra24a, §8.7]**, `λ = −m − 2l`: `∂_rT_{−m−2l} ∋ −(m + 2l)ˢT_{−m−2l−1} +
(−1)ˡ a_m/C(m, l) ω∂^{2l+1}δ`, `∂_rˢU_{−m−2l} ∋ −(m + 2l)U_{−m−2l−1} +
(−1)^{l+1} a_m/C(m, l) ∂^{2l+1}δ`, `(ω∂_r)ˢU_{−m−2l} ∋ (m + 2l)ˢT_{−m−2l−1} +
(−1)^{l+1} a_m/C(m, l) ω∂^{2l+1}δ` [(63)]. -/
theorem radialDeriv_distT_signumU_exceptional (hm : 0 < m) (l : ℕ) :
    -((m : ℂ) + 2 * l) • signumT m (-(m : ℂ) - 2 * l - 1) +
        (((-1) ^ l * sphereArea m / cmlCoeff m l : ℝ) : ℂ) • omegaD (diracDeltaPow m (2 * l + 1)) ∈
        radialDerivD (distT m (-(m : ℂ) - 2 * l)) ∧
      -((m : ℂ) + 2 * l) • distU m (-(m : ℂ) - 2 * l - 1) +
          (((-1) ^ (l + 1) * sphereArea m / cmlCoeff m l : ℝ) : ℂ) • diracDeltaPow m (2 * l + 1) ∈
        sRadialDeriv (signumU m (-(m : ℂ) - 2 * l)) ∧
      ((m : ℂ) + 2 * l) • signumT m (-(m : ℂ) - 2 * l - 1) +
          (((-1) ^ (l + 1) * sphereArea m / cmlCoeff m l : ℝ) : ℂ) •
            omegaD (diracDeltaPow m (2 * l + 1)) ∈
        signumPartnerSet radialDiracD (signumU m (-(m : ℂ) - 2 * l)) := by
  have h := mem_radialDiracD_distT_exceptional hm l
  refine ⟨?_, ?_, ?_⟩
  · refine Set.mem_of_eq_of_mem ?_ (vee_neg_mem_radialDerivD h)
    rw [map_neg, map_add, map_smul, map_smul, vee_distU, omegaD]
    match_scalars <;> scalar_close
  · rw [← vee_distT]; exact mem_sRadialDeriv_vee h
  · refine Set.mem_of_eq_of_mem ?_ (vee_distT (m := m) _ ▸ vee_mem_signumPartnerSet h)
    rw [map_add, map_smul, map_smul, vee_distU, omegaD]
    match_scalars <;> scalar_close

/-- **[Bra24a, §8.7]**, `λ = −m`: `∂_rT_{−m} ∋ −mˢT_{−m−1} − (1/m)a_m∂_rδ`,
`∂_rˢU_{−m} ∋ −mU_{−m−1} − (1/m)a_m∂δ`, `(ω∂_r)ˢU_{−m} ∋ mˢT_{−m−1} + (1/m)a_m∂_rδ` [(55)]. -/
theorem radialDeriv_distT_signumU_neg (hm : 0 < m) :
    -(m : ℂ) • signumT m (-(m : ℂ) - 1) - ((sphereArea m / m : ℝ) : ℂ) • radialDerivDelta m ∈
        radialDerivD (distT m (-(m : ℂ))) ∧
      -(m : ℂ) • distU m (-(m : ℂ) - 1) - ((sphereArea m / m : ℝ) : ℂ) • diracDeltaPow m 1 ∈
        sRadialDeriv (signumU m (-(m : ℂ))) ∧
      (m : ℂ) • signumT m (-(m : ℂ) - 1) + ((sphereArea m / m : ℝ) : ℂ) • radialDerivDelta m ∈
        signumPartnerSet radialDiracD (signumU m (-(m : ℂ))) := by
  have h := mem_radialDiracD_distT_neg hm
  refine ⟨?_, ?_, ?_⟩
  · refine Set.mem_of_eq_of_mem ?_ (vee_neg_mem_radialDerivD h)
    rw [map_neg, map_sub, map_smul, map_smul, vee_distU, radialDerivDelta, omegaD]
    match_scalars <;> scalar_close
  · rw [← vee_distT]; exact mem_sRadialDeriv_vee h
  · refine Set.mem_of_eq_of_mem ?_ (vee_distT (m := m) _ ▸ vee_mem_signumPartnerSet h)
    rw [map_sub, map_smul, map_smul, vee_distU, radialDerivDelta, omegaD]
    match_scalars <;> scalar_close

/-- **[Bra24a, §8.7]**, for every `λ ∈ ℂ`: `r⁻¹ΓT_λ ∋ 0`, `r⁻¹ΓˢU_λ ∋ (m − 1)U_{λ−1}`,
`(r⁻¹∂_ω)ˢU_λ ∋ −(m − 1)ˢT_{λ−1}` [(48), (56), (64)]. -/
theorem angular_distT_signumU (s : ℂ) :
    (0 : CliffordSignum m) ∈ radialDivD (gammaD (distT m s)) ∧
      ((m : ℂ) - 1) • distU m (s - 1) ∈ sRadialDiv (sGamma (signumU m s)) ∧
      -((m : ℂ) - 1) • signumT m (s - 1) ∈
        signumPartnerSet angularDiracPartnerD (signumU m s) := by
  refine ⟨⟨0, by rw [gammaD_distT, mem_divX, map_zero], map_zero _⟩, ?_, ?_⟩
  · refine ⟨-(((m : ℂ) - 1) • distU m (s - 1)), ?_, neg_neg _⟩
    rw [sGamma_signumU, map_smul, wedge_signumU, mem_divX, map_neg, map_smul, vecMulD_distU,
      sub_add_cancel, smul_neg, neg_neg]
  · refine ⟨((m : ℂ) - 1) • distU m (s - 1), ?_, ?_⟩
    · rw [wedge_signumU, angularDiracPartnerD, mem_divX, map_smul, vecMulD_distU, sub_add_cancel,
        gammaD_distT, zero_sub, smul_neg]
    · rw [map_smul, vee_distU, smul_neg, neg_smul]

/-! ### The distributions `U_λ` -/

/-- **[Bra24a, §8.7, (67)]**: `(ω∂_r)U_λ ∋ −λT_{λ−1}` for `λ ∉ {−m + 1, −m − 1, …}`. -/
theorem neg_smul_distT_mem_radialDiracD_distU {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l + 1) :
    -s • distT m (s - 1) ∈ radialDiracD (distU m s) := by
  rw [radialDiracD, mem_divX, map_smul, vecMulD_distT, sub_add_cancel, eulerD_distU hs, neg_smul]

/-- **[Bra24a, §8.7, (68), (76), (84)]**: `(r⁻¹∂_ω)U_λ ∋ −(m − 1)T_{λ−1}` for every `λ ∈ ℂ`. -/
theorem neg_smul_distT_mem_angularDiracD_distU (s : ℂ) :
    -((m : ℂ) - 1) • distT m (s - 1) ∈ angularDiracD (distU m s) := by
  rw [angularDiracD, mem_divX, map_smul, vecMulD_distT, sub_add_cancel, gammaD_distU, neg_smul]

/-- **[Bra24a, §8.7, (75)] at `ℓ = l + 1`**: `(ω∂_r)U_{−m−2l−1} ∋ (m + 2l + 1)T_{−m−2l−2} +
(−1)ˡ (m + 2l + 2)a_m/C(m, l + 1) ∂^{2l+2}δ`. -/
theorem mem_radialDiracD_distU_exceptional (hm : 0 < m) (l : ℕ) :
    ((m : ℂ) + 2 * l + 1) • distT m (-(m : ℂ) - 2 * l - 2) +
        (((-1) ^ l * (m + 2 * l + 2) * sphereArea m / cmlCoeff m (l + 1) : ℝ) : ℂ) •
          diracDeltaPow m (2 * l + 2) ∈
      radialDiracD (distU m (-(m : ℂ) - 2 * l - 1)) := by
  rw [radialDiracD, mem_divX, map_add, map_smul, map_smul, vecMulD_distT,
    show -(m : ℂ) - 2 * l - 2 + 1 = -(m : ℂ) - 2 * l - 1 by ring, vecMulD_diracDeltaPow_even,
    eulerD_distU_exceptional hm]
  have hC : (cmlCoeff m l : ℂ) ≠ 0 := by exact_mod_cast cmlCoeff_ne_zero hm l
  have h2 : (m : ℂ) + 2 * l + 2 ≠ 0 := by
    have : (0 : ℝ) < m + 2 * l + 2 := by positivity
    exact_mod_cast this.ne'
  have h3 : (l : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero l)
  rw [cmlCoeff_succ hm]
  match_scalars <;> scalar_close

/-- **[Bra24a, (40)]**: `(ω∂_r)U_{−m+1} ∋ (m − 1)T_{−m} + δc₁` for every constant `c₁`. -/
theorem mem_radialDiracD_distU_one_sub (hm : 0 < m) (c₁ : ComplexClifford m) :
    ((m : ℂ) - 1) • distT m (-(m : ℂ)) + rmulD c₁ (deltaD m) ∈ radialDiracD (distU m (1 - m)) := by
  refine add_deltaD_mem_divX ?_ c₁
  rw [mem_divX, map_smul, vecMulD_distT, show -(m : ℂ) + 1 = 1 - m by ring,
    eulerD_distU_one_sub hm, ← neg_smul, neg_sub]

/-- **[Bra24a, (41)]**: `(r⁻¹∂_ω)U_{−m+1} ∋ −(m − 1)T_{−m} + δc₂` for every constant `c₂`. -/
theorem mem_angularDiracD_distU_one_sub (c₂ : ComplexClifford m) :
    -((m : ℂ) - 1) • distT m (-(m : ℂ)) + rmulD c₂ (deltaD m) ∈
      angularDiracD (distU m (1 - m)) := by
  refine add_deltaD_mem_divX ?_ c₂
  have := neg_smul_distT_mem_angularDiracD_distU (m := m) (1 - m)
  rwa [show (1 : ℂ) - m - 1 = -(m : ℂ) by ring] at this

/-- **[Bra24a, (42)], [Bra18, Example 3], the entanglement condition**: the representatives (40)
and (41) add up to `∂U_{−m+1} = −a_mδ` if and only if `c₁ + c₂ = −a_m`. -/
theorem entanglement_distU_one_sub (c₁ c₂ : ComplexClifford m) :
    ((m : ℂ) - 1) • distT m (-(m : ℂ)) + rmulD c₁ (deltaD m) +
        (-((m : ℂ) - 1) • distT m (-(m : ℂ)) + rmulD c₂ (deltaD m)) = diracD (distU m (1 - m)) ↔
      c₁ + c₂ = -((sphereArea m : ℝ) : ℂ) • (1 : ComplexClifford m) := by
  rw [add_add_add_comm, ← add_smul, add_neg_cancel, zero_smul, zero_add, diracD_distU_one_sub]
  have h : rmulD c₁ (deltaD m) + rmulD c₂ (deltaD m) - -((sphereArea m : ℝ) : ℂ) • deltaD m =
      rmulD (c₁ + c₂ - -((sphereArea m : ℝ) : ℂ) • (1 : ComplexClifford m)) (deltaD m) := by
    ext φ
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, rmulD_apply,
      deltaD_apply, smul_mul_assoc, one_mul, mul_sub, mul_add, mul_smul_comm, mul_one]
  rw [← sub_eq_zero, h, rmulD_deltaD_eq_zero_iff, sub_eq_zero]

/-- **[Bra24a, §8.7, p. 45]**: the class `x⁻¹U_{−m+1}` may not be replaced by one fixed value
`V`: with `(ω∂_r)U_{−m+1} ∋ (m − 1)V` and `(r⁻¹∂_ω)U_{−m+1} ∋ −(m − 1)V` the sum would be
`0 ≠ ∂U_{−m+1} = −a_mδ`. -/
theorem fixed_divX_distU_one_sub_ne (hm : 0 < m) {V : CliffordDist m}
    (hV : V ∈ divX (distU m (1 - m))) :
    ((m : ℂ) - 1) • V ∈ radialDiracD (distU m (1 - m)) ∧
      -((m : ℂ) - 1) • V ∈ angularDiracD (distU m (1 - m)) ∧
      ((m : ℂ) - 1) • V + -((m : ℂ) - 1) • V ≠ diracD (distU m (1 - m)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [radialDiracD, mem_divX, map_smul, mem_divX.1 hV, eulerD_distU_one_sub hm]; module
  · rw [angularDiracD, mem_divX, map_smul, mem_divX.1 hV, gammaD_distU, neg_smul]
  · rw [← add_smul, add_neg_cancel, zero_smul, diracD_distU_one_sub, ne_comm, ← rmulD_one (deltaD m),
      ← rmulD_smul_deltaD, Ne, rmulD_deltaD_eq_zero_iff, smul_eq_zero, not_or]
    exact ⟨by exact_mod_cast neg_ne_zero.2 (sphereArea_pos hm).ne', one_ne_zero⟩

/-! ### Recovering the Laplace operator from `ω∂_r` and `r⁻¹∂_ω` -/

/-- **[Bra24a, §8.7]**, `λ ∉ {−m + 2, −m, −m − 2, …}`: `(ω∂_r)²T_λ = (ω∂_r)(λU_{λ−1}) ∋
−λ(λ − 1)T_{λ−2}`, `(r⁻¹∂_ω)(ω∂_r)T_λ ∋ −λ(m − 1)T_{λ−2}`, and with `(r⁻¹∂_ω)T_λ ∋ 0` the sum
confirms `ΔT_λ = λ(λ + m − 2)T_{λ−2}`. -/
theorem lapD_recovery_distT {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l + 2) :
    s • distU m (s - 1) ∈ radialDiracD (distT m s) ∧
      -(s * (s - 1)) • distT m (s - 2) ∈ radialDiracD (s • distU m (s - 1)) ∧
      -(s * ((m : ℂ) - 1)) • distT m (s - 2) ∈ angularDiracD (s • distU m (s - 1)) ∧
      lapD (distT m s) =
        -(-(s * (s - 1)) • distT m (s - 2) + -(s * ((m : ℂ) - 1)) • distT m (s - 2)) := by
  have hs' : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l := fun l he =>
    hs (l + 1) (by rw [he]; push_cast; ring)
  have hU : ∀ l : ℕ, s - 1 ≠ -(m : ℂ) - 2 * l + 1 := fun l he =>
    hs l (by linear_combination he)
  have hx : vecMulD (distT m (s - 2)) = distU m (s - 1) := by
    rw [vecMulD_distT, show s - 2 + 1 = s - 1 by ring]
  refine ⟨smul_distU_mem_radialDiracD_distT hs', ?_, ?_, ?_⟩
  · rw [radialDiracD, mem_divX, map_smul, hx, map_smul, eulerD_distU hU, smul_smul, ← neg_smul]
  · rw [angularDiracD, mem_divX, map_smul, hx, map_smul, gammaD_distU, smul_smul, ← neg_smul]
  · rw [lapD_distT hs]
    match_scalars
    scalar_close

/-- **[Bra24a, §8.7]**, `λ = −m + 2`: `(ω∂_r)²T_{−m+2} = (ω∂_r)((−m + 2)U_{−m+1}) ∋
−(m − 2)((m − 1)T_{−m} − a_mδ)`, `(r⁻¹∂_ω)(ω∂_r)T_{−m+2} ∋ (m − 2)(m − 1)T_{−m}`, confirming
`ΔT_{−m+2} = −(m − 2)a_mδ`. -/
theorem lapD_recovery_distT_two_sub (hm : 0 < m) :
    (2 - (m : ℂ)) • distU m (1 - m) ∈ radialDiracD (distT m (2 - m)) ∧
      -((m : ℂ) - 2) • (((m : ℂ) - 1) • distT m (-(m : ℂ)) -
          ((sphereArea m : ℝ) : ℂ) • deltaD m) ∈ radialDiracD ((2 - (m : ℂ)) • distU m (1 - m)) ∧
      (((m : ℂ) - 2) * ((m : ℂ) - 1)) • distT m (-(m : ℂ)) ∈
        angularDiracD ((2 - (m : ℂ)) • distU m (1 - m)) ∧
      lapD (distT m (2 - m)) =
        -(-((m : ℂ) - 2) • (((m : ℂ) - 1) • distT m (-(m : ℂ)) -
          ((sphereArea m : ℝ) : ℂ) • deltaD m) +
          (((m : ℂ) - 2) * ((m : ℂ) - 1)) • distT m (-(m : ℂ))) := by
  have hx : vecMulD (distT m (-(m : ℂ))) = distU m (1 - m) := by
    rw [vecMulD_distT, show -(m : ℂ) + 1 = 1 - m by ring]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := smul_distU_mem_radialDiracD_distT (m := m) (s := 2 - m) ClassicalAnalysis.two_sub_ne_exceptional
    rwa [show (2 : ℂ) - m - 1 = 1 - m by ring] at this
  · rw [radialDiracD, mem_divX, map_smul, map_sub, map_smul, map_smul, hx, vecMulD_deltaD,
      smul_zero, sub_zero, map_smul, eulerD_distU_one_sub hm]
    match_scalars
    scalar_close
  · rw [angularDiracD, mem_divX, map_smul, hx, map_smul, gammaD_distU]
    match_scalars
    scalar_close
  · rw [lapD_distT_two_sub]
    match_scalars <;> scalar_close

/-- **[Bra24a, §8.7]**, `λ = −m − 2l`: `(ω∂_r)T_{−m−2l} ∋ −(m + 2l)U_{−m−2l−1} +
(−1)^{l+1}(2l + 2)(m + 2l + 2)/C(m, l + 1) a_m∂^{2l+1}δ`, `(ω∂_r)²T_{−m−2l} ∋
−(m + 2l)(m + 2l + 1)T_{−m−2l−2} + (−1)^{l+1}(m + 2l + 2)(2m + 4l + 1)/C(m, l + 1) a_m∂^{2l+2}δ`,
`(r⁻¹∂_ω)(ω∂_r)T_{−m−2l} ∋ −(m + 2l)(1 − m)T_{−m−2l−2} +
(−1)^{l+1}(m + 2l + 2)(1 − m)/C(m, l + 1) a_m∂^{2l+2}δ`, confirming [Bra24a, (15)]. -/
theorem lapD_recovery_distT_exceptional (hm : 0 < m) (l : ℕ) :
    let A₀ : CliffordDist m := -((m : ℂ) + 2 * l) • distU m (-(m : ℂ) - 2 * l - 1) +
      (((-1) ^ (l + 1) * (2 * l + 2) * (m + 2 * l + 2) * sphereArea m / cmlCoeff m (l + 1) : ℝ) :
        ℂ) • diracDeltaPow m (2 * l + 1)
    let A : CliffordDist m :=
      -(((m : ℂ) + 2 * l) * ((m : ℂ) + 2 * l + 1)) • distT m (-(m : ℂ) - 2 * l - 2) +
        (((-1) ^ (l + 1) * (m + 2 * l + 2) * (2 * m + 4 * l + 1) * sphereArea m /
          cmlCoeff m (l + 1) : ℝ) : ℂ) • diracDeltaPow m (2 * l + 2)
    let B : CliffordDist m :=
      -(((m : ℂ) + 2 * l) * (1 - (m : ℂ))) • distT m (-(m : ℂ) - 2 * l - 2) +
        (((-1) ^ (l + 1) * (m + 2 * l + 2) * (1 - m) * sphereArea m / cmlCoeff m (l + 1) : ℝ) :
          ℂ) • diracDeltaPow m (2 * l + 2)
    A₀ ∈ radialDiracD (distT m (-(m : ℂ) - 2 * l)) ∧ A ∈ radialDiracD A₀ ∧
      B ∈ angularDiracD A₀ ∧ lapD (distT m (-(m : ℂ) - 2 * l)) = -(A + B) := by
  intro A₀ A B
  have hC : (cmlCoeff m l : ℂ) ≠ 0 := by exact_mod_cast cmlCoeff_ne_zero hm l
  have h2 : (m : ℂ) + 2 * l + 2 ≠ 0 := by
    have : (0 : ℝ) < m + 2 * l + 2 := by positivity
    exact_mod_cast this.ne'
  have h3 : (l : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero l)
  have hx : vecMulD (distT m (-(m : ℂ) - 2 * l - 2)) = distU m (-(m : ℂ) - 2 * l - 1) := by
    rw [vecMulD_distT, show -(m : ℂ) - 2 * l - 2 + 1 = -(m : ℂ) - 2 * l - 1 by ring]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [radialDiracD, mem_divX, map_add, map_smul, map_smul, vecMulD_distU, sub_add_cancel,
      vecMulD_diracDeltaPow_odd, eulerD_distT_exceptional hm, cmlCoeff_succ hm]
    match_scalars <;> scalar_close
  · rw [radialDiracD, mem_divX, map_add, map_smul, map_smul, hx, vecMulD_diracDeltaPow_even,
      map_add, map_smul, map_smul, eulerD_distU_exceptional hm, eulerD_diracDeltaPow,
      cmlCoeff_succ hm]
    match_scalars <;> scalar_close
  · rw [angularDiracD, mem_divX, map_add, map_smul, map_smul, hx, vecMulD_diracDeltaPow_even,
      map_add, map_smul, map_smul, gammaD_distU, gammaD_diracDeltaPow_odd, cmlCoeff_succ hm]
    match_scalars <;> scalar_close
  · rw [lapD_distT_exceptional hm]
    match_scalars <;> scalar_close

/-- **[Bra24a, §8.7]**, `λ ∉ {−m + 1, −m − 1, …}`: `(ω∂_r)²U_λ = (ω∂_r)(−λT_{λ−1}) ∋
−λ(λ − 1)U_{λ−2}`, `(r⁻¹∂_ω)(ω∂_r)U_λ ∋ 0`, `(ω∂_r)(r⁻¹∂_ω)U_λ = (ω∂_r)(−(m − 1)T_{λ−1}) ∋
−(m − 1)(λ − 1)U_{λ−2}`, `(r⁻¹∂_ω)²U_λ ∋ 0`, confirming `ΔU_λ = (λ − 1)(λ + m − 1)U_{λ−2}`. -/
theorem lapD_recovery_distU {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l + 1) :
    -s • distT m (s - 1) ∈ radialDiracD (distU m s) ∧
      -(s * (s - 1)) • distU m (s - 2) ∈ radialDiracD (-s • distT m (s - 1)) ∧
      (0 : CliffordDist m) ∈ angularDiracD (-s • distT m (s - 1)) ∧
      -((m : ℂ) - 1) • distT m (s - 1) ∈ angularDiracD (distU m s) ∧
      -(((m : ℂ) - 1) * (s - 1)) • distU m (s - 2) ∈
        radialDiracD (-((m : ℂ) - 1) • distT m (s - 1)) ∧
      (0 : CliffordDist m) ∈ angularDiracD (-((m : ℂ) - 1) • distT m (s - 1)) ∧
      lapD (distU m s) =
        -(-(s * (s - 1)) • distU m (s - 2) + 0 + -(((m : ℂ) - 1) * (s - 1)) • distU m (s - 2) +
          0) := by
  have hT : ∀ l : ℕ, s - 1 ≠ -(m : ℂ) - 2 * l := fun l he => hs l (by linear_combination he)
  have hx : vecMulD (distU m (s - 2)) = -distT m (s - 1) := by
    rw [vecMulD_distU, show s - 2 + 1 = s - 1 by ring]
  refine ⟨neg_smul_distT_mem_radialDiracD_distU hs, ?_, ?_,
    neg_smul_distT_mem_angularDiracD_distU s, ?_, ?_, ?_⟩
  · rw [radialDiracD, mem_divX, map_smul, hx, map_smul, eulerD_distT hT]
    module
  · rw [angularDiracD, mem_divX, map_zero, map_smul, gammaD_distT, smul_zero, neg_zero]
  · rw [radialDiracD, mem_divX, map_smul, hx, map_smul, eulerD_distT hT]
    module
  · rw [angularDiracD, mem_divX, map_zero, map_smul, gammaD_distT, smul_zero, neg_zero]
  · rw [lapD_distU hs]
    match_scalars
    scalar_close

/-- **[Bra24a, §8.7]**, `λ = −m + 1`, with the constants of Definition 12:
`(ω∂_r)²U_{−m+1} = (ω∂_r)((m − 1)T_{−m} − a_mδ) ∋ −(m − 1)mU_{−m−1} − (2m − 1)/m a_m∂δ`,
`(r⁻¹∂_ω)(ω∂_r)U_{−m+1} ∋ 0`, `(ω∂_r)(r⁻¹∂_ω)U_{−m+1} = (ω∂_r)(−(m − 1)T_{−m}) ∋
(m − 1)mU_{−m−1} + (m − 1)/m a_m∂δ`, `(r⁻¹∂_ω)²U_{−m+1} ∋ 0`, confirming `ΔU_{−m+1} = a_m∂δ`. -/
theorem lapD_recovery_distU_one_sub (hm : 0 < m) :
    ((m : ℂ) - 1) • distT m (-(m : ℂ)) - ((sphereArea m : ℝ) : ℂ) • deltaD m ∈
        radialDiracD (distU m (1 - m)) ∧
      -(((m : ℂ) - 1) * m) • distU m (-(m : ℂ) - 1) -
          (((2 * m - 1) / m * sphereArea m : ℝ) : ℂ) • diracDeltaPow m 1 ∈
        radialDiracD (((m : ℂ) - 1) • distT m (-(m : ℂ)) - ((sphereArea m : ℝ) : ℂ) • deltaD m) ∧
      (0 : CliffordDist m) ∈
        angularDiracD (((m : ℂ) - 1) • distT m (-(m : ℂ)) - ((sphereArea m : ℝ) : ℂ) • deltaD m) ∧
      -((m : ℂ) - 1) • distT m (-(m : ℂ)) ∈ angularDiracD (distU m (1 - m)) ∧
      (((m : ℂ) - 1) * m) • distU m (-(m : ℂ) - 1) +
          ((((m : ℝ) - 1) / m * sphereArea m : ℝ) : ℂ) • diracDeltaPow m 1 ∈
        radialDiracD (-((m : ℂ) - 1) • distT m (-(m : ℂ))) ∧
      (0 : CliffordDist m) ∈ angularDiracD (-((m : ℂ) - 1) • distT m (-(m : ℂ))) ∧
      lapD (distU m (1 - m)) =
        -(-(((m : ℂ) - 1) * m) • distU m (-(m : ℂ) - 1) -
            (((2 * m - 1) / m * sphereArea m : ℝ) : ℂ) • diracDeltaPow m 1 + 0 +
          ((((m : ℂ) - 1) * m) • distU m (-(m : ℂ) - 1) +
            ((((m : ℝ) - 1) / m * sphereArea m : ℝ) : ℂ) • diracDeltaPow m 1) + 0) := by
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hmr : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hx : vecMulD (distU m (-(m : ℂ) - 1)) = -distT m (-(m : ℂ)) := by
    rw [vecMulD_distU, sub_add_cancel]
  have h40 := mem_radialDiracD_distU_one_sub hm (-((sphereArea m : ℝ) : ℂ) • 1)
  rw [rmulD_smul_deltaD, rmulD_one, neg_smul, ← sub_eq_add_neg] at h40
  have h41 := neg_smul_distT_mem_angularDiracD_distU (m := m) (1 - m)
  rw [show (1 : ℂ) - m - 1 = -(m : ℂ) by ring] at h41
  refine ⟨h40, ?_, ?_, h41, ?_, ?_, ?_⟩
  · rw [radialDiracD, mem_divX, map_sub, map_smul, map_smul, hx, vecMulD_diracDeltaPow_one,
      map_sub, map_smul, map_smul, eulerD_distT_neg hm, eulerD_deltaD]
    match_scalars <;> scalar_close
  · rw [angularDiracD, mem_divX, map_zero, map_sub, map_smul, map_smul, gammaD_distT, gammaD_deltaD]
    simp
  · rw [radialDiracD, mem_divX, map_add, map_smul, map_smul, hx, vecMulD_diracDeltaPow_one,
      map_smul, eulerD_distT_neg hm]
    match_scalars <;> scalar_close
  · rw [angularDiracD, mem_divX, map_zero, map_smul, gammaD_distT, smul_zero, neg_zero]
  · rw [lapD_distU_one_sub]
    match_scalars <;> scalar_close

/-- **[Bra24a, §8.7]**, `λ = −m − 2ℓ + 1` at `ℓ = l + 1` (the source prints `U_{−m+1}` for
`U_{−m−2ℓ+1}` in the four lines): `(ω∂_r)²U_{−m−2l−1} ∋ −(m + 2l + 1)(m + 2l + 2)U_{−m−2l−3} +
(−1)ˡ (2m + 4l + 3)/C(m, l + 1) a_m∂^{2l+3}δ`, `(r⁻¹∂_ω)(ω∂_r)U_{−m−2l−1} ∋ 0`,
`(ω∂_r)(r⁻¹∂_ω)U_{−m−2l−1} ∋ (m + 2l + 2)(m − 1)U_{−m−2l−3} +
(−1)^{l+1} (m − 1)/C(m, l + 1) a_m∂^{2l+3}δ`, `(r⁻¹∂_ω)²U_{−m−2l−1} ∋ 0`, confirming
[Bra24a, (16)]. -/
theorem lapD_recovery_distU_exceptional (hm : 0 < m) (l : ℕ) :
    let A₀ : CliffordDist m := ((m : ℂ) + 2 * l + 1) • distT m (-(m : ℂ) - 2 * l - 2) +
      (((-1) ^ l * (m + 2 * l + 2) * sphereArea m / cmlCoeff m (l + 1) : ℝ) : ℂ) •
        diracDeltaPow m (2 * l + 2)
    let B₀ : CliffordDist m := -((m : ℂ) - 1) • distT m (-(m : ℂ) - 2 * l - 2)
    let A : CliffordDist m :=
      -(((m : ℂ) + 2 * l + 1) * ((m : ℂ) + 2 * l + 2)) • distU m (-(m : ℂ) - 2 * l - 3) +
        (((-1) ^ l * (2 * m + 4 * l + 3) * sphereArea m / cmlCoeff m (l + 1) : ℝ) : ℂ) •
          diracDeltaPow m (2 * l + 3)
    let C : CliffordDist m :=
      (((m : ℂ) + 2 * l + 2) * ((m : ℂ) - 1)) • distU m (-(m : ℂ) - 2 * l - 3) +
        (((-1) ^ (l + 1) * (m - 1) * sphereArea m / cmlCoeff m (l + 1) : ℝ) : ℂ) •
          diracDeltaPow m (2 * l + 3)
    A₀ ∈ radialDiracD (distU m (-(m : ℂ) - 2 * l - 1)) ∧ A ∈ radialDiracD A₀ ∧
      (0 : CliffordDist m) ∈ angularDiracD A₀ ∧
      B₀ ∈ angularDiracD (distU m (-(m : ℂ) - 2 * l - 1)) ∧ C ∈ radialDiracD B₀ ∧
      (0 : CliffordDist m) ∈ angularDiracD B₀ ∧
      lapD (distU m (-(m : ℂ) - 2 * l - 1)) = -(A + 0 + C + 0) := by
  intro A₀ B₀ A C
  have hC : (cmlCoeff m (l + 1) : ℂ) ≠ 0 := by exact_mod_cast cmlCoeff_ne_zero hm (l + 1)
  have h2 : (m : ℂ) + 2 * l + 2 ≠ 0 := by
    have : (0 : ℝ) < m + 2 * l + 2 := by positivity
    exact_mod_cast this.ne'
  have hx : vecMulD (distU m (-(m : ℂ) - 2 * l - 3)) = -distT m (-(m : ℂ) - 2 * l - 2) := by
    rw [vecMulD_distU, show -(m : ℂ) - 2 * l - 3 + 1 = -(m : ℂ) - 2 * l - 2 by ring]
  have hd : vecMulD (diracDeltaPow m (2 * l + 3)) =
      ((m : ℂ) + 2 * l + 2) • diracDeltaPow m (2 * l + 2) := by
    have h := vecMulD_diracDeltaPow_odd (m := m) (l + 1)
    rw [show 2 * (l + 1) + 1 = 2 * l + 3 by ring, show 2 * (l + 1) = 2 * l + 2 by ring] at h
    rw [h]; push_cast; ring_nf
  have hB₀ := neg_smul_distT_mem_angularDiracD_distU (m := m) (-(m : ℂ) - 2 * l - 1)
  rw [show -(m : ℂ) - 2 * l - 1 - 1 = -(m : ℂ) - 2 * l - 2 by ring] at hB₀
  refine ⟨mem_radialDiracD_distU_exceptional hm l, ?_, ?_, hB₀, ?_, ?_, ?_⟩
  · rw [radialDiracD, mem_divX, map_add, map_smul, map_smul, hx, hd, map_add, map_smul, map_smul,
      eulerD_distT_exceptional_succ hm, eulerD_diracDeltaPow]
    match_scalars <;> scalar_close
  · rw [angularDiracD, mem_divX, map_zero, map_add, map_smul, map_smul, gammaD_distT,
      gammaD_diracDeltaPow_two_mul_add_two]
    simp
  · rw [radialDiracD, mem_divX, map_add, map_smul, map_smul, hx, hd, map_smul,
      eulerD_distT_exceptional_succ hm]
    match_scalars <;> scalar_close
  · rw [angularDiracD, mem_divX, map_zero, map_smul, gammaD_distT, smul_zero, neg_zero]
  · rw [lapD_distU_exceptional hm]
    match_scalars <;> scalar_close

/-! ### The signum formulæ for `U_λ` and `ˢT_λ` -/

theorem neg_mem_divX_neg {S T : CliffordDist m} (h : S ∈ divX T) : -S ∈ divX (-T) := by
  rw [mem_divX, map_neg, h]

theorem neg_mem_radialDiracD_neg {S T : CliffordDist m} (h : S ∈ radialDiracD T) :
    -S ∈ radialDiracD (-T) := by
  rw [radialDiracD, map_neg]; exact neg_mem_divX_neg h

theorem neg_mem_signumDiracD_neg {S T : CliffordDist m} (h : S ∈ signumDiracD T) :
    -S ∈ signumDiracD (-T) := by
  rw [signumDiracD, mem_divX, map_neg, mem_divX.1 h, map_neg, map_neg]; module

theorem neg_mem_signumLapD_neg {R T : CliffordDist m} (h : R ∈ signumLapD T) :
    -R ∈ signumLapD (-T) := by
  obtain ⟨S, hS, hR⟩ := h
  exact ⟨-S, neg_mem_signumDiracD_neg hS, neg_mem_signumDiracD_neg hR⟩

/-- **[Bra24a, §8.7]**, for `λ ∉ {−m + 1, −m − 1, …}`: `∂_rU_λ ∋ λˢU_{λ−1}`, `∂_rˢT_λ ∋ λT_{λ−1}`,
`(ω∂_r)ˢT_λ ∋ λˢU_{λ−1}` [(71)]. -/
theorem radialDeriv_distU_signumT {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l + 1) :
    s • signumU m (s - 1) ∈ radialDerivD (distU m s) ∧
      s • distT m (s - 1) ∈ sRadialDeriv (signumT m s) ∧
      s • signumU m (s - 1) ∈ signumPartnerSet radialDiracD (signumT m s) := by
  have h := neg_smul_distT_mem_radialDiracD_distU hs
  refine ⟨Set.mem_of_eq_of_mem ?_ (vee_neg_mem_radialDerivD h), ?_, ?_⟩
  · rw [neg_smul, neg_neg, map_smul, vee_distT]
  · rw [signumT_eq_vee]
    refine Set.mem_of_eq_of_mem ?_ (mem_sRadialDeriv_vee (neg_mem_radialDiracD_neg h))
    rw [neg_smul, neg_neg]
  · rw [signumT_eq_vee]
    refine Set.mem_of_eq_of_mem ?_ (vee_mem_signumPartnerSet (neg_mem_radialDiracD_neg h))
    rw [neg_smul, neg_neg, map_smul, vee_distT]

/-- **[Bra24a, §8.7]**, `λ = −m − 2ℓ + 1` at `ℓ = l + 1`: `∂_rU_{−m−2l−1} ∋
−(m + 2l + 1)ˢU_{−m−2l−2} + (−1)^{l+1}(m + 2l + 2)/C(m, l + 1) a_mω∂^{2l+2}δ`,
`∂_rˢT_{−m−2l−1} ∋ −(m + 2l + 1)T_{−m−2l−2} + (−1)^{l+1}(m + 2l + 2)/C(m, l + 1) a_m∂^{2l+2}δ`,
`(ω∂_r)ˢT_{−m−2l−1} ∋ −(m + 2l + 1)ˢU_{−m−2l−2} + (−1)^{l+1}(m + 2l + 2)/C(m, l + 1)
a_mω∂^{2l+2}δ` [(79)]. -/
theorem radialDeriv_distU_signumT_exceptional (hm : 0 < m) (l : ℕ) :
    -((m : ℂ) + 2 * l + 1) • signumU m (-(m : ℂ) - 2 * l - 2) +
        (((-1) ^ (l + 1) * (m + 2 * l + 2) * sphereArea m / cmlCoeff m (l + 1) : ℝ) : ℂ) •
          omegaD (diracDeltaPow m (2 * l + 2)) ∈
        radialDerivD (distU m (-(m : ℂ) - 2 * l - 1)) ∧
      -((m : ℂ) + 2 * l + 1) • distT m (-(m : ℂ) - 2 * l - 2) +
          (((-1) ^ (l + 1) * (m + 2 * l + 2) * sphereArea m / cmlCoeff m (l + 1) : ℝ) : ℂ) •
            diracDeltaPow m (2 * l + 2) ∈
        sRadialDeriv (signumT m (-(m : ℂ) - 2 * l - 1)) ∧
      -((m : ℂ) + 2 * l + 1) • signumU m (-(m : ℂ) - 2 * l - 2) +
          (((-1) ^ (l + 1) * (m + 2 * l + 2) * sphereArea m / cmlCoeff m (l + 1) : ℝ) : ℂ) •
            omegaD (diracDeltaPow m (2 * l + 2)) ∈
        signumPartnerSet radialDiracD (signumT m (-(m : ℂ) - 2 * l - 1)) := by
  have h := mem_radialDiracD_distU_exceptional hm l
  refine ⟨Set.mem_of_eq_of_mem ?_ (vee_neg_mem_radialDerivD h), ?_, ?_⟩
  · rw [map_neg, map_add, map_smul, map_smul, vee_distT, omegaD]
    match_scalars <;> scalar_close
  · rw [signumT_eq_vee]
    refine Set.mem_of_eq_of_mem ?_ (mem_sRadialDeriv_vee (neg_mem_radialDiracD_neg h))
    match_scalars <;> scalar_close
  · rw [signumT_eq_vee]
    refine Set.mem_of_eq_of_mem ?_ (vee_mem_signumPartnerSet (neg_mem_radialDiracD_neg h))
    rw [map_neg, map_add, map_smul, map_smul, vee_distT, omegaD]
    match_scalars <;> scalar_close

/-- **[Bra24a, §8.7]**, `λ = −m + 1`, for every constant `c₁`:
`∂_rU_{−m+1} ∋ −(m − 1)ˢU_{−m} − ωδc₁`,
`∂_rˢT_{−m+1} ∋ −(m − 1)T_{−m} − δc₁`, `(ω∂_r)ˢT_{−m+1} ∋ −(m − 1)ˢU_{−m} − ωδc₁`. -/
theorem radialDeriv_distU_signumT_one_sub (hm : 0 < m) (c₁ : ComplexClifford m) :
    -((m : ℂ) - 1) • signumU m (-(m : ℂ)) - omegaD (rmulD c₁ (deltaD m)) ∈
        radialDerivD (distU m (1 - m)) ∧
      -((m : ℂ) - 1) • distT m (-(m : ℂ)) - rmulD c₁ (deltaD m) ∈
        sRadialDeriv (signumT m (1 - m)) ∧
      -((m : ℂ) - 1) • signumU m (-(m : ℂ)) - omegaD (rmulD c₁ (deltaD m)) ∈
        signumPartnerSet radialDiracD (signumT m (1 - m)) := by
  have h := mem_radialDiracD_distU_one_sub hm c₁
  refine ⟨Set.mem_of_eq_of_mem ?_ (vee_neg_mem_radialDerivD h), ?_, ?_⟩
  · rw [map_neg, map_add, map_smul, vee_distT, omegaD]; module
  · rw [signumT_eq_vee]
    refine Set.mem_of_eq_of_mem ?_ (mem_sRadialDeriv_vee (neg_mem_radialDiracD_neg h))
    module
  · rw [signumT_eq_vee]
    refine Set.mem_of_eq_of_mem ?_ (vee_mem_signumPartnerSet (neg_mem_radialDiracD_neg h))
    rw [map_neg, map_add, map_smul, vee_distT, omegaD]; module

/-- **[Bra24a, §8.7]**, for every `λ ∈ ℂ` (so in particular for `λ = −m − 2ℓ + 1`, where the
source prints `T_{m−2ℓ}`, `ˢU_{m−2ℓ}` for `T_{−m−2ℓ}`, `ˢU_{−m−2ℓ}`):
`(−r⁻¹Γ + (m − 1)r⁻¹)ˢT_λ ∋ (m − 1)T_{λ−1}`, `r⁻¹ΓU_λ ∋ (m − 1)ˢU_{λ−1}`,
`(−r⁻¹∂_ω + (m − 1)r⁻¹ω)ˢT_λ ∋ (m − 1)ˢU_{λ−1}`, `(r⁻¹∂_ω)ˢT_λ ∋ 0` [(72), (80), (88)]. -/
theorem angular_distU_signumT (s : ℂ) :
    ((m : ℂ) - 1) • distT m (s - 1) ∈
        sRadialDiv (((m : ℂ) - 1) • signumT m s - sGamma (signumT m s)) ∧
      ((m : ℂ) - 1) • signumU m (s - 1) ∈ radialDivD (gammaD (distU m s)) ∧
      ((m : ℂ) - 1) • signumU m (s - 1) ∈ signumPartnerSet angularDiracD (signumT m s) ∧
      (0 : CliffordSignum m) ∈ signumPartnerSet angularDiracPartnerD (signumT m s) := by
  have hx : vecMulD (distT m (s - 1)) = distU m s := by rw [vecMulD_distT, sub_add_cancel]
  refine ⟨⟨-(((m : ℂ) - 1) • distT m (s - 1)), ?_, neg_neg _⟩,
    ⟨((m : ℂ) - 1) • distT m (s - 1), ?_, by rw [map_smul, vee_distT]⟩,
    ⟨((m : ℂ) - 1) • distT m (s - 1), ?_, by rw [map_smul, vee_distT]⟩, ⟨0, ?_, map_zero _⟩⟩
  · rw [sGamma_signumT, sub_zero, map_smul, wedge_signumT, mem_divX, map_neg, map_smul, hx,
      smul_neg]
  · rw [gammaD_distU, mem_divX, map_smul, hx]
  · rw [wedge_signumT, angularDiracD, mem_divX, map_smul, hx, map_neg, gammaD_distU, neg_neg]
  · rw [wedge_signumT, angularDiracPartnerD, mem_divX, map_zero, map_neg, gammaD_distU]; module

/-- **[Bra24a, §8.7]**, `λ = −m + 1`, for every constant `c₂`:
`(−r⁻¹Γ + (m − 1)r⁻¹)ˢT_{−m+1} ∋ (m − 1)T_{−m} − δc₂`, `r⁻¹ΓU_{−m+1} ∋ (m − 1)ˢU_{−m} + ωδc₂`,
`(−r⁻¹∂_ω + (m − 1)r⁻¹ω)ˢT_{−m+1} ∋ (m − 1)ˢU_{−m} − ωδc₂`. -/
theorem angular_distU_signumT_one_sub (c₂ : ComplexClifford m) :
    ((m : ℂ) - 1) • distT m (-(m : ℂ)) - rmulD c₂ (deltaD m) ∈
        sRadialDiv (((m : ℂ) - 1) • signumT m (1 - m) - sGamma (signumT m (1 - m))) ∧
      ((m : ℂ) - 1) • signumU m (-(m : ℂ)) + omegaD (rmulD c₂ (deltaD m)) ∈
        radialDivD (gammaD (distU m (1 - m))) ∧
      ((m : ℂ) - 1) • signumU m (-(m : ℂ)) - omegaD (rmulD c₂ (deltaD m)) ∈
        signumPartnerSet angularDiracD (signumT m (1 - m)) := by
  have hx : vecMulD (distT m (-(m : ℂ))) = distU m (1 - m) := by
    rw [vecMulD_distT, show -(m : ℂ) + 1 = 1 - m by ring]
  have h1 : -(((m : ℂ) - 1) • distT m (-(m : ℂ))) ∈
      divX (wedge (((m : ℂ) - 1) • signumT m (1 - m) - sGamma (signumT m (1 - m)))) := by
    rw [sGamma_signumT, sub_zero, map_smul, wedge_signumT, mem_divX, map_neg, map_smul, hx,
      smul_neg]
  have h2 : ((m : ℂ) - 1) • distT m (-(m : ℂ)) ∈ divX (gammaD (distU m (1 - m))) := by
    rw [gammaD_distU, mem_divX, map_smul, hx]
  have h3 : ((m : ℂ) - 1) • distT m (-(m : ℂ)) ∈ angularDiracD (wedge (signumT m (1 - m))) := by
    rw [wedge_signumT, angularDiracD, mem_divX, map_smul, hx, map_neg, gammaD_distU, neg_neg]
  refine ⟨⟨_, add_deltaD_mem_divX h1 c₂, ?_⟩, ⟨_, add_deltaD_mem_divX h2 c₂, ?_⟩,
    ⟨_, add_deltaD_mem_divX h3 (-c₂), ?_⟩⟩
  · module
  · rw [map_add, map_smul, vee_distT, omegaD]
  · rw [map_add, map_smul, vee_distT, rmulD_neg, map_neg, omegaD]; module

/-! ## §8.8: the operators `D` and `Z` -/

theorem smul_distU_mem_signumDiracD_distT {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l) :
    (s + m - 1) • distU m (s - 1) ∈ signumDiracD (distT m s) := by
  rw [signumDiracD, mem_divX, map_smul, vecMulD_distU, sub_add_cancel, eulerD_distT hs,
    gammaD_distT]
  module

theorem neg_smul_distT_mem_signumDiracD_distU {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l + 1) :
    -s • distT m (s - 1) ∈ signumDiracD (distU m s) := by
  rw [signumDiracD, mem_divX, map_smul, vecMulD_distT, sub_add_cancel, eulerD_distU hs,
    gammaD_distU]
  module

/-- **[Bra24a, (43)–(46)]**, `λ ∉ {−m, −m − 2, …}`: `(ω∂_r)T_λ ∋ λU_{λ−1}`, `(r⁻¹∂_ω)T_λ ∋ 0`,
`∂T_λ = λU_{λ−1}`, `DT_λ ∋ (λ + m − 1)U_{λ−1}`. -/
theorem dirac_distT {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l) :
    s • distU m (s - 1) ∈ radialDiracD (distT m s) ∧
      (0 : CliffordDist m) ∈ angularDiracD (distT m s) ∧
      diracD (distT m s) = s • distU m (s - 1) ∧
      (s + m - 1) • distU m (s - 1) ∈ signumDiracD (distT m s) :=
  ⟨smul_distU_mem_radialDiracD_distT hs, zero_mem_angularDiracD_distT s, diracD_distT hs,
    smul_distU_mem_signumDiracD_distT hs⟩

/-- **[Bra24a, (47)–(50)]**, `λ ∉ {−m, −m − 2, …}`: `(ω∂_r)ˢU_λ ∋ −λˢT_{λ−1}`,
`(r⁻¹∂_ω)ˢU_λ ∋ −(m − 1)ˢT_{λ−1}`, `DˢU_λ = −λˢT_{λ−1}`, `∂ˢU_λ ∋ −(λ + m − 1)ˢT_{λ−1}`. -/
theorem dirac_signumU {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l) :
    -s • signumT m (s - 1) ∈ signumPartnerSet radialDiracD (signumU m s) ∧
      -((m : ℂ) - 1) • signumT m (s - 1) ∈
        signumPartnerSet angularDiracPartnerD (signumU m s) ∧
      sDirac (signumU m s) = -s • signumT m (s - 1) ∧
      -(s + m - 1) • signumT m (s - 1) ∈ sDiracClass (signumU m s) := by
  refine ⟨(radialDeriv_distT_signumU hs).2.2, (angular_distT_signumU s).2.2, sDirac_signumU hs,
    ?_⟩
  refine Set.mem_of_eq_of_mem ?_ (vee_distT (m := m) _ ▸
    vee_mem_signumPartnerSet (smul_distU_mem_signumDiracD_distT hs))
  rw [map_smul, vee_distU, smul_neg, neg_smul]

/-- **[Bra24a, (51)–(54)]**, `λ = −m`: `(ω∂_r)T_{−m} ∋ −mU_{−m−1} − (1/m)a_m∂δ`,
`(r⁻¹∂_ω)T_{−m} ∋ 0`, `∂T_{−m} = −mU_{−m−1} − (1/m)a_m∂δ`, `DT_{−m} ∋ −U_{−m−1} − (1/m)a_m∂δ`. -/
theorem dirac_distT_neg (hm : 0 < m) :
    -(m : ℂ) • distU m (-(m : ℂ) - 1) - ((sphereArea m / m : ℝ) : ℂ) • diracDeltaPow m 1 ∈
        radialDiracD (distT m (-(m : ℂ))) ∧
      (0 : CliffordDist m) ∈ angularDiracD (distT m (-(m : ℂ))) ∧
      diracD (distT m (-(m : ℂ))) =
        -(m : ℂ) • distU m (-(m : ℂ) - 1) - ((sphereArea m / m : ℝ) : ℂ) • diracDeltaPow m 1 ∧
      -distU m (-(m : ℂ) - 1) - ((sphereArea m / m : ℝ) : ℂ) • diracDeltaPow m 1 ∈
        signumDiracD (distT m (-(m : ℂ))) := by
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  refine ⟨mem_radialDiracD_distT_neg hm, zero_mem_angularDiracD_distT _, ?_, ?_⟩
  · have h := diracD_distT_exceptional hm (m := m) 0
    simp only [Nat.cast_zero, mul_zero, sub_zero, add_zero, zero_add, pow_one] at h
    rw [h, cmlCoeff_zero hm]
    match_scalars <;> scalar_close
  · rw [signumDiracD, mem_divX, map_sub, map_neg, map_smul, vecMulD_distU, sub_add_cancel,
      vecMulD_diracDeltaPow_one, eulerD_distT_neg hm, gammaD_distT]
    match_scalars <;> scalar_close

/-- **[Bra24a, (55)–(58)]**, `λ = −m`: `(ω∂_r)ˢU_{−m} ∋ mˢT_{−m−1} + (1/m)a_m∂_rδ`,
`(r⁻¹∂_ω)ˢU_{−m} ∋ −(m − 1)ˢT_{−m−1}`, `DˢU_{−m} = mˢT_{−m−1} + (1/m)a_m∂_rδ`,
`∂ˢU_{−m} ∋ ˢT_{−m−1} + (1/m)a_m∂_rδ`. -/
theorem dirac_signumU_neg (hm : 0 < m) :
    (m : ℂ) • signumT m (-(m : ℂ) - 1) + ((sphereArea m / m : ℝ) : ℂ) • radialDerivDelta m ∈
        signumPartnerSet radialDiracD (signumU m (-(m : ℂ))) ∧
      -((m : ℂ) - 1) • signumT m (-(m : ℂ) - 1) ∈
        signumPartnerSet angularDiracPartnerD (signumU m (-(m : ℂ))) ∧
      sDirac (signumU m (-(m : ℂ))) =
        (m : ℂ) • signumT m (-(m : ℂ) - 1) + ((sphereArea m / m : ℝ) : ℂ) • radialDerivDelta m ∧
      signumT m (-(m : ℂ) - 1) + ((sphereArea m / m : ℝ) : ℂ) • radialDerivDelta m ∈
        sDiracClass (signumU m (-(m : ℂ))) := by
  refine ⟨(radialDeriv_distT_signumU_neg hm).2.2, (angular_distT_signumU _).2.2, ?_, ?_⟩
  · rw [← vee_distT, sDirac_vee, (dirac_distT_neg hm).2.2.1, map_sub, map_smul, map_smul,
      vee_distU, radialDerivDelta, omegaD]
    match_scalars <;> scalar_close
  · refine Set.mem_of_eq_of_mem ?_ (vee_distT (m := m) _ ▸
      vee_mem_signumPartnerSet (dirac_distT_neg hm).2.2.2)
    rw [map_sub, map_neg, map_smul, vee_distU, radialDerivDelta, omegaD]
    match_scalars <;> scalar_close

/-- **[Bra24a, (59)–(62)]**, `λ = −m − 2l`: `(ω∂_r)T_{−m−2l} ∋ −(m + 2l)U_{−m−2l−1} +
(−1)^{l+1} a_m/C(m, l) ∂^{2l+1}δ`, `(r⁻¹∂_ω)T_{−m−2l} ∋ 0`, `∂T_{−m−2l}` by (9), and
`DT_{−m−2l} ∋ −(2l + 1)U_{−m−2l−1} + (−1)^{l+1} a_m/C(m, l) ∂^{2l+1}δ`. -/
theorem dirac_distT_exceptional (hm : 0 < m) (l : ℕ) :
    -((m : ℂ) + 2 * l) • distU m (-(m : ℂ) - 2 * l - 1) +
          (((-1) ^ (l + 1) * sphereArea m / cmlCoeff m l : ℝ) : ℂ) • diracDeltaPow m (2 * l + 1) ∈
        radialDiracD (distT m (-(m : ℂ) - 2 * l)) ∧
      (0 : CliffordDist m) ∈ angularDiracD (distT m (-(m : ℂ) - 2 * l)) ∧
      diracD (distT m (-(m : ℂ) - 2 * l)) =
        -((m : ℂ) + 2 * l) • distU m (-(m : ℂ) - 2 * l - 1) +
          (((-1) ^ (l + 1) * sphereArea m / cmlCoeff m l : ℝ) : ℂ) • diracDeltaPow m (2 * l + 1) ∧
      -(2 * (l : ℂ) + 1) • distU m (-(m : ℂ) - 2 * l - 1) +
          (((-1) ^ (l + 1) * sphereArea m / cmlCoeff m l : ℝ) : ℂ) • diracDeltaPow m (2 * l + 1) ∈
        signumDiracD (distT m (-(m : ℂ) - 2 * l)) := by
  refine ⟨mem_radialDiracD_distT_exceptional hm l, zero_mem_angularDiracD_distT _,
    diracD_distT_exceptional hm l, ?_⟩
  rw [signumDiracD, mem_divX, map_add, map_smul, map_smul, vecMulD_distU, sub_add_cancel,
    vecMulD_diracDeltaPow_odd, eulerD_distT_exceptional hm, gammaD_distT]
  have hC : (cmlCoeff m l : ℂ) ≠ 0 := by exact_mod_cast cmlCoeff_ne_zero hm l
  match_scalars <;> scalar_close

/-- **[Bra24a, (63)–(66)]**, `λ = −m − 2l`: `(ω∂_r)ˢU_{−m−2l} ∋ (m + 2l)ˢT_{−m−2l−1} +
(−1)^{l+1} a_m/C(m, l) ω∂^{2l+1}δ`, `(r⁻¹∂_ω)ˢU_{−m−2l} ∋ −(m − 1)ˢT_{−m−2l−1}`, `DˢU_{−m−2l}`
by §8.2, and `∂ˢU_{−m−2l} ∋ (2l + 1)ˢT_{−m−2l−1} + (−1)^{l+1} a_m/C(m, l) ω∂^{2l+1}δ`. -/
theorem dirac_signumU_exceptional (hm : 0 < m) (l : ℕ) :
    ((m : ℂ) + 2 * l) • signumT m (-(m : ℂ) - 2 * l - 1) +
          (((-1) ^ (l + 1) * sphereArea m / cmlCoeff m l : ℝ) : ℂ) •
            omegaD (diracDeltaPow m (2 * l + 1)) ∈
        signumPartnerSet radialDiracD (signumU m (-(m : ℂ) - 2 * l)) ∧
      -((m : ℂ) - 1) • signumT m (-(m : ℂ) - 2 * l - 1) ∈
        signumPartnerSet angularDiracPartnerD (signumU m (-(m : ℂ) - 2 * l)) ∧
      sDirac (signumU m (-(m : ℂ) - 2 * l)) =
        ((m : ℂ) + 2 * l) • signumT m (-(m : ℂ) - 2 * l - 1) +
          (((-1) ^ (l + 1) * sphereArea m / cmlCoeff m l : ℝ) : ℂ) •
            omegaD (diracDeltaPow m (2 * l + 1)) ∧
      (2 * (l : ℂ) + 1) • signumT m (-(m : ℂ) - 2 * l - 1) +
          (((-1) ^ (l + 1) * sphereArea m / cmlCoeff m l : ℝ) : ℂ) •
            omegaD (diracDeltaPow m (2 * l + 1)) ∈
        sDiracClass (signumU m (-(m : ℂ) - 2 * l)) := by
  refine ⟨(radialDeriv_distT_signumU_exceptional hm l).2.2, (angular_distT_signumU _).2.2,
    sDirac_signumU_exceptional hm l, ?_⟩
  refine Set.mem_of_eq_of_mem ?_ (vee_distT (m := m) _ ▸
    vee_mem_signumPartnerSet (dirac_distT_exceptional hm l).2.2.2)
  rw [map_add, map_smul, map_smul, vee_distU, omegaD]
  match_scalars <;> scalar_close

/-- **[Bra24a, (67)–(70)]**, `λ ∉ {−m + 1, −m − 1, …}`: `(ω∂_r)U_λ ∋ −λT_{λ−1}`,
`(r⁻¹∂_ω)U_λ ∋ −(m − 1)T_{λ−1}`, `∂U_λ = −(λ + m − 1)T_{λ−1}`, `DU_λ ∋ −λT_{λ−1}`. -/
theorem dirac_distU {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l + 1) :
    -s • distT m (s - 1) ∈ radialDiracD (distU m s) ∧
      -((m : ℂ) - 1) • distT m (s - 1) ∈ angularDiracD (distU m s) ∧
      diracD (distU m s) = -(s + m - 1) • distT m (s - 1) ∧
      -s • distT m (s - 1) ∈ signumDiracD (distU m s) :=
  ⟨neg_smul_distT_mem_radialDiracD_distU hs, neg_smul_distT_mem_angularDiracD_distU s,
    diracD_distU hs, neg_smul_distT_mem_signumDiracD_distU hs⟩

/-- **[Bra24a, (71)–(74)]**, `λ ∉ {−m + 1, −m − 1, …}`: `(ω∂_r)ˢT_λ ∋ λˢU_{λ−1}`,
`(r⁻¹∂_ω)ˢT_λ ∋ 0`, `DˢT_λ = (λ + m − 1)ˢU_{λ−1}`, `∂ˢT_λ ∋ λˢU_{λ−1}`. -/
theorem dirac_signumT {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l + 1) :
    s • signumU m (s - 1) ∈ signumPartnerSet radialDiracD (signumT m s) ∧
      (0 : CliffordSignum m) ∈ signumPartnerSet angularDiracPartnerD (signumT m s) ∧
      sDirac (signumT m s) = (s + m - 1) • signumU m (s - 1) ∧
      s • signumU m (s - 1) ∈ sDiracClass (signumT m s) := by
  refine ⟨(radialDeriv_distU_signumT hs).2.2, (angular_distU_signumT s).2.2.2,
    sDirac_signumT hs, ?_⟩
  rw [sDiracClass, signumT_eq_vee]
  refine Set.mem_of_eq_of_mem ?_
    (vee_mem_signumPartnerSet (neg_mem_signumDiracD_neg (neg_smul_distT_mem_signumDiracD_distU hs)))
  rw [neg_smul, neg_neg, map_smul, vee_distT]

/-- **[Bra24a, (75)–(78)] at `ℓ = l + 1`**: `(ω∂_r)U_{−m−2l−1} ∋ (m + 2l + 1)T_{−m−2l−2} +
(−1)ˡ(m + 2l + 2)/C(m, l + 1) a_m∂^{2l+2}δ`, `(r⁻¹∂_ω)U_{−m−2l−1} ∋ −(m − 1)T_{−m−2l−2}`,
`∂U_{−m−2l−1}` by (10), and `DU_{−m−2l−1}` contains the same value as `(ω∂_r)U_{−m−2l−1}`. -/
theorem dirac_distU_exceptional (hm : 0 < m) (l : ℕ) :
    ((m : ℂ) + 2 * l + 1) • distT m (-(m : ℂ) - 2 * l - 2) +
          (((-1) ^ l * (m + 2 * l + 2) * sphereArea m / cmlCoeff m (l + 1) : ℝ) : ℂ) •
            diracDeltaPow m (2 * l + 2) ∈
        radialDiracD (distU m (-(m : ℂ) - 2 * l - 1)) ∧
      -((m : ℂ) - 1) • distT m (-(m : ℂ) - 2 * l - 2) ∈
        angularDiracD (distU m (-(m : ℂ) - 2 * l - 1)) ∧
      diracD (distU m (-(m : ℂ) - 2 * l - 1)) =
        (2 * (l : ℂ) + 2) • distT m (-(m : ℂ) - 2 * l - 2) +
          (((-1) ^ l * (m + 2 * l + 2) * sphereArea m / cmlCoeff m (l + 1) : ℝ) : ℂ) •
            diracDeltaPow m (2 * l + 2) ∧
      ((m : ℂ) + 2 * l + 1) • distT m (-(m : ℂ) - 2 * l - 2) +
          (((-1) ^ l * (m + 2 * l + 2) * sphereArea m / cmlCoeff m (l + 1) : ℝ) : ℂ) •
            diracDeltaPow m (2 * l + 2) ∈
        signumDiracD (distU m (-(m : ℂ) - 2 * l - 1)) := by
  have h := mem_radialDiracD_distU_exceptional hm l
  have hB := neg_smul_distT_mem_angularDiracD_distU (m := m) (-(m : ℂ) - 2 * l - 1)
  rw [show -(m : ℂ) - 2 * l - 1 - 1 = -(m : ℂ) - 2 * l - 2 by ring] at hB
  refine ⟨h, hB, diracD_distU_exceptional hm l, ?_⟩
  rw [signumDiracD, mem_divX, mem_divX.1 h, gammaD_distU]
  module

/-- **[Bra24a, (79)–(82)] at `ℓ = l + 1`**: `(ω∂_r)ˢT_{−m−2l−1} ∋ −(m + 2l + 1)ˢU_{−m−2l−2} +
(−1)^{l+1}(m + 2l + 2)/C(m, l + 1) a_mω∂^{2l+2}δ`, `(r⁻¹∂_ω)ˢT_{−m−2l−1} ∋ 0`, `DˢT_{−m−2l−1}`
by §8.2, and `∂ˢT_{−m−2l−1}` contains the same value as `(ω∂_r)ˢT_{−m−2l−1}`. -/
theorem dirac_signumT_exceptional (hm : 0 < m) (l : ℕ) :
    -((m : ℂ) + 2 * l + 1) • signumU m (-(m : ℂ) - 2 * l - 2) +
          (((-1) ^ (l + 1) * (m + 2 * l + 2) * sphereArea m / cmlCoeff m (l + 1) : ℝ) : ℂ) •
            omegaD (diracDeltaPow m (2 * l + 2)) ∈
        signumPartnerSet radialDiracD (signumT m (-(m : ℂ) - 2 * l - 1)) ∧
      (0 : CliffordSignum m) ∈
        signumPartnerSet angularDiracPartnerD (signumT m (-(m : ℂ) - 2 * l - 1)) ∧
      sDirac (signumT m (-(m : ℂ) - 2 * l - 1)) =
        -(2 * (l : ℂ) + 2) • signumU m (-(m : ℂ) - 2 * l - 2) +
          (((-1) ^ (l + 1) * (m + 2 * l + 2) * sphereArea m / cmlCoeff m (l + 1) : ℝ) : ℂ) •
            omegaD (diracDeltaPow m (2 * l + 2)) ∧
      -((m : ℂ) + 2 * l + 1) • signumU m (-(m : ℂ) - 2 * l - 2) +
          (((-1) ^ (l + 1) * (m + 2 * l + 2) * sphereArea m / cmlCoeff m (l + 1) : ℝ) : ℂ) •
            omegaD (diracDeltaPow m (2 * l + 2)) ∈
        sDiracClass (signumT m (-(m : ℂ) - 2 * l - 1)) := by
  refine ⟨(radialDeriv_distU_signumT_exceptional hm l).2.2, (angular_distU_signumT _).2.2.2,
    sDirac_signumT_exceptional hm l, ?_⟩
  rw [sDiracClass, signumT_eq_vee]
  refine Set.mem_of_eq_of_mem ?_
    (vee_mem_signumPartnerSet (neg_mem_signumDiracD_neg (dirac_distU_exceptional hm l).2.2.2))
  rw [map_neg, map_add, map_smul, map_smul, vee_distT, omegaD]
  match_scalars <;> scalar_close

/-- **[Bra24a, §8.8]**, `λ = −m + 1` before the choice of constants: for all `c₁`, `c₂`, `c*`,
`(ω∂_r)U_{−m+1} ∋ (m − 1)T_{−m} + δc₁`, `(r⁻¹∂_ω)U_{−m+1} ∋ −(m − 1)T_{−m} + δc₂`,
`∂U_{−m+1} = −a_mδ`, `DU_{−m+1} ∋ (m − 1)T_{−m} + δc*`, and `(ω∂_r)ˢT_{−m+1} ∋ −(m − 1)ˢU_{−m} −
ωδc₁`, `(r⁻¹∂_ω)ˢT_{−m+1} ∋ 0`, `DˢT_{−m+1} = a_mωδ`, `∂ˢT_{−m+1} ∋ −(m − 1)ˢU_{−m} − ωδc*`. -/
theorem dirac_distU_signumT_one_sub (hm : 0 < m) (c₁ c₂ c : ComplexClifford m) :
    ((m : ℂ) - 1) • distT m (-(m : ℂ)) + rmulD c₁ (deltaD m) ∈ radialDiracD (distU m (1 - m)) ∧
      -((m : ℂ) - 1) • distT m (-(m : ℂ)) + rmulD c₂ (deltaD m) ∈
        angularDiracD (distU m (1 - m)) ∧
      diracD (distU m (1 - m)) = -((sphereArea m : ℝ) : ℂ) • deltaD m ∧
      ((m : ℂ) - 1) • distT m (-(m : ℂ)) + rmulD c (deltaD m) ∈ signumDiracD (distU m (1 - m)) ∧
      -((m : ℂ) - 1) • signumU m (-(m : ℂ)) - omegaD (rmulD c₁ (deltaD m)) ∈
        signumPartnerSet radialDiracD (signumT m (1 - m)) ∧
      (0 : CliffordSignum m) ∈ signumPartnerSet angularDiracPartnerD (signumT m (1 - m)) ∧
      sDirac (signumT m (1 - m)) = ((sphereArea m : ℝ) : ℂ) • omegaD (deltaD m) ∧
      -((m : ℂ) - 1) • signumU m (-(m : ℂ)) - omegaD (rmulD c (deltaD m)) ∈
        sDiracClass (signumT m (1 - m)) := by
  have hD : ∀ c : ComplexClifford m,
      ((m : ℂ) - 1) • distT m (-(m : ℂ)) + rmulD c (deltaD m) ∈ signumDiracD (distU m (1 - m)) := by
    intro c
    refine add_deltaD_mem_divX ?_ c
    rw [mem_divX, map_smul, vecMulD_distT, show -(m : ℂ) + 1 = 1 - m by ring,
      eulerD_distU_one_sub hm, gammaD_distU]
    module
  refine ⟨mem_radialDiracD_distU_one_sub hm c₁, mem_angularDiracD_distU_one_sub c₂,
    diracD_distU_one_sub, hD c, (radialDeriv_distU_signumT_one_sub hm c₁).2.2,
    (angular_distU_signumT _).2.2.2, sDirac_signumT_one_sub, ?_⟩
  rw [sDiracClass, signumT_eq_vee]
  refine Set.mem_of_eq_of_mem ?_ (vee_mem_signumPartnerSet (neg_mem_signumDiracD_neg (hD c)))
  rw [map_neg, map_add, map_smul, vee_distT, omegaD]; module

/-! ### Definition 12: fixing the constants, `c* = c₁ = −a_m`, `c₂ = 0` -/

variable (m) in
/-- **[Bra24a, Definition 12, (83), (86)]**: the chosen value `(ω∂_r)U_{−m+1} = DU_{−m+1} =
(m − 1)T_{−m} − a_mδ`, i.e. `c* = c₁ = −a_m`. -/
def radialDiracUOneSub : CliffordDist m :=
  ((m : ℂ) - 1) • distT m (-(m : ℂ)) - ((sphereArea m : ℝ) : ℂ) • deltaD m

variable (m) in
/-- **[Bra24a, Definition 12, (84)]**: the chosen value `(r⁻¹∂_ω)U_{−m+1} = −(m − 1)T_{−m}`,
i.e. `c₂ = 0`. -/
def angularDiracUOneSub : CliffordDist m := -((m : ℂ) - 1) • distT m (-(m : ℂ))

variable (m) in
/-- **[Bra24a, Definition 12, (87), (90)]**: the chosen value `(ω∂_r)ˢT_{−m+1} = ∂ˢT_{−m+1} =
−(m − 1)ˢU_{−m} + a_mωδ`. -/
def sRadialDiracTOneSub : CliffordSignum m :=
  -((m : ℂ) - 1) • signumU m (-(m : ℂ)) + ((sphereArea m : ℝ) : ℂ) • omegaD (deltaD m)

theorem rmulD_neg_sphereArea_deltaD :
    rmulD (-((sphereArea m : ℝ) : ℂ) • (1 : ComplexClifford m)) (deltaD m) =
      -(((sphereArea m : ℝ) : ℂ) • deltaD m) := by
  rw [rmulD_smul_deltaD, rmulD_one, neg_smul]

/-- **[Bra24a, Definition 12, (83)–(86)]**: the chosen values are representatives,
`(ω∂_r)U_{−m+1} ∋ (m − 1)T_{−m} − a_mδ`, `(r⁻¹∂_ω)U_{−m+1} ∋ −(m − 1)T_{−m}`, `∂U_{−m+1} = −a_mδ`,
`DU_{−m+1} ∋ (m − 1)T_{−m} − a_mδ`, and they satisfy the entanglement condition (42):
`(ω∂_r)U_{−m+1} + (r⁻¹∂_ω)U_{−m+1} = ∂U_{−m+1}`. -/
theorem mem_diracClasses_distU_one_sub (hm : 0 < m) :
    radialDiracUOneSub m ∈ radialDiracD (distU m (1 - m)) ∧
      angularDiracUOneSub m ∈ angularDiracD (distU m (1 - m)) ∧
      diracD (distU m (1 - m)) = -((sphereArea m : ℝ) : ℂ) • deltaD m ∧
      radialDiracUOneSub m ∈ signumDiracD (distU m (1 - m)) ∧
      radialDiracUOneSub m + angularDiracUOneSub m = diracD (distU m (1 - m)) := by
  have h := dirac_distU_signumT_one_sub hm (-((sphereArea m : ℝ) : ℂ) • 1) 0
    (-((sphereArea m : ℝ) : ℂ) • 1)
  rw [rmulD_neg_sphereArea_deltaD, ← sub_eq_add_neg] at h
  refine ⟨h.1, ?_, diracD_distU_one_sub, h.2.2.2.1, ?_⟩
  · have := h.2.1
    rwa [show rmulD (0 : ComplexClifford m) (deltaD m) = 0 by ext φ; simp, add_zero] at this
  · rw [radialDiracUOneSub, angularDiracUOneSub, diracD_distU_one_sub]; module

/-- **[Bra24a, Definition 12, (87)–(90)]**: `(ω∂_r)ˢT_{−m+1} ∋ −(m − 1)ˢU_{−m} + a_mωδ`,
`(r⁻¹∂_ω)ˢT_{−m+1} ∋ 0`, `DˢT_{−m+1} = a_mωδ`, `∂ˢT_{−m+1} ∋ −(m − 1)ˢU_{−m} + a_mωδ`; the chosen
value is the signum-associate of (83). -/
theorem mem_diracClasses_signumT_one_sub (hm : 0 < m) :
    sRadialDiracTOneSub m ∈ signumPartnerSet radialDiracD (signumT m (1 - m)) ∧
      (0 : CliffordSignum m) ∈ signumPartnerSet angularDiracPartnerD (signumT m (1 - m)) ∧
      sDirac (signumT m (1 - m)) = ((sphereArea m : ℝ) : ℂ) • omegaD (deltaD m) ∧
      sRadialDiracTOneSub m ∈ sDiracClass (signumT m (1 - m)) ∧
      sRadialDiracTOneSub m = vee (-radialDiracUOneSub m) := by
  have h := dirac_distU_signumT_one_sub hm (-((sphereArea m : ℝ) : ℂ) • 1) 0
    (-((sphereArea m : ℝ) : ℂ) • 1)
  have he : -((m : ℂ) - 1) • signumU m (-(m : ℂ)) -
      omegaD (rmulD (-((sphereArea m : ℝ) : ℂ) • (1 : ComplexClifford m)) (deltaD m)) =
      sRadialDiracTOneSub m := by
    rw [rmulD_neg_sphereArea_deltaD, sRadialDiracTOneSub, omegaD, omegaD, map_neg, map_smul]
    module
  rw [he] at h
  refine ⟨h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2, ?_⟩
  rw [sRadialDiracTOneSub, radialDiracUOneSub, map_neg, map_sub, map_smul, map_smul, vee_distT,
    omegaD]
  module

/-- **[Bra24a, Remark 8]**, the direct proof of (90): `⟨ωφ, ∂ˢT_{−m+1}⟩ =
(m − 1)⟨r⁻¹φ, ˢT_{−m+1}⟩ − ⟨ω∂φ, ˢT_{−m+1}⟩`, where the first term is
`(m − 1)⟨φ, x⁻¹U_{−m+1}⟩ = (m − 1)⟨φ, T_{−m}⟩` and the second `⟨φ, ∂U_{−m+1}⟩ = −a_m⟨φ, δ⟩`;
together `⟨ωφ, −(m − 1)ˢU_{−m} + a_mωδ⟩`, a value of `∂ˢT_{−m+1}`. -/
theorem sRadialDiracTOneSub_apply_mem_sDiracClass (hm : 0 < m) :
    distT m (-(m : ℂ)) ∈ divX (distU m (1 - m)) ∧
      (∀ φ : 𝓓(euclideanOpens m, ℝ), sRadialDiracTOneSub m φ =
        ((m : ℂ) - 1) • distT m (-(m : ℂ)) φ + diracD (distU m (1 - m)) φ) ∧
      sRadialDiracTOneSub m ∈ sDiracClass (signumT m (1 - m)) := by
  refine ⟨by rw [mem_divX, vecMulD_distT, show -(m : ℂ) + 1 = 1 - m by ring], fun φ => ?_,
    (mem_diracClasses_signumT_one_sub hm).2.2.2.1⟩
  rw [diracD_distU_one_sub, sRadialDiracTOneSub, ← vee_distT]
  simp only [CliffordSignum.add_apply, CliffordSignum.smul_apply, vee_apply, omegaD_apply,
    LinearMap.smul_apply]
  module

/-! ### The operator `Z` on `T_λ`, `U_λ` and `Δ` on `ˢT_λ`, `ˢU_λ` -/

/-- **[Bra24a, (91)]**, `λ ∉ {−m + 2, −m, …}`: `ZT_λ = −D(DT_λ) ∋ (λ − 1)(λ + m − 1)T_{λ−2}`,
through `DT_λ ∋ (λ + m − 1)U_{λ−1}` and `D((λ + m − 1)U_{λ−1}) ∋ −(λ − 1)(λ + m − 1)T_{λ−2}`. -/
theorem signumLapD_distT {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l + 2) :
    (s + m - 1) • distU m (s - 1) ∈ signumDiracD (distT m s) ∧
      -((s - 1) * (s + m - 1)) • distT m (s - 2) ∈ signumDiracD ((s + m - 1) • distU m (s - 1)) ∧
      ((s - 1) * (s + m - 1)) • distT m (s - 2) ∈ signumLapD (distT m s) := by
  have hs' : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l := fun l he =>
    hs (l + 1) (by rw [he]; push_cast; ring)
  have hU : ∀ l : ℕ, s - 1 ≠ -(m : ℂ) - 2 * l + 1 := fun l he =>
    hs l (by linear_combination he)
  have h1 := smul_distU_mem_signumDiracD_distT hs'
  have h2 : -((s - 1) * (s + m - 1)) • distT m (s - 2) ∈
      signumDiracD ((s + m - 1) • distU m (s - 1)) := by
    rw [signumDiracD, mem_divX, map_smul, vecMulD_distT, show s - 2 + 1 = s - 1 by ring,
      map_smul, map_smul, eulerD_distU hU, gammaD_distU]
    module
  exact ⟨h1, h2, _, h1, by rw [← neg_smul]; exact h2⟩

/-- **[Bra24a, (92)]**, `λ ∉ {−m + 2, −m, …}`: `ΔˢU_λ ∋ (λ − 1)(λ + m − 1)ˢU_{λ−2}`. -/
theorem sLapClass_signumU {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l + 2) :
    ((s - 1) * (s + m - 1)) • signumU m (s - 2) ∈ sLapClass (signumU m s) := by
  refine Set.mem_of_eq_of_mem ?_ (vee_distT (m := m) _ ▸
    vee_mem_signumPartnerSet (signumLapD_distT hs).2.2)
  rw [map_smul, vee_distT]

/-- **[Bra24a, (93)]**: `ZT_{−m+2} ∋ −(m − 1)T_{−m} + a_mδ`, through `DT_{−m+2} ∋ U_{−m+1}` and
`DU_{−m+1} ∋ (m − 1)T_{−m} − a_mδ` (Definition 12). -/
theorem signumLapD_distT_two_sub (hm : 0 < m) :
    distU m (1 - m) ∈ signumDiracD (distT m (2 - m)) ∧
      radialDiracUOneSub m ∈ signumDiracD (distU m (1 - m)) ∧
      -((m : ℂ) - 1) • distT m (-(m : ℂ)) + ((sphereArea m : ℝ) : ℂ) • deltaD m ∈
        signumLapD (distT m (2 - m)) := by
  have h1 := smul_distU_mem_signumDiracD_distT (m := m) (s := 2 - m) ClassicalAnalysis.two_sub_ne_exceptional
  rw [show (2 : ℂ) - m + m - 1 = 1 by ring, one_smul, show (2 : ℂ) - m - 1 = 1 - m by ring] at h1
  have h2 := (mem_diracClasses_distU_one_sub hm).2.2.2.1
  refine ⟨h1, h2, _, h1, Set.mem_of_eq_of_mem ?_ h2⟩
  rw [radialDiracUOneSub]; module

/-- **[Bra24a, (94)]**: `ΔˢU_{−m+2} ∋ −(m − 1)ˢU_{−m} + a_mωδ`. -/
theorem sLapClass_signumU_two_sub (hm : 0 < m) :
    -((m : ℂ) - 1) • signumU m (-(m : ℂ)) + ((sphereArea m : ℝ) : ℂ) • omegaD (deltaD m) ∈
      sLapClass (signumU m (2 - m)) := by
  refine Set.mem_of_eq_of_mem ?_ (vee_distT (m := m) _ ▸
    vee_mem_signumPartnerSet (signumLapD_distT_two_sub hm).2.2)
  rw [map_add, map_smul, map_smul, vee_distT, omegaD]

/-- **[Bra24a, (95)]**: `ZT_{−m} ∋ (m + 1)T_{−m−2} + (m + 2)/(2m) a_m∂²δ`, through
`DT_{−m} ∋ −U_{−m−1} − (1/m)a_m∂δ` (54). -/
theorem signumLapD_distT_neg (hm : 0 < m) :
    -distU m (-(m : ℂ) - 1) - ((sphereArea m / m : ℝ) : ℂ) • diracDeltaPow m 1 ∈
        signumDiracD (distT m (-(m : ℂ))) ∧
      -(((m : ℂ) + 1) • distT m (-(m : ℂ) - 2) +
          (((m + 2) / (2 * m) * sphereArea m : ℝ) : ℂ) • diracDeltaPow m 2) ∈
        signumDiracD (-distU m (-(m : ℂ) - 1) - ((sphereArea m / m : ℝ) : ℂ) • diracDeltaPow m 1) ∧
      ((m : ℂ) + 1) • distT m (-(m : ℂ) - 2) +
          (((m + 2) / (2 * m) * sphereArea m : ℝ) : ℂ) • diracDeltaPow m 2 ∈
        signumLapD (distT m (-(m : ℂ))) := by
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have h1 := (dirac_distT_neg hm).2.2.2
  have hE := eulerD_distU_exceptional hm (m := m) 0
  simp only [Nat.cast_zero, mul_zero, sub_zero, add_zero, zero_add, pow_one] at hE
  rw [cmlCoeff_zero hm] at hE
  have hd := vecMulD_diracDeltaPow_even (m := m) 0
  simp only [Nat.cast_zero, mul_zero, zero_add] at hd
  have hg := gammaD_diracDeltaPow_odd (m := m) 0
  simp only [mul_zero, zero_add] at hg
  have h2 : -(((m : ℂ) + 1) • distT m (-(m : ℂ) - 2) +
      (((m + 2) / (2 * m) * sphereArea m : ℝ) : ℂ) • diracDeltaPow m 2) ∈
      signumDiracD
        (-distU m (-(m : ℂ) - 1) - ((sphereArea m / m : ℝ) : ℂ) • diracDeltaPow m 1) := by
    rw [signumDiracD, mem_divX]
    simp only [map_neg, map_add, map_sub, map_smul]
    rw [vecMulD_distT, show -(m : ℂ) - 2 + 1 = -(m : ℂ) - 1 by ring, hd, hE,
      eulerD_diracDeltaPow, gammaD_distU, hg]
    match_scalars <;> scalar_close
  exact ⟨h1, h2, _, h1, h2⟩

/-- **[Bra24a, (96)]**: `ΔˢU_{−m} ∋ (m + 1)ˢU_{−m−2} + (m + 2)/(2m) a_mω∂²δ`. -/
theorem sLapClass_signumU_neg (hm : 0 < m) :
    ((m : ℂ) + 1) • signumU m (-(m : ℂ) - 2) +
        (((m + 2) / (2 * m) * sphereArea m : ℝ) : ℂ) • omegaD (diracDeltaPow m 2) ∈
      sLapClass (signumU m (-(m : ℂ))) := by
  refine Set.mem_of_eq_of_mem ?_ (vee_distT (m := m) _ ▸
    vee_mem_signumPartnerSet (signumLapD_distT_neg hm).2.2)
  rw [map_add, map_smul, map_smul, vee_distT, omegaD]

/-- **[Bra24a, (97)]**: `ZT_{−m−2l} ∋ (m + 2l + 1)(2l + 1)T_{−m−2l−2} +
(−1)ˡ(m + 4l + 2)(m + 2l + 2)/C(m, l + 1) a_m∂^{2l+2}δ`, through (62). -/
theorem signumLapD_distT_exceptional (hm : 0 < m) (l : ℕ) :
    let S : CliffordDist m := -(2 * (l : ℂ) + 1) • distU m (-(m : ℂ) - 2 * l - 1) +
      (((-1) ^ (l + 1) * sphereArea m / cmlCoeff m l : ℝ) : ℂ) • diracDeltaPow m (2 * l + 1)
    let R : CliffordDist m :=
      (((m : ℂ) + 2 * l + 1) * (2 * l + 1)) • distT m (-(m : ℂ) - 2 * l - 2) +
        (((-1) ^ l * (m + 4 * l + 2) * (m + 2 * l + 2) * sphereArea m / cmlCoeff m (l + 1) : ℝ) :
          ℂ) • diracDeltaPow m (2 * l + 2)
    S ∈ signumDiracD (distT m (-(m : ℂ) - 2 * l)) ∧ -R ∈ signumDiracD S ∧
      R ∈ signumLapD (distT m (-(m : ℂ) - 2 * l)) := by
  intro S R
  have hC : (cmlCoeff m l : ℂ) ≠ 0 := by exact_mod_cast cmlCoeff_ne_zero hm l
  have h2 : (m : ℂ) + 2 * l + 2 ≠ 0 := by
    have : (0 : ℝ) < m + 2 * l + 2 := by positivity
    exact_mod_cast this.ne'
  have h3 : (l : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero l)
  have h1 : S ∈ signumDiracD (distT m (-(m : ℂ) - 2 * l)) := (dirac_distT_exceptional hm l).2.2.2
  have hR : -R ∈ signumDiracD S := by
    simp only [S, R, signumDiracD, mem_divX, map_neg, map_add, map_smul]
    rw [vecMulD_distT, show -(m : ℂ) - 2 * l - 2 + 1 = -(m : ℂ) - 2 * l - 1 by ring,
      vecMulD_diracDeltaPow_even, eulerD_distU_exceptional hm, eulerD_diracDeltaPow, gammaD_distU,
      gammaD_diracDeltaPow_odd, cmlCoeff_succ hm]
    match_scalars <;> first | scalar_close | (rw [eq_comm]; field_simp; ring)
  exact ⟨h1, hR, _, h1, hR⟩

/-- **[Bra24a, (98)]**: `ΔˢU_{−m−2l} ∋ (m + 2l + 1)(2l + 1)ˢU_{−m−2l−2} +
(−1)ˡ(m + 4l + 2)(m + 2l + 2)/C(m, l + 1) a_mω∂^{2l+2}δ`. -/
theorem sLapClass_signumU_exceptional (hm : 0 < m) (l : ℕ) :
    (((m : ℂ) + 2 * l + 1) * (2 * l + 1)) • signumU m (-(m : ℂ) - 2 * l - 2) +
        (((-1) ^ l * (m + 4 * l + 2) * (m + 2 * l + 2) * sphereArea m / cmlCoeff m (l + 1) : ℝ) :
          ℂ) • omegaD (diracDeltaPow m (2 * l + 2)) ∈
      sLapClass (signumU m (-(m : ℂ) - 2 * l)) := by
  refine Set.mem_of_eq_of_mem ?_ (vee_distT (m := m) _ ▸
    vee_mem_signumPartnerSet (signumLapD_distT_exceptional hm l).2.2)
  rw [map_add, map_smul, map_smul, vee_distT, omegaD]

/-- **[Bra24a, (99)]**, `λ ∉ {−m + 1, −m − 1, …}`: `ZU_λ ∋ λ(λ + m − 2)U_{λ−2}`, through
`DU_λ ∋ −λT_{λ−1}` (70). -/
theorem signumLapD_distU {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l + 1) :
    -s • distT m (s - 1) ∈ signumDiracD (distU m s) ∧
      -(s * (s + m - 2)) • distU m (s - 2) ∈ signumDiracD (-s • distT m (s - 1)) ∧
      (s * (s + m - 2)) • distU m (s - 2) ∈ signumLapD (distU m s) := by
  have hT : ∀ l : ℕ, s - 1 ≠ -(m : ℂ) - 2 * l := fun l he => hs l (by linear_combination he)
  have h1 := neg_smul_distT_mem_signumDiracD_distU hs
  have h2 : -(s * (s + m - 2)) • distU m (s - 2) ∈ signumDiracD (-s • distT m (s - 1)) := by
    rw [signumDiracD, mem_divX, map_smul, vecMulD_distU, show s - 2 + 1 = s - 1 by ring,
      map_smul, map_smul, eulerD_distT hT, gammaD_distT]
    module
  exact ⟨h1, h2, _, h1, by rw [← neg_smul]; exact h2⟩

/-- **[Bra24a, (100)]**, `λ ∉ {−m + 1, −m − 1, …}`: `ΔˢT_λ ∋ λ(λ + m − 2)ˢT_{λ−2}`. -/
theorem sLapClass_signumT {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l + 1) :
    (s * (s + m - 2)) • signumT m (s - 2) ∈ sLapClass (signumT m s) := by
  rw [sLapClass, signumT_eq_vee]
  refine Set.mem_of_eq_of_mem ?_
    (vee_mem_signumPartnerSet (neg_mem_signumLapD_neg (signumLapD_distU hs).2.2))
  rw [map_neg, map_smul, vee_distU]; module

/-- **[Bra24a, (101)]**: `ZU_{−m+1} ∋ (m − 1)U_{−m−1} + a_m∂δ`, through
`DU_{−m+1} ∋ (m − 1)T_{−m} − a_mδ` (Definition 12, (86)). -/
theorem signumLapD_distU_one_sub (hm : 0 < m) :
    radialDiracUOneSub m ∈ signumDiracD (distU m (1 - m)) ∧
      -(((m : ℂ) - 1) • distU m (-(m : ℂ) - 1) + ((sphereArea m : ℝ) : ℂ) • diracDeltaPow m 1) ∈
        signumDiracD (radialDiracUOneSub m) ∧
      ((m : ℂ) - 1) • distU m (-(m : ℂ) - 1) + ((sphereArea m : ℝ) : ℂ) • diracDeltaPow m 1 ∈
        signumLapD (distU m (1 - m)) := by
  have h1 := (mem_diracClasses_distU_one_sub hm).2.2.2.1
  have h2 : -(((m : ℂ) - 1) • distU m (-(m : ℂ) - 1) +
      ((sphereArea m : ℝ) : ℂ) • diracDeltaPow m 1) ∈ signumDiracD (radialDiracUOneSub m) := by
    simp only [radialDiracUOneSub, signumDiracD, mem_divX, map_neg, map_add, map_sub, map_smul]
    rw [vecMulD_distU, sub_add_cancel, vecMulD_diracDeltaPow_one, eulerD_distT_neg hm,
      eulerD_deltaD, gammaD_distT, gammaD_deltaD]
    match_scalars <;> scalar_close
  exact ⟨h1, h2, _, h1, h2⟩

/-- **[Bra24a, (102)]**: `ΔˢT_{−m+1} ∋ (m − 1)ˢT_{−m−1} − a_mω∂δ`. -/
theorem sLapClass_signumT_one_sub (hm : 0 < m) :
    ((m : ℂ) - 1) • signumT m (-(m : ℂ) - 1) -
        ((sphereArea m : ℝ) : ℂ) • omegaD (diracDeltaPow m 1) ∈ sLapClass (signumT m (1 - m)) := by
  rw [sLapClass, signumT_eq_vee]
  refine Set.mem_of_eq_of_mem ?_
    (vee_mem_signumPartnerSet (neg_mem_signumLapD_neg (signumLapD_distU_one_sub hm).2.2))
  rw [map_neg, map_add, map_smul, map_smul, vee_distU, omegaD]; module

/-- **[Bra24a, (103)] at `ℓ = l + 1`**: `ZU_{−m−2l−1} ∋ (m + 2l + 1)(2l + 3)U_{−m−2l−3} +
(−1)^{l+1}(m + 4l + 4)/C(m, l + 1) a_m∂^{2l+3}δ`, through (78). At `ℓ = 0` the source's formula
is (101). -/
theorem signumLapD_distU_exceptional (hm : 0 < m) (l : ℕ) :
    let S : CliffordDist m := ((m : ℂ) + 2 * l + 1) • distT m (-(m : ℂ) - 2 * l - 2) +
      (((-1) ^ l * (m + 2 * l + 2) * sphereArea m / cmlCoeff m (l + 1) : ℝ) : ℂ) •
        diracDeltaPow m (2 * l + 2)
    let R : CliffordDist m :=
      (((m : ℂ) + 2 * l + 1) * (2 * l + 3)) • distU m (-(m : ℂ) - 2 * l - 3) +
        (((-1) ^ (l + 1) * (m + 4 * l + 4) * sphereArea m / cmlCoeff m (l + 1) : ℝ) : ℂ) •
          diracDeltaPow m (2 * l + 3)
    S ∈ signumDiracD (distU m (-(m : ℂ) - 2 * l - 1)) ∧ -R ∈ signumDiracD S ∧
      R ∈ signumLapD (distU m (-(m : ℂ) - 2 * l - 1)) := by
  intro S R
  have hC : (cmlCoeff m (l + 1) : ℂ) ≠ 0 := by exact_mod_cast cmlCoeff_ne_zero hm (l + 1)
  have h2 : (m : ℂ) + 2 * l + 2 ≠ 0 := by
    have : (0 : ℝ) < m + 2 * l + 2 := by positivity
    exact_mod_cast this.ne'
  have hd : vecMulD (diracDeltaPow m (2 * l + 3)) =
      ((m : ℂ) + 2 * l + 2) • diracDeltaPow m (2 * l + 2) := by
    have h := vecMulD_diracDeltaPow_odd (m := m) (l + 1)
    rw [show 2 * (l + 1) + 1 = 2 * l + 3 by ring, show 2 * (l + 1) = 2 * l + 2 by ring] at h
    rw [h]; push_cast; ring_nf
  have h1 : S ∈ signumDiracD (distU m (-(m : ℂ) - 2 * l - 1)) :=
    (dirac_distU_exceptional hm l).2.2.2
  have hR : -R ∈ signumDiracD S := by
    simp only [S, R, signumDiracD, mem_divX, map_neg, map_add, map_smul]
    rw [vecMulD_distU, show -(m : ℂ) - 2 * l - 3 + 1 = -(m : ℂ) - 2 * l - 2 by ring, hd,
      eulerD_distT_exceptional_succ hm, eulerD_diracDeltaPow, gammaD_distT,
      gammaD_diracDeltaPow_two_mul_add_two]
    match_scalars <;> scalar_close
  exact ⟨h1, hR, _, h1, hR⟩

/-- **[Bra24a, (104)] at `ℓ = l + 1`**: `ΔˢT_{−m−2l−1} ∋ (m + 2l + 1)(2l + 3)ˢT_{−m−2l−3} +
(−1)ˡ(m + 4l + 4)/C(m, l + 1) a_mω∂^{2l+3}δ`. -/
theorem sLapClass_signumT_exceptional (hm : 0 < m) (l : ℕ) :
    (((m : ℂ) + 2 * l + 1) * (2 * l + 3)) • signumT m (-(m : ℂ) - 2 * l - 3) +
        (((-1) ^ l * (m + 4 * l + 4) * sphereArea m / cmlCoeff m (l + 1) : ℝ) : ℂ) •
          omegaD (diracDeltaPow m (2 * l + 3)) ∈
      sLapClass (signumT m (-(m : ℂ) - 2 * l - 1)) := by
  rw [sLapClass, signumT_eq_vee]
  refine Set.mem_of_eq_of_mem ?_
    (vee_mem_signumPartnerSet (neg_mem_signumLapD_neg (signumLapD_distU_exceptional hm l).2.2))
  rw [map_neg, map_add, map_smul, map_smul, vee_distU, omegaD]
  match_scalars <;> scalar_close

/-! ## §8.9: `∂_r²`, `r⁻¹∂_r`, `r⁻²Δ*` and `r⁻²Z*`

On signumdistributions `∂_r²`, `r⁻¹∂_r` are the partners `signumPartnerSet radialSecondD`,
`signumPartnerSet radialFirstOverRD`; by the signum-pair `(Δ*, Z*)`, `r⁻²Δ*` on
signumdistributions is `signumPartnerSet zStarOverR2D` and `r⁻²Z*` is
`signumPartnerSet lapBeltramiOverR2D`. -/

theorem neg_mem_divNormSq_neg {S T : CliffordDist m} (h : S ∈ divNormSq T) :
    -S ∈ divNormSq (-T) := by
  rw [mem_divNormSq, map_neg, h]

theorem neg_mem_radialSecondD_neg {S T : CliffordDist m} (h : S ∈ radialSecondD T) :
    -S ∈ radialSecondD (-T) := by
  rw [radialSecondD, mem_divNormSq, map_neg, mem_divNormSq.1 h]
  simp only [map_neg]; abel

theorem neg_mem_radialFirstOverRD_neg {S T : CliffordDist m} (h : S ∈ radialFirstOverRD T) :
    -S ∈ radialFirstOverRD (-T) := by
  rw [radialFirstOverRD, map_neg]; exact neg_mem_divNormSq_neg h

theorem neg_mem_lapBeltramiOverR2D_neg {S T : CliffordDist m} (h : S ∈ lapBeltramiOverR2D T) :
    -S ∈ lapBeltramiOverR2D (-T) := by
  rw [lapBeltramiOverR2D, map_neg]; exact neg_mem_divNormSq_neg h

theorem neg_mem_zStarOverR2D_neg {S T : CliffordDist m} (h : S ∈ zStarOverR2D T) :
    -S ∈ zStarOverR2D (-T) := by
  rw [zStarOverR2D, map_neg]; exact neg_mem_divNormSq_neg h

theorem smul_mem_sRadialDiv {R : CliffordDist m} {S : CliffordSignum m} (h : R ∈ sRadialDiv S)
    (c : ℂ) : c • R ∈ sRadialDiv (c • S) := by
  obtain ⟨Q, hQ, rfl⟩ := h
  exact ⟨c • Q, by rw [map_smul]; exact smul_mem_divX hQ c, by rw [smul_neg]⟩

theorem zero_mem_divNormSq_zero : (0 : CliffordDist m) ∈ divNormSq 0 := by
  rw [mem_divNormSq, map_zero]

/-! ### General `λ` -/

/-- **[Bra24a, §8.9]**, `λ ∉ {−m + 2, −m, …}`: `∂_r²T_λ ∋ λ(λ − 1)T_{λ−2}`, `r⁻¹∂_rT_λ ∋ λT_{λ−2}`,
`r⁻²Δ*T_λ ∋ 0`, `r⁻²Z*T_λ ∋ −(m − 1)T_{λ−2}`, and `∂_r² + (m − 1)r⁻¹∂_r + r⁻²Δ*` gives
`ΔT_λ`, `∂_r² + (m − 1)r⁻¹∂_r + r⁻²Z*` a value of `ZT_λ` [(13), (91)]. -/
theorem lapParts_distT {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l + 2) :
    (s * (s - 1)) • distT m (s - 2) ∈ radialSecondD (distT m s) ∧
      s • distT m (s - 2) ∈ radialFirstOverRD (distT m s) ∧
      (0 : CliffordDist m) ∈ lapBeltramiOverR2D (distT m s) ∧
      -((m : ℂ) - 1) • distT m (s - 2) ∈ zStarOverR2D (distT m s) ∧
      lapD (distT m s) =
        (s * (s - 1)) • distT m (s - 2) + ((m : ℂ) - 1) • s • distT m (s - 2) + 0 ∧
      (s * (s - 1)) • distT m (s - 2) + ((m : ℂ) - 1) • s • distT m (s - 2) +
          -((m : ℂ) - 1) • distT m (s - 2) ∈ signumLapD (distT m s) := by
  have hs' : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l := fun l he =>
    hs (l + 1) (by rw [he]; push_cast; ring)
  have hr : normSqMulD (distT m (s - 2)) = distT m s := by rw [normSqMulD_distT, sub_add_cancel]
  refine ⟨?_, ?_, ?_, ?_, ?_, Set.mem_of_eq_of_mem ?_ (signumLapD_distT hs).2.2⟩
  · rw [radialSecondD, mem_divNormSq, map_smul, hr, eulerD_distT hs', map_smul, eulerD_distT hs']
    module
  · rw [radialFirstOverRD, mem_divNormSq, map_smul, hr, eulerD_distT hs']
  · rw [lapBeltramiOverR2D, (lapBeltramiD_distT_sZStar s).1]; exact zero_mem_divNormSq_zero
  · rw [zStarOverR2D, mem_divNormSq, map_smul, hr, (sLapBeltrami_signumU_zStarD s).2]
  · rw [lapD_distT hs]; module
  · module

/-- **[Bra24a, §8.9]**, `λ ∉ {−m + 1, −m − 1, …}`: `∂_r²U_λ ∋ λ(λ − 1)U_{λ−2}`,
`r⁻¹∂_rU_λ ∋ λU_{λ−2}`,
`r⁻²Δ*U_λ ∋ −(m − 1)U_{λ−2}`, `r⁻²Z*U_λ ∋ 0`, confirming `ΔU_λ` [(14)] and `ZU_λ` [(99)]. -/
theorem lapParts_distU {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l + 1) :
    (s * (s - 1)) • distU m (s - 2) ∈ radialSecondD (distU m s) ∧
      s • distU m (s - 2) ∈ radialFirstOverRD (distU m s) ∧
      -((m : ℂ) - 1) • distU m (s - 2) ∈ lapBeltramiOverR2D (distU m s) ∧
      (0 : CliffordDist m) ∈ zStarOverR2D (distU m s) ∧
      lapD (distU m s) = (s * (s - 1)) • distU m (s - 2) + ((m : ℂ) - 1) • s • distU m (s - 2) +
        -((m : ℂ) - 1) • distU m (s - 2) ∧
      (s * (s - 1)) • distU m (s - 2) + ((m : ℂ) - 1) • s • distU m (s - 2) + 0 ∈
        signumLapD (distU m s) := by
  have hr : normSqMulD (distU m (s - 2)) = distU m s := by rw [normSqMulD_distU, sub_add_cancel]
  refine ⟨?_, ?_, ?_, ?_, ?_, Set.mem_of_eq_of_mem ?_ (signumLapD_distU hs).2.2⟩
  · rw [radialSecondD, mem_divNormSq, map_smul, hr, eulerD_distU hs, map_smul, eulerD_distU hs]
    module
  · rw [radialFirstOverRD, mem_divNormSq, map_smul, hr, eulerD_distU hs]
  · rw [lapBeltramiOverR2D, mem_divNormSq, map_smul, hr, (lapBeltramiD_distU_sZStar s).1]
  · rw [zStarOverR2D, (sLapBeltrami_signumT_zStarD s).2]; exact zero_mem_divNormSq_zero
  · rw [lapD_distU hs]; module
  · module

/-- **[Bra24a, §8.9]**, `λ ∉ {−m + 1, −m − 1, …}`: `∂_r²ˢT_λ ∋ λ(λ − 1)ˢT_{λ−2}`,
`r⁻¹∂_rˢT_λ ∋ λˢT_{λ−2}`, `r⁻²Δ*ˢT_λ ∋ 0`, `r⁻²Z*ˢT_λ ∋ −(m − 1)ˢT_{λ−2}`, confirming
`ΔˢT_λ` [(100)] and `ZˢT_λ` [(21)]. -/
theorem lapParts_signumT {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l + 1) :
    (s * (s - 1)) • signumT m (s - 2) ∈ signumPartnerSet radialSecondD (signumT m s) ∧
      s • signumT m (s - 2) ∈ signumPartnerSet radialFirstOverRD (signumT m s) ∧
      (0 : CliffordSignum m) ∈ signumPartnerSet zStarOverR2D (signumT m s) ∧
      -((m : ℂ) - 1) • signumT m (s - 2) ∈ signumPartnerSet lapBeltramiOverR2D (signumT m s) ∧
      (s * (s - 1)) • signumT m (s - 2) + ((m : ℂ) - 1) • s • signumT m (s - 2) + 0 ∈
        sLapClass (signumT m s) ∧
      sLap (signumT m s) = (s * (s - 1)) • signumT m (s - 2) +
        ((m : ℂ) - 1) • s • signumT m (s - 2) + -((m : ℂ) - 1) • signumT m (s - 2) := by
  obtain ⟨h1, h2, h3, h4, -, -⟩ := lapParts_distU hs
  rw [signumT_eq_vee]
  refine ⟨Set.mem_of_eq_of_mem ?_ (vee_mem_signumPartnerSet (neg_mem_radialSecondD_neg h1)),
    Set.mem_of_eq_of_mem ?_ (vee_mem_signumPartnerSet (neg_mem_radialFirstOverRD_neg h2)),
    Set.mem_of_eq_of_mem ?_ (vee_mem_signumPartnerSet (neg_mem_zStarOverR2D_neg h4)),
    Set.mem_of_eq_of_mem ?_ (vee_mem_signumPartnerSet (neg_mem_lapBeltramiOverR2D_neg h3)),
    ?_, ?_⟩
  · rw [map_neg, map_smul, vee_distU]; module
  · rw [map_neg, map_smul, vee_distU]; module
  · rw [neg_zero, map_zero]
  · rw [map_neg, map_smul, vee_distU]; module
  · rw [← signumT_eq_vee]
    exact Set.mem_of_eq_of_mem (by module) (sLapClass_signumT hs)
  · rw [← signumT_eq_vee, sLap_signumT hs]; module

/-- **[Bra24a, §8.9]**, `λ ∉ {−m + 2, −m, …}`: `∂_r²ˢU_λ ∋ λ(λ − 1)ˢU_{λ−2}`,
`r⁻¹∂_rˢU_λ ∋ λˢU_{λ−2}`, `r⁻²Δ*ˢU_λ ∋ −(m − 1)ˢU_{λ−2}`, `r⁻²Z*ˢU_λ ∋ 0`, confirming
`ZˢU_λ` [(20)] and `ΔˢU_λ` [(92)]. -/
theorem lapParts_signumU {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l + 2) :
    (s * (s - 1)) • signumU m (s - 2) ∈ signumPartnerSet radialSecondD (signumU m s) ∧
      s • signumU m (s - 2) ∈ signumPartnerSet radialFirstOverRD (signumU m s) ∧
      -((m : ℂ) - 1) • signumU m (s - 2) ∈ signumPartnerSet zStarOverR2D (signumU m s) ∧
      (0 : CliffordSignum m) ∈ signumPartnerSet lapBeltramiOverR2D (signumU m s) ∧
      sLap (signumU m s) =
        (s * (s - 1)) • signumU m (s - 2) + ((m : ℂ) - 1) • s • signumU m (s - 2) + 0 ∧
      (s * (s - 1)) • signumU m (s - 2) + ((m : ℂ) - 1) • s • signumU m (s - 2) +
          -((m : ℂ) - 1) • signumU m (s - 2) ∈ sLapClass (signumU m s) := by
  obtain ⟨h1, h2, h3, h4, -, -⟩ := lapParts_distT hs
  have e : ∀ c : ℂ, c • signumU m (s - 2) = vee (c • distT m (s - 2)) := fun c => by
    rw [map_smul, vee_distT]
  rw [← vee_distT]
  refine ⟨e _ ▸ vee_mem_signumPartnerSet h1, e _ ▸ vee_mem_signumPartnerSet h2,
    e _ ▸ vee_mem_signumPartnerSet h4, map_zero (vee (m := m)) ▸ vee_mem_signumPartnerSet h3,
    ?_, ?_⟩
  · rw [vee_distT, sLap_signumU hs]; module
  · rw [vee_distT]
    exact Set.mem_of_eq_of_mem (by module) (sLapClass_signumU hs)

/-! ### The exceptional values -/

theorem rmulD_smul_eq_zero_iff {k : ℂ} (hk : k ≠ 0) (c : ComplexClifford m) :
    k • rmulD c (deltaD m) = 0 ↔ c = 0 := by
  rw [← rmulD_smul_deltaD, rmulD_deltaD_eq_zero_iff]
  exact ⟨fun h => by simpa [hk] using congrArg (k⁻¹ • ·) h, fun h => by rw [h, smul_zero]⟩

/-- **[Bra24a, §8.9]**, `λ = −m + 2`, for all constants `c₃`, `c₄`:
`∂_r²T_{−m+2} ∋ (m − 1)(m − 2)T_{−m} − (m − 2)a_mδ`, `r⁻¹∂_rT_{−m+2} = r⁻¹(−(m − 2)ˢT_{−m+1}) ∋
−(m − 2)(T_{−m} + δc₃)` (through `∂_rT_{−m+2} ∋ (−m + 2)ˢT_{−m+1}`), `r⁻²Δ*T_{−m+2} ∋ 0`,
`r⁻²Z*T_{−m+2} ∋ −(m − 1)T_{−m} − (m − 1)c₄δ`. -/
theorem lapParts_distT_two_sub (c₃ c₄ : ComplexClifford m) :
    (((m : ℂ) - 1) * ((m : ℂ) - 2)) • distT m (-(m : ℂ)) -
          (((m : ℂ) - 2) * ((sphereArea m : ℝ) : ℂ)) • deltaD m ∈
        radialSecondD (distT m (2 - m)) ∧
      (2 - (m : ℂ)) • signumT m (1 - m) ∈ radialDerivD (distT m (2 - m)) ∧
      -((m : ℂ) - 2) • (distT m (-(m : ℂ)) + rmulD c₃ (deltaD m)) ∈
        sRadialDiv ((2 - (m : ℂ)) • signumT m (1 - m)) ∧
      -((m : ℂ) - 2) • (distT m (-(m : ℂ)) + rmulD c₃ (deltaD m)) ∈
        radialFirstOverRD (distT m (2 - m)) ∧
      (0 : CliffordDist m) ∈ lapBeltramiOverR2D (distT m (2 - m)) ∧
      -((m : ℂ) - 1) • distT m (-(m : ℂ)) - ((m : ℂ) - 1) • rmulD c₄ (deltaD m) ∈
        zStarOverR2D (distT m (2 - m)) := by
  have hE := eulerD_distT (m := m) (s := 2 - m) ClassicalAnalysis.two_sub_ne_exceptional
  have hr : normSqMulD (distT m (-(m : ℂ))) = distT m (2 - m) := by
    rw [normSqMulD_distT, show -(m : ℂ) + 2 = 2 - m by ring]
  have hrδ : normSqMulD (rmulD c₃ (deltaD m)) = 0 := by
    rw [normSqMulD_rmulD, normSqMulD_deltaD, map_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [radialSecondD, mem_divNormSq, map_sub, map_smul, map_smul, hr, normSqMulD_deltaD,
      smul_zero, sub_zero, hE, map_smul, hE]
    module
  · have := (radialDeriv_distT_signumU (m := m) (s := 2 - m) ClassicalAnalysis.two_sub_ne_exceptional).1
    rwa [show (2 : ℂ) - m - 1 = 1 - m by ring] at this
  · refine Set.mem_of_eq_of_mem (by module)
      (smul_mem_sRadialDiv (mem_sDivX_sRadialDiv_signumT_one_sub c₃).2 (2 - (m : ℂ)))
  · rw [radialFirstOverRD, mem_divNormSq, map_smul, map_add, hr, hrδ, add_zero, hE]
    module
  · rw [lapBeltramiOverR2D, (lapBeltramiD_distT_sZStar _).1]; exact zero_mem_divNormSq_zero
  · rw [zStarOverR2D, mem_divNormSq, map_sub, map_smul, map_smul, hr, normSqMulD_rmulD,
      normSqMulD_deltaD, map_zero, smul_zero, sub_zero, (sLapBeltrami_signumU_zStarD _).2]

/-- **[Bra24a, §8.9]**, the entanglement fixing `c₃` (for `m ≥ 3`): the values of
`∂_r²T_{−m+2}`, `r⁻¹∂_rT_{−m+2}`, `r⁻²Δ*T_{−m+2}` add up to `ΔT_{−m+2} = −(m − 2)a_mδ` if and only
if `c₃ = 0`. For `m = 2` the factor `m − 2` vanishes and `c₃` stays free. -/
theorem entanglement_distT_two_sub_c₃ (hm : 3 ≤ m) (c₃ : ComplexClifford m) :
    (((m : ℂ) - 1) * ((m : ℂ) - 2)) • distT m (-(m : ℂ)) -
          (((m : ℂ) - 2) * ((sphereArea m : ℝ) : ℂ)) • deltaD m +
        ((m : ℂ) - 1) • (-((m : ℂ) - 2) • (distT m (-(m : ℂ)) + rmulD c₃ (deltaD m))) + 0 =
      lapD (distT m (2 - m)) ↔ c₃ = 0 := by
  have h1 : (m : ℂ) - 1 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast (show m ≠ 1 by omega))
  have h2 : (m : ℂ) - 2 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast (show m ≠ 2 by omega))
  have key : (((m : ℂ) - 1) * ((m : ℂ) - 2)) • distT m (-(m : ℂ)) -
          (((m : ℂ) - 2) * ((sphereArea m : ℝ) : ℂ)) • deltaD m +
        ((m : ℂ) - 1) • (-((m : ℂ) - 2) • (distT m (-(m : ℂ)) + rmulD c₃ (deltaD m))) + 0 -
      lapD (distT m (2 - m)) = (-(((m : ℂ) - 1) * ((m : ℂ) - 2))) • rmulD c₃ (deltaD m) := by
    rw [lapD_distT_two_sub]; module
  rw [← sub_eq_zero, key, rmulD_smul_eq_zero_iff (neg_ne_zero.2 (mul_ne_zero h1 h2))]

/-- **[Bra24a, §8.9]**, the entanglement fixing `c₄` (for `m ≥ 2`): with `c₃ = 0`, the values of
`∂_r²T_{−m+2}`, `r⁻¹∂_rT_{−m+2}`, `r⁻²Z*T_{−m+2}` add up to `ZT_{−m+2} = −(m − 1)T_{−m} + a_mδ`
[(93)] if and only if `c₄ = −a_m`. -/
theorem entanglement_distT_two_sub_c₄ (hm : 2 ≤ m) (c₄ : ComplexClifford m) :
    (((m : ℂ) - 1) * ((m : ℂ) - 2)) • distT m (-(m : ℂ)) -
          (((m : ℂ) - 2) * ((sphereArea m : ℝ) : ℂ)) • deltaD m +
        ((m : ℂ) - 1) • (-((m : ℂ) - 2) • distT m (-(m : ℂ))) +
        (-((m : ℂ) - 1) • distT m (-(m : ℂ)) - ((m : ℂ) - 1) • rmulD c₄ (deltaD m)) =
      -((m : ℂ) - 1) • distT m (-(m : ℂ)) + ((sphereArea m : ℝ) : ℂ) • deltaD m ↔
      c₄ = -((sphereArea m : ℝ) : ℂ) • (1 : ComplexClifford m) := by
  have h1 : (m : ℂ) - 1 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast (show m ≠ 1 by omega))
  have key : (((m : ℂ) - 1) * ((m : ℂ) - 2)) • distT m (-(m : ℂ)) -
          (((m : ℂ) - 2) * ((sphereArea m : ℝ) : ℂ)) • deltaD m +
        ((m : ℂ) - 1) • (-((m : ℂ) - 2) • distT m (-(m : ℂ))) +
        (-((m : ℂ) - 1) • distT m (-(m : ℂ)) - ((m : ℂ) - 1) • rmulD c₄ (deltaD m)) -
      (-((m : ℂ) - 1) • distT m (-(m : ℂ)) + ((sphereArea m : ℝ) : ℂ) • deltaD m) =
      (-((m : ℂ) - 1)) • rmulD (c₄ - -((sphereArea m : ℝ) : ℂ) • (1 : ComplexClifford m))
        (deltaD m) := by
    rw [sub_eq_add_neg c₄, ← rmulD_add_rmulD, rmulD_neg, rmulD_smul_deltaD,
      rmulD_one]
    module
  rw [← sub_eq_zero, key, rmulD_smul_eq_zero_iff (neg_ne_zero.2 h1), sub_eq_zero]

/-- **[Bra24a, §8.9]**, `λ = −m + 2` with `c₃ = 0`, `c₄ = −a_m`: `∂_r²T_{−m+2} ∋
(m − 1)(m − 2)T_{−m} − (m − 2)a_mδ`, `r⁻¹∂_rT_{−m+2} ∋ −(m − 2)T_{−m}`, `r⁻²Δ*T_{−m+2} ∋ 0`,
`r⁻²Z*T_{−m+2} ∋ −(m − 1)T_{−m} + (m − 1)a_mδ`, confirming `ΔT_{−m+2} = −(m − 2)a_mδ` [(19)] and
`ZT_{−m+2} ∋ −(m − 1)T_{−m} + a_mδ` [(93)]. -/
theorem lapParts_distT_two_sub_fixed (hm : 0 < m) :
    (((m : ℂ) - 1) * ((m : ℂ) - 2)) • distT m (-(m : ℂ)) -
          (((m : ℂ) - 2) * ((sphereArea m : ℝ) : ℂ)) • deltaD m ∈
        radialSecondD (distT m (2 - m)) ∧
      -((m : ℂ) - 2) • distT m (-(m : ℂ)) ∈ radialFirstOverRD (distT m (2 - m)) ∧
      (0 : CliffordDist m) ∈ lapBeltramiOverR2D (distT m (2 - m)) ∧
      -((m : ℂ) - 1) • distT m (-(m : ℂ)) + (((m : ℂ) - 1) * ((sphereArea m : ℝ) : ℂ)) • deltaD m ∈
        zStarOverR2D (distT m (2 - m)) ∧
      lapD (distT m (2 - m)) =
        (((m : ℂ) - 1) * ((m : ℂ) - 2)) • distT m (-(m : ℂ)) -
            (((m : ℂ) - 2) * ((sphereArea m : ℝ) : ℂ)) • deltaD m +
          ((m : ℂ) - 1) • (-((m : ℂ) - 2) • distT m (-(m : ℂ))) + 0 ∧
      (((m : ℂ) - 1) * ((m : ℂ) - 2)) • distT m (-(m : ℂ)) -
            (((m : ℂ) - 2) * ((sphereArea m : ℝ) : ℂ)) • deltaD m +
          ((m : ℂ) - 1) • (-((m : ℂ) - 2) • distT m (-(m : ℂ))) +
          (-((m : ℂ) - 1) • distT m (-(m : ℂ)) +
            (((m : ℂ) - 1) * ((sphereArea m : ℝ) : ℂ)) • deltaD m) ∈
        signumLapD (distT m (2 - m)) := by
  obtain ⟨h1, -, -, h2, h3, h4⟩ := lapParts_distT_two_sub (m := m) 0
    (-((sphereArea m : ℝ) : ℂ) • 1)
  have h0 : rmulD (0 : ComplexClifford m) (deltaD m) = 0 := by ext φ; simp
  rw [h0, add_zero] at h2
  rw [rmulD_smul_deltaD, rmulD_one] at h4
  refine ⟨h1, h2, h3, Set.mem_of_eq_of_mem (by module) h4, ?_,
    Set.mem_of_eq_of_mem ?_ (signumLapD_distT_two_sub hm).2.2⟩
  · rw [lapD_distT_two_sub]; module
  · module

/-- **[Bra24a, §8.9]**, `λ = −m + 1`: `∂_r²U_{−m+1} ∋ m(m − 1)U_{−m−1} + (2m − 1)/m a_m∂δ`,
`r⁻¹∂_rU_{−m+1} ∋ −(m − 1)U_{−m−1} − (1/m)a_m∂δ`, `r⁻²Δ*U_{−m+1} ∋ −(m − 1)U_{−m−1}`,
`r⁻²Z*U_{−m+1} ∋ 0`, confirming `ΔU_{−m+1} = a_m∂δ` [(18)] and `ZU_{−m+1} ∋ (m − 1)U_{−m−1} +
a_m∂δ` [(101)]. -/
theorem lapParts_distU_one_sub (hm : 0 < m) :
    (((m : ℂ)) * ((m : ℂ) - 1)) • distU m (-(m : ℂ) - 1) +
          (((2 * m - 1) / m * sphereArea m : ℝ) : ℂ) • diracDeltaPow m 1 ∈
        radialSecondD (distU m (1 - m)) ∧
      -((m : ℂ) - 1) • distU m (-(m : ℂ) - 1) - ((sphereArea m / m : ℝ) : ℂ) • diracDeltaPow m 1 ∈
        radialFirstOverRD (distU m (1 - m)) ∧
      -((m : ℂ) - 1) • distU m (-(m : ℂ) - 1) ∈ lapBeltramiOverR2D (distU m (1 - m)) ∧
      (0 : CliffordDist m) ∈ zStarOverR2D (distU m (1 - m)) ∧
      lapD (distU m (1 - m)) =
        (((m : ℂ)) * ((m : ℂ) - 1)) • distU m (-(m : ℂ) - 1) +
            (((2 * m - 1) / m * sphereArea m : ℝ) : ℂ) • diracDeltaPow m 1 +
          ((m : ℂ) - 1) • (-((m : ℂ) - 1) • distU m (-(m : ℂ) - 1) -
            ((sphereArea m / m : ℝ) : ℂ) • diracDeltaPow m 1) +
          -((m : ℂ) - 1) • distU m (-(m : ℂ) - 1) ∧
      (((m : ℂ)) * ((m : ℂ) - 1)) • distU m (-(m : ℂ) - 1) +
            (((2 * m - 1) / m * sphereArea m : ℝ) : ℂ) • diracDeltaPow m 1 +
          ((m : ℂ) - 1) • (-((m : ℂ) - 1) • distU m (-(m : ℂ) - 1) -
            ((sphereArea m / m : ℝ) : ℂ) • diracDeltaPow m 1) + 0 ∈
        signumLapD (distU m (1 - m)) := by
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hE := eulerD_distU_one_sub hm
  have hr : normSqMulD (distU m (-(m : ℂ) - 1)) = distU m (1 - m) := by
    rw [normSqMulD_distU, show -(m : ℂ) - 1 + 2 = 1 - m by ring]
  refine ⟨?_, ?_, ?_, ?_, ?_, Set.mem_of_eq_of_mem ?_ (signumLapD_distU_one_sub hm).2.2⟩
  · rw [radialSecondD, mem_divNormSq, map_add, map_smul, map_smul, hr,
      normSqMulD_diracDeltaPow_one, smul_zero, add_zero, hE, map_smul, hE]
    module
  · rw [radialFirstOverRD, mem_divNormSq, map_sub, map_smul, map_smul, hr,
      normSqMulD_diracDeltaPow_one, smul_zero, sub_zero, hE]
    module
  · rw [lapBeltramiOverR2D, mem_divNormSq, map_smul, hr, (lapBeltramiD_distU_sZStar _).1]
  · rw [zStarOverR2D, (sLapBeltrami_signumT_zStarD _).2]; exact zero_mem_divNormSq_zero
  · rw [lapD_distU_one_sub]
    match_scalars <;> scalar_close
  · match_scalars <;> scalar_close

/-- **[Bra24a, §8.9]**, `λ = −m + 2` on `ˢU` (the source prints `r⁻²Z*U_{−m+2}` for
`r⁻²Z*ˢU_{−m+2}`): `∂_r²ˢU_{−m+2} ∋ (m − 1)(m − 2)ˢU_{−m} − (m − 2)a_mωδ`,
`r⁻¹∂_rˢU_{−m+2} ∋ −(m − 2)ˢU_{−m}`, `r⁻²Z*ˢU_{−m+2} ∋ 0`,
`r⁻²Δ*ˢU_{−m+2} ∋ −(m − 1)ˢU_{−m} + (m − 1)a_mωδ`, confirming `ZˢU_{−m+2} = −(m − 2)a_mωδ` [(27)]
and `ΔˢU_{−m+2} ∋ −(m − 1)ˢU_{−m} + a_mωδ` [(94)]. -/
theorem lapParts_signumU_two_sub (hm : 0 < m) :
    (((m : ℂ) - 1) * ((m : ℂ) - 2)) • signumU m (-(m : ℂ)) -
          (((m : ℂ) - 2) * ((sphereArea m : ℝ) : ℂ)) • omegaD (deltaD m) ∈
        signumPartnerSet radialSecondD (signumU m (2 - m)) ∧
      -((m : ℂ) - 2) • signumU m (-(m : ℂ)) ∈
        signumPartnerSet radialFirstOverRD (signumU m (2 - m)) ∧
      (0 : CliffordSignum m) ∈ signumPartnerSet lapBeltramiOverR2D (signumU m (2 - m)) ∧
      -((m : ℂ) - 1) • signumU m (-(m : ℂ)) +
          (((m : ℂ) - 1) * ((sphereArea m : ℝ) : ℂ)) • omegaD (deltaD m) ∈
        signumPartnerSet zStarOverR2D (signumU m (2 - m)) ∧
      sLap (signumU m (2 - m)) =
        (((m : ℂ) - 1) * ((m : ℂ) - 2)) • signumU m (-(m : ℂ)) -
            (((m : ℂ) - 2) * ((sphereArea m : ℝ) : ℂ)) • omegaD (deltaD m) +
          ((m : ℂ) - 1) • (-((m : ℂ) - 2) • signumU m (-(m : ℂ))) + 0 ∧
      (((m : ℂ) - 1) * ((m : ℂ) - 2)) • signumU m (-(m : ℂ)) -
            (((m : ℂ) - 2) * ((sphereArea m : ℝ) : ℂ)) • omegaD (deltaD m) +
          ((m : ℂ) - 1) • (-((m : ℂ) - 2) • signumU m (-(m : ℂ))) +
          (-((m : ℂ) - 1) • signumU m (-(m : ℂ)) +
            (((m : ℂ) - 1) * ((sphereArea m : ℝ) : ℂ)) • omegaD (deltaD m)) ∈
        sLapClass (signumU m (2 - m)) := by
  obtain ⟨h1, h2, h3, h4, -, -⟩ := lapParts_distT_two_sub_fixed hm
  rw [← vee_distT]
  refine ⟨Set.mem_of_eq_of_mem ?_ (vee_mem_signumPartnerSet h1),
    Set.mem_of_eq_of_mem ?_ (vee_mem_signumPartnerSet h2),
    Set.mem_of_eq_of_mem (map_zero _).symm (vee_mem_signumPartnerSet h3),
    Set.mem_of_eq_of_mem ?_ (vee_mem_signumPartnerSet h4), ?_, ?_⟩
  · rw [map_sub, map_smul, map_smul, vee_distT, omegaD]
  · rw [map_smul, vee_distT]
  · rw [map_add, map_smul, map_smul, vee_distT, omegaD]
  · rw [vee_distT, sLap_signumU_two_sub]; module
  · rw [vee_distT]
    exact Set.mem_of_eq_of_mem (by module) (sLapClass_signumU_two_sub hm)

/-- **[Bra24a, §8.9]**, `λ = −m + 1` on `ˢT`: `∂_r²ˢT_{−m+1} ∋ m(m − 1)ˢT_{−m−1} −
(2m − 1)/m a_mω∂δ`, `r⁻¹∂_rˢT_{−m+1} ∋ −(m − 1)ˢT_{−m−1} + (1/m)a_mω∂δ`,
`r⁻²Z*ˢT_{−m+1} ∋ −(m − 1)ˢT_{−m−1}`, `r⁻²Δ*ˢT_{−m+1} ∋ 0`, confirming `ZˢT_{−m+1} = −a_mω∂δ`
[(26)] and `ΔˢT_{−m+1} ∋ (m − 1)ˢT_{−m−1} − a_mω∂δ` [(102)]. -/
theorem lapParts_signumT_one_sub (hm : 0 < m) :
    (((m : ℂ)) * ((m : ℂ) - 1)) • signumT m (-(m : ℂ) - 1) -
          (((2 * m - 1) / m * sphereArea m : ℝ) : ℂ) • omegaD (diracDeltaPow m 1) ∈
        signumPartnerSet radialSecondD (signumT m (1 - m)) ∧
      -((m : ℂ) - 1) • signumT m (-(m : ℂ) - 1) +
          ((sphereArea m / m : ℝ) : ℂ) • omegaD (diracDeltaPow m 1) ∈
        signumPartnerSet radialFirstOverRD (signumT m (1 - m)) ∧
      -((m : ℂ) - 1) • signumT m (-(m : ℂ) - 1) ∈
        signumPartnerSet lapBeltramiOverR2D (signumT m (1 - m)) ∧
      (0 : CliffordSignum m) ∈ signumPartnerSet zStarOverR2D (signumT m (1 - m)) ∧
      sLap (signumT m (1 - m)) =
        (((m : ℂ)) * ((m : ℂ) - 1)) • signumT m (-(m : ℂ) - 1) -
            (((2 * m - 1) / m * sphereArea m : ℝ) : ℂ) • omegaD (diracDeltaPow m 1) +
          ((m : ℂ) - 1) • (-((m : ℂ) - 1) • signumT m (-(m : ℂ) - 1) +
            ((sphereArea m / m : ℝ) : ℂ) • omegaD (diracDeltaPow m 1)) +
          -((m : ℂ) - 1) • signumT m (-(m : ℂ) - 1) ∧
      (((m : ℂ)) * ((m : ℂ) - 1)) • signumT m (-(m : ℂ) - 1) -
            (((2 * m - 1) / m * sphereArea m : ℝ) : ℂ) • omegaD (diracDeltaPow m 1) +
          ((m : ℂ) - 1) • (-((m : ℂ) - 1) • signumT m (-(m : ℂ) - 1) +
            ((sphereArea m / m : ℝ) : ℂ) • omegaD (diracDeltaPow m 1)) + 0 ∈
        sLapClass (signumT m (1 - m)) := by
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  obtain ⟨h1, h2, h3, h4, -, -⟩ := lapParts_distU_one_sub hm
  rw [signumT_eq_vee]
  refine ⟨Set.mem_of_eq_of_mem ?_ (vee_mem_signumPartnerSet (neg_mem_radialSecondD_neg h1)),
    Set.mem_of_eq_of_mem ?_ (vee_mem_signumPartnerSet (neg_mem_radialFirstOverRD_neg h2)),
    Set.mem_of_eq_of_mem ?_ (vee_mem_signumPartnerSet (neg_mem_lapBeltramiOverR2D_neg h3)),
    Set.mem_of_eq_of_mem ?_ (vee_mem_signumPartnerSet (neg_mem_zStarOverR2D_neg h4)), ?_, ?_⟩
  · rw [map_neg, map_add, map_smul, map_smul, vee_distU, omegaD]; module
  · rw [map_neg, map_sub, map_smul, map_smul, vee_distU, omegaD]; module
  · rw [map_neg, map_smul, vee_distU]; module
  · rw [neg_zero, map_zero]
  · rw [← signumT_eq_vee, sLap_signumT_one_sub, omegaD]
    match_scalars <;> scalar_close
  · rw [← signumT_eq_vee]
    refine Set.mem_of_eq_of_mem ?_ (sLapClass_signumT_one_sub hm)
    match_scalars <;> scalar_close

/-- **[Bra24a, §8.9]**, `λ = −m`: `∂_r²T_{−m} ∋ m(m + 1)T_{−m−2} + (2m + 1)/(2m) a_m∂²δ`,
`r⁻¹∂_rT_{−m} ∋ −mT_{−m−2} − 1/(2m) a_m∂²δ`, `r⁻²Δ*T_{−m} ∋ 0`, `r⁻²Z*T_{−m} ∋ −(m − 1)T_{−m−2}`,
confirming `ΔT_{−m} = 2mT_{−m−2} + (m + 2)/(2m) a_m∂²δ` [(15) at `l = 0`] and
`ZT_{−m} ∋ (m + 1)T_{−m−2} + (m + 2)/(2m) a_m∂²δ` [(95)]. -/
theorem lapParts_distT_neg (hm : 0 < m) :
    ((m : ℂ) * (m + 1)) • distT m (-(m : ℂ) - 2) +
          (((2 * m + 1) / (2 * m) * sphereArea m : ℝ) : ℂ) • diracDeltaPow m 2 ∈
        radialSecondD (distT m (-(m : ℂ))) ∧
      -(m : ℂ) • distT m (-(m : ℂ) - 2) - ((sphereArea m / (2 * m) : ℝ) : ℂ) • diracDeltaPow m 2 ∈
        radialFirstOverRD (distT m (-(m : ℂ))) ∧
      (0 : CliffordDist m) ∈ lapBeltramiOverR2D (distT m (-(m : ℂ))) ∧
      -((m : ℂ) - 1) • distT m (-(m : ℂ) - 2) ∈ zStarOverR2D (distT m (-(m : ℂ))) ∧
      lapD (distT m (-(m : ℂ))) =
        ((m : ℂ) * (m + 1)) • distT m (-(m : ℂ) - 2) +
            (((2 * m + 1) / (2 * m) * sphereArea m : ℝ) : ℂ) • diracDeltaPow m 2 +
          ((m : ℂ) - 1) • (-(m : ℂ) • distT m (-(m : ℂ) - 2) -
            ((sphereArea m / (2 * m) : ℝ) : ℂ) • diracDeltaPow m 2) + 0 ∧
      ((m : ℂ) * (m + 1)) • distT m (-(m : ℂ) - 2) +
            (((2 * m + 1) / (2 * m) * sphereArea m : ℝ) : ℂ) • diracDeltaPow m 2 +
          ((m : ℂ) - 1) • (-(m : ℂ) • distT m (-(m : ℂ) - 2) -
            ((sphereArea m / (2 * m) : ℝ) : ℂ) • diracDeltaPow m 2) +
          -((m : ℂ) - 1) • distT m (-(m : ℂ) - 2) ∈ signumLapD (distT m (-(m : ℂ))) := by
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hm2 : (m : ℂ) + 2 ≠ 0 := by
    have : (0 : ℝ) < m + 2 := by positivity
    exact_mod_cast this.ne'
  have hE := eulerD_distT_neg hm
  have hr : normSqMulD (distT m (-(m : ℂ) - 2)) = distT m (-(m : ℂ)) := by
    rw [normSqMulD_distT, sub_add_cancel]
  have hd := normSqMulD_diracDeltaPow_even (m := m) 0
  simp only [Nat.cast_zero, mul_zero, zero_add, add_zero, diracDeltaPow_zero] at hd
  refine ⟨?_, ?_, ?_, ?_, ?_, Set.mem_of_eq_of_mem ?_ (signumLapD_distT_neg hm).2.2⟩
  · rw [radialSecondD, mem_divNormSq, map_add, map_smul, map_smul, hr, hd, hE, map_add, map_smul,
      map_smul, hE, eulerD_deltaD]
    match_scalars <;> scalar_close
  · rw [radialFirstOverRD, mem_divNormSq, map_sub, map_smul, map_smul, hr, hd, hE]
    match_scalars <;> scalar_close
  · rw [lapBeltramiOverR2D, (lapBeltramiD_distT_sZStar _).1]; exact zero_mem_divNormSq_zero
  · rw [zStarOverR2D, mem_divNormSq, map_smul, hr, (sLapBeltrami_signumU_zStarD _).2]
  · have h := lapD_distT_exceptional hm (m := m) 0
    simp only [Nat.cast_zero, mul_zero, sub_zero, add_zero, zero_add, pow_zero, one_mul] at h
    have hC1 : cmlCoeff m 1 = 2 * m * (m + 2) := by
      rw [cmlCoeff_succ hm 0, cmlCoeff_zero hm]; push_cast; ring
    rw [h, hC1]
    match_scalars <;> scalar_close
  · match_scalars <;> scalar_close

/-- **[Bra24a, §8.9]**, `λ = −m` on `ˢU`: `∂_r²ˢU_{−m} ∋ m(m + 1)ˢU_{−m−2} +
(2m + 1)/(2m) a_mω∂²δ`, `r⁻¹∂_rˢU_{−m} ∋ −mˢU_{−m−2} − 1/(2m) a_mω∂²δ`, `r⁻²Z*ˢU_{−m} ∋ 0`,
`r⁻²Δ*ˢU_{−m} ∋ −(m − 1)ˢU_{−m−2}`. -/
theorem lapParts_signumU_neg (hm : 0 < m) :
    ((m : ℂ) * (m + 1)) • signumU m (-(m : ℂ) - 2) +
          (((2 * m + 1) / (2 * m) * sphereArea m : ℝ) : ℂ) • omegaD (diracDeltaPow m 2) ∈
        signumPartnerSet radialSecondD (signumU m (-(m : ℂ))) ∧
      -(m : ℂ) • signumU m (-(m : ℂ) - 2) -
          ((sphereArea m / (2 * m) : ℝ) : ℂ) • omegaD (diracDeltaPow m 2) ∈
        signumPartnerSet radialFirstOverRD (signumU m (-(m : ℂ))) ∧
      (0 : CliffordSignum m) ∈ signumPartnerSet lapBeltramiOverR2D (signumU m (-(m : ℂ))) ∧
      -((m : ℂ) - 1) • signumU m (-(m : ℂ) - 2) ∈
        signumPartnerSet zStarOverR2D (signumU m (-(m : ℂ))) := by
  obtain ⟨h1, h2, h3, h4, -, -⟩ := lapParts_distT_neg hm
  rw [← vee_distT]
  refine ⟨Set.mem_of_eq_of_mem ?_ (vee_mem_signumPartnerSet h1),
    Set.mem_of_eq_of_mem ?_ (vee_mem_signumPartnerSet h2),
    Set.mem_of_eq_of_mem (map_zero _).symm (vee_mem_signumPartnerSet h3),
    Set.mem_of_eq_of_mem ?_ (vee_mem_signumPartnerSet h4)⟩
  · rw [map_add, map_smul, map_smul, vee_distT, omegaD]
  · rw [map_sub, map_smul, map_smul, vee_distT, omegaD]
  · rw [map_smul, vee_distT]

/-- **[Bra24a, §8.9]**, `λ = −m − 2l`: `∂_r²T_{−m−2l} ∋ (m + 2l)(m + 2l + 1)T_{−m−2l−2} +
(−1)ˡ(m + 2l + 2)(2m + 4l + 1)/C(m, l + 1) a_m∂^{2l+2}δ`, `r⁻¹∂_rT_{−m−2l} ∋
−(m + 2l)T_{−m−2l−2} + (−1)^{l+1}(m + 2l + 2)/C(m, l + 1) a_m∂^{2l+2}δ`, `r⁻²Δ*T_{−m−2l} ∋ 0`,
`r⁻²Z*T_{−m−2l} ∋ −(m − 1)T_{−m−2l−2}`, confirming (15) and (97). -/
theorem lapParts_distT_exceptional (hm : 0 < m) (l : ℕ) :
    let A : CliffordDist m :=
      (((m : ℂ) + 2 * l) * ((m : ℂ) + 2 * l + 1)) • distT m (-(m : ℂ) - 2 * l - 2) +
        (((-1) ^ l * (m + 2 * l + 2) * (2 * m + 4 * l + 1) * sphereArea m /
          cmlCoeff m (l + 1) : ℝ) : ℂ) • diracDeltaPow m (2 * l + 2)
    let B : CliffordDist m := -((m : ℂ) + 2 * l) • distT m (-(m : ℂ) - 2 * l - 2) +
      (((-1) ^ (l + 1) * (m + 2 * l + 2) * sphereArea m / cmlCoeff m (l + 1) : ℝ) : ℂ) •
        diracDeltaPow m (2 * l + 2)
    A ∈ radialSecondD (distT m (-(m : ℂ) - 2 * l)) ∧
      B ∈ radialFirstOverRD (distT m (-(m : ℂ) - 2 * l)) ∧
      (0 : CliffordDist m) ∈ lapBeltramiOverR2D (distT m (-(m : ℂ) - 2 * l)) ∧
      -((m : ℂ) - 1) • distT m (-(m : ℂ) - 2 * l - 2) ∈
        zStarOverR2D (distT m (-(m : ℂ) - 2 * l)) ∧
      lapD (distT m (-(m : ℂ) - 2 * l)) = A + ((m : ℂ) - 1) • B + 0 ∧
      A + ((m : ℂ) - 1) • B + -((m : ℂ) - 1) • distT m (-(m : ℂ) - 2 * l - 2) ∈
        signumLapD (distT m (-(m : ℂ) - 2 * l)) := by
  intro A B
  have hC : (cmlCoeff m l : ℂ) ≠ 0 := by exact_mod_cast cmlCoeff_ne_zero hm l
  have h2 : (m : ℂ) + 2 * l + 2 ≠ 0 := by
    have : (0 : ℝ) < m + 2 * l + 2 := by positivity
    exact_mod_cast this.ne'
  have h3 : (l : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero l)
  have hr : normSqMulD (distT m (-(m : ℂ) - 2 * l - 2)) = distT m (-(m : ℂ) - 2 * l) := by
    rw [normSqMulD_distT, sub_add_cancel]
  refine ⟨?_, ?_, ?_, ?_, ?_, Set.mem_of_eq_of_mem ?_ (signumLapD_distT_exceptional hm l).2.2⟩
  · simp only [A, radialSecondD, mem_divNormSq, map_add, map_smul]
    rw [hr, normSqMulD_diracDeltaPow_even, eulerD_distT_exceptional hm]
    simp only [map_add, map_smul]
    rw [eulerD_distT_exceptional hm, eulerD_diracDeltaPow, cmlCoeff_succ hm]
    match_scalars <;> scalar_close
  · simp only [B, radialFirstOverRD, mem_divNormSq, map_add, map_smul]
    rw [hr, normSqMulD_diracDeltaPow_even, eulerD_distT_exceptional hm, cmlCoeff_succ hm]
    match_scalars <;> scalar_close
  · rw [lapBeltramiOverR2D, (lapBeltramiD_distT_sZStar _).1]; exact zero_mem_divNormSq_zero
  · rw [zStarOverR2D, mem_divNormSq, map_smul, hr, (sLapBeltrami_signumU_zStarD _).2]
  · rw [lapD_distT_exceptional hm]
    match_scalars <;> scalar_close
  · match_scalars <;> scalar_close

/-- **[Bra24a, §8.9]**, `λ = −m − 2ℓ + 1` at `ℓ = l + 1` (the source prints `U_{−m+2ℓ−1}` for
`U_{−m−2ℓ−1}` in `r⁻²Δ*`): `∂_r²U_{−m−2l−1} ∋ (m + 2l + 2)(m + 2l + 1)U_{−m−2l−3} +
(−1)^{l+1}(2m + 4l + 3)/C(m, l + 1) a_m∂^{2l+3}δ`, `r⁻¹∂_rU_{−m−2l−1} ∋ −(m + 2l + 1)U_{−m−2l−3} +
(−1)ˡ/C(m, l + 1) a_m∂^{2l+3}δ`, `r⁻²Δ*U_{−m−2l−1} ∋ −(m − 1)U_{−m−2l−3}`,
`r⁻²Z*U_{−m−2l−1} ∋ 0`, confirming (16) and (103). -/
theorem lapParts_distU_exceptional (hm : 0 < m) (l : ℕ) :
    let A : CliffordDist m :=
      (((m : ℂ) + 2 * l + 2) * ((m : ℂ) + 2 * l + 1)) • distU m (-(m : ℂ) - 2 * l - 3) +
        (((-1) ^ (l + 1) * (2 * m + 4 * l + 3) * sphereArea m / cmlCoeff m (l + 1) : ℝ) : ℂ) •
          diracDeltaPow m (2 * l + 3)
    let B : CliffordDist m := -((m : ℂ) + 2 * l + 1) • distU m (-(m : ℂ) - 2 * l - 3) +
      (((-1) ^ l * sphereArea m / cmlCoeff m (l + 1) : ℝ) : ℂ) • diracDeltaPow m (2 * l + 3)
    A ∈ radialSecondD (distU m (-(m : ℂ) - 2 * l - 1)) ∧
      B ∈ radialFirstOverRD (distU m (-(m : ℂ) - 2 * l - 1)) ∧
      -((m : ℂ) - 1) • distU m (-(m : ℂ) - 2 * l - 3) ∈
        lapBeltramiOverR2D (distU m (-(m : ℂ) - 2 * l - 1)) ∧
      (0 : CliffordDist m) ∈ zStarOverR2D (distU m (-(m : ℂ) - 2 * l - 1)) ∧
      lapD (distU m (-(m : ℂ) - 2 * l - 1)) =
        A + ((m : ℂ) - 1) • B + -((m : ℂ) - 1) • distU m (-(m : ℂ) - 2 * l - 3) ∧
      A + ((m : ℂ) - 1) • B + 0 ∈ signumLapD (distU m (-(m : ℂ) - 2 * l - 1)) := by
  intro A B
  have hC : (cmlCoeff m l : ℂ) ≠ 0 := by exact_mod_cast cmlCoeff_ne_zero hm l
  have hC1 : (cmlCoeff m (l + 1) : ℂ) ≠ 0 := by exact_mod_cast cmlCoeff_ne_zero hm (l + 1)
  have h2 : (m : ℂ) + 2 * l + 2 ≠ 0 := by
    have : (0 : ℝ) < m + 2 * l + 2 := by positivity
    exact_mod_cast this.ne'
  have h3 : (l : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero l)
  have hr : normSqMulD (distU m (-(m : ℂ) - 2 * l - 3)) = distU m (-(m : ℂ) - 2 * l - 1) := by
    rw [normSqMulD_distU, show -(m : ℂ) - 2 * l - 3 + 2 = -(m : ℂ) - 2 * l - 1 by ring]
  refine ⟨?_, ?_, ?_, ?_, ?_, Set.mem_of_eq_of_mem ?_ (signumLapD_distU_exceptional hm l).2.2⟩
  · simp only [A, radialSecondD, mem_divNormSq, map_add, map_smul]
    rw [hr, normSqMulD_diracDeltaPow_odd, eulerD_distU_exceptional hm]
    simp only [map_add, map_smul]
    rw [eulerD_distU_exceptional hm, eulerD_diracDeltaPow, cmlCoeff_succ hm]
    match_scalars <;> scalar_close
  · simp only [B, radialFirstOverRD, mem_divNormSq, map_add, map_smul]
    rw [hr, normSqMulD_diracDeltaPow_odd, eulerD_distU_exceptional hm, cmlCoeff_succ hm]
    match_scalars <;> scalar_close
  · rw [lapBeltramiOverR2D, mem_divNormSq, map_smul, hr, (lapBeltramiD_distU_sZStar _).1]
  · rw [zStarOverR2D, (sLapBeltrami_signumT_zStarD _).2]; exact zero_mem_divNormSq_zero
  · rw [lapD_distU_exceptional hm]
    match_scalars <;> scalar_close
  · match_scalars <;> scalar_close

/-- **[Bra24a, §8.9]**, `λ = −m − 2l` on `ˢU`: `∂_r²ˢU_{−m−2l} ∋ (m + 2l)(m + 2l + 1)ˢU_{−m−2l−2} +
(−1)ˡ(m + 2l + 2)(2m + 4l + 1)/C(m, l + 1) a_mω∂^{2l+2}δ`, `r⁻¹∂_rˢU_{−m−2l} ∋
−(m + 2l)ˢU_{−m−2l−2} + (−1)^{l+1}(m + 2l + 2)/C(m, l + 1) a_mω∂^{2l+2}δ`, `r⁻²Z*ˢU_{−m−2l} ∋ 0`,
`r⁻²Δ*ˢU_{−m−2l} ∋ −(m − 1)ˢU_{−m−2l−2}`. -/
theorem lapParts_signumU_exceptional (hm : 0 < m) (l : ℕ) :
    (((m : ℂ) + 2 * l) * ((m : ℂ) + 2 * l + 1)) • signumU m (-(m : ℂ) - 2 * l - 2) +
          (((-1) ^ l * (m + 2 * l + 2) * (2 * m + 4 * l + 1) * sphereArea m /
            cmlCoeff m (l + 1) : ℝ) : ℂ) • omegaD (diracDeltaPow m (2 * l + 2)) ∈
        signumPartnerSet radialSecondD (signumU m (-(m : ℂ) - 2 * l)) ∧
      -((m : ℂ) + 2 * l) • signumU m (-(m : ℂ) - 2 * l - 2) +
          (((-1) ^ (l + 1) * (m + 2 * l + 2) * sphereArea m / cmlCoeff m (l + 1) : ℝ) : ℂ) •
            omegaD (diracDeltaPow m (2 * l + 2)) ∈
        signumPartnerSet radialFirstOverRD (signumU m (-(m : ℂ) - 2 * l)) ∧
      (0 : CliffordSignum m) ∈ signumPartnerSet lapBeltramiOverR2D (signumU m (-(m : ℂ) - 2 * l)) ∧
      -((m : ℂ) - 1) • signumU m (-(m : ℂ) - 2 * l - 2) ∈
        signumPartnerSet zStarOverR2D (signumU m (-(m : ℂ) - 2 * l)) := by
  obtain ⟨h1, h2, h3, h4, -, -⟩ := lapParts_distT_exceptional hm l
  rw [← vee_distT]
  refine ⟨Set.mem_of_eq_of_mem ?_ (vee_mem_signumPartnerSet h1),
    Set.mem_of_eq_of_mem ?_ (vee_mem_signumPartnerSet h2),
    Set.mem_of_eq_of_mem (map_zero _).symm (vee_mem_signumPartnerSet h3),
    Set.mem_of_eq_of_mem ?_ (vee_mem_signumPartnerSet h4)⟩
  · rw [map_add, map_smul, map_smul, vee_distT, omegaD]
  · rw [map_add, map_smul, map_smul, vee_distT, omegaD]
  · rw [map_smul, vee_distT]

/-- **[Bra24a, §8.9]**, `λ = −m − 2ℓ + 1` on `ˢT` at `ℓ = l + 1` (the source prints `ˢT_{−m+2ℓ−1}`
for `ˢT_{−m−2ℓ−1}` in `r⁻²Z*`): `∂_r²ˢT_{−m−2l−1} ∋ (m + 2l + 2)(m + 2l + 1)ˢT_{−m−2l−3} +
(−1)^{l+2}(2m + 4l + 3)/C(m, l + 1) a_mω∂^{2l+3}δ`, `r⁻¹∂_rˢT_{−m−2l−1} ∋
−(m + 2l + 1)ˢT_{−m−2l−3} + (−1)^{l+1}/C(m, l + 1) a_mω∂^{2l+3}δ`, `r⁻²Δ*ˢT_{−m−2l−1} ∋ 0`,
`r⁻²Z*ˢT_{−m−2l−1} ∋ −(m − 1)ˢT_{−m−2l−3}`. -/
theorem lapParts_signumT_exceptional (hm : 0 < m) (l : ℕ) :
    (((m : ℂ) + 2 * l + 2) * ((m : ℂ) + 2 * l + 1)) • signumT m (-(m : ℂ) - 2 * l - 3) +
          (((-1) ^ (l + 2) * (2 * m + 4 * l + 3) * sphereArea m / cmlCoeff m (l + 1) : ℝ) : ℂ) •
            omegaD (diracDeltaPow m (2 * l + 3)) ∈
        signumPartnerSet radialSecondD (signumT m (-(m : ℂ) - 2 * l - 1)) ∧
      -((m : ℂ) + 2 * l + 1) • signumT m (-(m : ℂ) - 2 * l - 3) +
          (((-1) ^ (l + 1) * sphereArea m / cmlCoeff m (l + 1) : ℝ) : ℂ) •
            omegaD (diracDeltaPow m (2 * l + 3)) ∈
        signumPartnerSet radialFirstOverRD (signumT m (-(m : ℂ) - 2 * l - 1)) ∧
      (0 : CliffordSignum m) ∈ signumPartnerSet zStarOverR2D (signumT m (-(m : ℂ) - 2 * l - 1)) ∧
      -((m : ℂ) - 1) • signumT m (-(m : ℂ) - 2 * l - 3) ∈
        signumPartnerSet lapBeltramiOverR2D (signumT m (-(m : ℂ) - 2 * l - 1)) := by
  obtain ⟨h1, h2, h3, h4, -, -⟩ := lapParts_distU_exceptional hm l
  rw [signumT_eq_vee]
  refine ⟨Set.mem_of_eq_of_mem ?_ (vee_mem_signumPartnerSet (neg_mem_radialSecondD_neg h1)),
    Set.mem_of_eq_of_mem ?_ (vee_mem_signumPartnerSet (neg_mem_radialFirstOverRD_neg h2)),
    Set.mem_of_eq_of_mem ?_ (vee_mem_signumPartnerSet (neg_mem_zStarOverR2D_neg h4)),
    Set.mem_of_eq_of_mem ?_ (vee_mem_signumPartnerSet (neg_mem_lapBeltramiOverR2D_neg h3))⟩
  · rw [map_neg, map_add, map_smul, map_smul, vee_distU, omegaD]
    match_scalars <;> scalar_close
  · rw [map_neg, map_add, map_smul, map_smul, vee_distU, omegaD]
    match_scalars <;> scalar_close
  · rw [neg_zero, map_zero]
  · rw [map_neg, map_smul, vee_distU]; module

end CliffordAnalysis
