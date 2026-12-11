/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Distribution.TemperedRadialFamilies
public import ClassicalAnalysis.NormalizedRadial.Connections

/-!
# The signumFourier transform of signumdistributions

[Bra24b, §§3–5]. The signumFourier transform `G[ˢU] = ξF[(−ω)ˢU]` (`signumFourierD`,
`Distribution/TemperedClifford.lean`) of the signumdistributions of [Bra24a]: `ˢU_λ = T_λ^∨`,
`ˢT_λ = −U_λ^∨` (`signumU`, `signumT`), `ˢω = 1^∨`, `ˢ1 = ˢT_0`, `ˢr = ˢT_1`, `ωδ = δ^∨`, and the
actions of `r`, `∂_r`, `∂_ω`, `x`, `D`, `r²`, `E`, `∂_ω²`, `Z*`, `Δ*`, `Z` on them. The equivalence
classes `[∂_rT] = [x⁻¹ET]^∨` are those of `Distribution/SignumCalculus.lean`; a formula
`G[∂_rT] = S` is read `S ∈ G[∂_rT]`, `c • [∂_rT]` being the class scaled.

* `fourierD_distU_zero`, `fourierD_distU_neg` — `F[ω] = −iΓ((m + 1)/2)/π^{(m+1)/2} U_{−m}` and
  `F[U_{−m}] = −iπ^{(m+1)/2}/Γ((m + 1)/2) ω`, the constant being `hilbertConst`;
* `signumFourierD_vee_oneD`, `signumFourierD_vee_deltaD`, `signumFourierD_signumT_zero`,
  `signumFourierD_signumT_one`, `signumFourierD_signumU`, `signumFourierD_signumT` — Examples 5–10;
* `signumFourierD_radialMulD`, `signumFourierD_radialMulD_mem` — Proposition 2;
  `mem_radialDerivD_signumFourierD`, `signumFourierD_radialDerivD_radial`,
  `exists_mem_radialDerivD_signumFourierD_ne` — Proposition 3, its printed class equality
  refuted for `m ≥ 2`; `signumFourierD_angularDerivD` — Proposition 4; `signumFourierD_sVecMul`,
  `signumFourierD_sDirac` — §5 and Proposition 5; `signumFourierD_sNormSqMul`, … — Proposition 6;
* the computations of Examples 11–20.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open scoped Distributions SchwartzMap FourierTransform Pointwise

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

set_option hygiene false in
local notation "𝔼" => EuclideanSpace ℝ (Fin m)

/-! ## The constant `Γ((m + 1)/2)/π^{(m+1)/2}` and the Fourier transforms of `ω`, `U_{−m}` -/

theorem hilbertConst_euclidean :
    hilbertConst 𝔼 =
      Complex.Gamma (((m : ℂ) + 1) / 2) * ((Real.pi : ℂ) ^ (((m : ℂ) + 1) / 2))⁻¹ := by
  rw [hilbertConst, finrank_euclideanSpace_fin]

/-- **`F[ω] = −iΓ((m + 1)/2)/π^{(m+1)/2} U_{−m}`**, `ω = U_0`. -/
theorem fourierD_distU_zero (hm : 0 < m) :
    fourierD (distU m 0) = (-Complex.I * hilbertConst 𝔼) • distU m (-m) := by
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  rw [fourierD_distU hm (fun l h => by
      have := congrArg Complex.re h; simp at this; linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)])
    (fun l h => by
      have := congrArg Complex.re h; simp at this; linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)]),
    hilbertConst_euclidean]
  simp only [neg_zero, zero_sub, zero_add]
  have h12 : (Real.pi : ℂ) ^ (1 / 2 : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.2 (Or.inl hπ)
  have e : (Real.pi : ℂ) ^ (-((m : ℂ) / 2)) =
      ((Real.pi : ℂ) ^ (((m : ℂ) + 1) / 2))⁻¹ * (Real.pi : ℂ) ^ (1 / 2 : ℂ) := by
    rw [← Complex.cpow_neg, ← Complex.cpow_add _ _ hπ]; congr 1; ring
  rw [e, Complex.Gamma_one_half_eq, show ((m : ℂ) + 1) / 2 = (m + 1) / 2 from rfl]
  field_simp

/-- **`F[U_{−m}] = −iπ^{(m+1)/2}/Γ((m + 1)/2) ω`**. -/
theorem fourierD_distU_neg (hm : 0 < m) :
    fourierD (distU m (-m)) = (-Complex.I * (hilbertConst 𝔼)⁻¹) • distU m 0 := by
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  rw [fourierD_distU hm (fun l h => by
      have := congrArg Complex.re h; simp at this; linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)])
    ClassicalAnalysis.natCast_ne_two_mul_add_one_neg, neg_neg, sub_self, hilbertConst_euclidean]
  congr 2
  rw [show -(m : ℂ) + m + 1 = 1 by ring, Complex.Gamma_one_half_eq]
  have h12 : (Real.pi : ℂ) ^ (1 / 2 : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.2 (Or.inl hπ)
  rw [← Complex.cpow_add _ _ hπ, mul_inv, inv_inv, div_eq_mul_inv, mul_comm (Complex.Gamma _)⁻¹]
  congr 2; ring

/-! ## Examples 5–10 -/

/-- **[Bra24b, Example 5]**: `G[ˢω] = ξδ`, `ˢω = 1^∨`. -/
theorem signumFourierD_vee_oneD : signumFourierD (vee (oneD m)) = vee (deltaD m) := by
  rw [signumFourierD_vee, fourierD_oneD]

/-- **[Bra24b, Example 6]**: `G[ωδ] = ξ`, `ξ = 1^∨`. -/
theorem signumFourierD_vee_deltaD : signumFourierD (vee (deltaD m)) = vee (oneD m) := by
  rw [signumFourierD_vee, fourierD_deltaD]

/-- **[Bra24b, Example 7]**: `F[−ω] = iΓ((m + 1)/2)/π^{(m+1)/2} U_{−m}` and
`G[ˢ1] = −iΓ((m + 1)/2)/π^{(m+1)/2} ˢT_{−m}`, `ˢ1 = ˢT_0 = (−ω)^∨`. -/
theorem signumFourierD_signumT_zero (hm : 0 < m) :
    fourierD (-distU m 0) = (Complex.I * hilbertConst 𝔼) • distU m (-m) ∧
      signumFourierD (signumT m 0) = (-Complex.I * hilbertConst 𝔼) • signumT m (-m) := by
  have hU := isTemperedD_distU hm (s := 0) (fun l h => by
    have := congrArg Complex.re h; simp at this; linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)])
  refine ⟨?_, ?_⟩
  · rw [fourierD_neg hU, fourierD_distU_zero hm, ← neg_smul, neg_mul, neg_neg]
  · rw [signumT_eq, ← map_neg vee (distU m 0), signumFourierD_vee, fourierD_neg hU,
      fourierD_distU_zero hm, map_neg, map_smul, vee_distU, smul_neg, neg_neg]

/-- **[Bra24b, Example 9]**: `G[ˢU_λ] = π^{−λ−m/2}Γ((λ + m)/2)/Γ(−λ/2) ˢU_{−λ−m}`,
`λ ≠ −m − 2ℓ, 2ℓ`. -/
theorem signumFourierD_signumU (hm : 0 < m) {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l)
    (hs' : ∀ l : ℕ, s ≠ 2 * l) :
    signumFourierD (signumU m s) =
      ((Real.pi : ℂ) ^ (-s - m / 2) * Complex.Gamma ((s + m) / 2) / Complex.Gamma (-s / 2)) •
        signumU m (-s - m) := by
  rw [← vee_distT, signumFourierD_vee, fourierD_distT hm hs hs', map_smul, vee_distT]

/-- **[Bra24b, Example 10]**: `G[ˢT_λ] = −iπ^{−λ−m/2}Γ((λ + m + 1)/2)/Γ((−λ + 1)/2) ˢT_{−λ−m}`,
`λ ≠ −m − 2ℓ − 1, 2ℓ + 1`. -/
theorem signumFourierD_signumT (hm : 0 < m) {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l - 1)
    (hs' : ∀ l : ℕ, s ≠ 2 * l + 1) :
    signumFourierD (signumT m s) =
      (-Complex.I * ((Real.pi : ℂ) ^ (-s - m / 2) * Complex.Gamma ((s + m + 1) / 2) /
        Complex.Gamma ((-s + 1) / 2))) • signumT m (-s - m) := by
  rw [signumT_eq, ← map_neg vee (distU m s), signumFourierD_vee,
    fourierD_neg (isTemperedD_distU hm hs), fourierD_distU hm hs hs', map_neg, map_smul,
    vee_distU, smul_neg, neg_neg]

/-! ## `ˢr`, `x` and `∂δ` -/

theorem two_pi_I_inv_mul_self : (1 / (2 * Real.pi * Complex.I)) * (2 * Real.pi * Complex.I) = 1 :=
  by rw [one_div, inv_mul_cancel₀ Complex.two_pi_I_ne_zero]

/-- `F[x] = −(1/2πi)∂δ`, `x = x·1`. -/
theorem fourierD_vecMulD_oneD :
    fourierD (vecMulD (oneD m)) = -(1 / (2 * Real.pi * Complex.I)) • diracD (deltaD m) := by
  rw [fourierD_vecMulD isTemperedD_oneD, fourierD_oneD]

/-- `F[∂δ] = 2πi y`, `y = y·1`. -/
theorem fourierD_diracD_deltaD :
    fourierD (diracD (deltaD m)) = (2 * Real.pi * Complex.I) • vecMulD (oneD m) := by
  rw [fourierD_diracD isTemperedD_deltaD, fourierD_deltaD]

/-- `ˢr = r·1 = ˢT_1`. -/
theorem radialMulD_oneD (hm : 0 < m) : radialMulD (oneD m) = signumT m 1 := by
  rw [← distT_zero_eq_oneD hm, radialMulD_distT, zero_add]

/-- `−∂δ ∈ [x⁻¹Eδ]`, from `x∂δ = mδ`, `Eδ = −mδ`. -/
theorem neg_diracD_deltaD_mem_divX : -diracD (deltaD m) ∈ divX (eulerD (deltaD m)) := by
  have h := vecMulD_diracDeltaPow_odd (m := m) 0
  simp only [mul_zero, zero_add, Nat.cast_zero, add_zero] at h
  show vecMulD _ = _
  rw [map_neg, ← diracDeltaPow_zero, ← diracDeltaPow_succ, h,
    diracDeltaPow_zero, eulerD_deltaD, neg_smul]

/-- **`ξ∂δ = −∂_ρδ`**: `(∂δ)^∨ ∈ −[∂_rδ]`, from `x∂δ = mδ`, `Eδ = −mδ`. -/
theorem vee_diracD_deltaD_mem_neg_radialDerivD :
    vee (diracD (deltaD m)) ∈ -radialDerivD (deltaD m) := by
  rw [Set.mem_neg, ← map_neg]
  exact ⟨-diracD (deltaD m), neg_diracD_deltaD_mem_divX, rfl⟩

/-- `ωx = −ˢr`, `x = x·1`. -/
theorem vee_vecMulD_oneD (hm : 0 < m) : vee (vecMulD (oneD m)) = -signumT m 1 := by
  rw [← radialMulD_oneD hm, radialMulD, map_neg, neg_neg]

/-- **[Bra24b, Examples 8 and 12]**: `F[−x] = (1/2πi)∂δ`, `G[ˢr] = (1/2πi)ξ∂δ` and
`ξ∂δ = −∂_ρδ`. -/
theorem signumFourierD_signumT_one (hm : 0 < m) :
    fourierD (-vecMulD (oneD m)) = (1 / (2 * Real.pi * Complex.I)) • diracD (deltaD m) ∧
      signumFourierD (signumT m 1) = (1 / (2 * Real.pi * Complex.I)) • vee (diracD (deltaD m)) ∧
      vee (diracD (deltaD m)) ∈ -radialDerivD (deltaD m) := by
  have h1 : fourierD (-vecMulD (oneD m)) =
      (1 / (2 * Real.pi * Complex.I)) • diracD (deltaD m) := by
    rw [fourierD_neg isTemperedD_oneD.vecMulD, fourierD_vecMulD_oneD, neg_smul, neg_neg]
  refine ⟨h1, ?_, vee_diracD_deltaD_mem_neg_radialDerivD⟩
  rw [← radialMulD_oneD hm, radialMulD, signumFourierD_vee, h1, map_smul]

/-! ## Proposition 2: `G[rT] = (1/2πi)ξ∂_yF[T]` -/

/-- **[Bra24b, Proposition 2]**: `G[rT] = (1/2πi)ξ∂_yF[T]`, `rT = (−xT)^∨`. -/
theorem signumFourierD_radialMulD {T : CliffordDist m} (hT : IsTemperedD T) :
    signumFourierD (radialMulD T) =
      (1 / (2 * Real.pi * Complex.I)) • vee (diracD (fourierD T)) := by
  rw [radialMulD, signumFourierD_vee, fourierD_neg hT.vecMulD, fourierD_vecMulD hT, neg_smul,
    neg_neg, map_smul]

/-- `−∂T ∈ [x⁻¹ET]` for `ΓT = 0`: `x∂ = −E − Γ`. -/
theorem neg_diracD_mem_divX_eulerD {T : CliffordDist m} (hΓ : gammaD T = 0) :
    -diracD T ∈ divX (eulerD T) := by
  show vecMulD _ = _
  rw [map_neg, vecMulD_diracD, hΓ, sub_zero, neg_neg]

/-- **[Bra24b, Proposition 2], the radial case**: for `ΓT = 0`,
`G[rT] = −(1/2πi)∂_ρF[T]`, i.e. `G[rT] ∈ −(1/2πi)[∂_ρF[T]]`. -/
theorem signumFourierD_radialMulD_mem {T : CliffordDist m} (hT : IsTemperedD T)
    (hΓ : gammaD T = 0) :
    signumFourierD (radialMulD T) ∈
      (-(1 / (2 * Real.pi * Complex.I))) • radialDerivD (fourierD T) := by
  have hΓ' : gammaD (fourierD T) = 0 := by
    rw [← fourierD_gammaD hT, hΓ, ← map_zero (restrictT (m := m)), fourierD_restrictT, map_zero,
      map_zero]
  rw [signumFourierD_radialMulD hT]
  refine ⟨vee (-diracD (fourierD T)), ⟨_, neg_diracD_mem_divX_eulerD hΓ', rfl⟩, ?_⟩
  show (-(1 / (2 * Real.pi * Complex.I))) • vee (-diracD (fourierD T)) = _
  rw [map_neg, smul_neg, neg_smul, neg_neg]

/-! ## Proposition 3: the radial derivative -/

/-- `x(cδ) = 0`. -/
theorem vecMulD_lmulD_deltaD (c : ComplexClifford m) : vecMulD (lmulD c (deltaD m)) = 0 := by
  rw [vecMulD_apply]
  exact Finset.sum_eq_zero fun j _ => by
    rw [← lmulD_coordMulD, coordMulD_deltaD, map_zero, map_zero]

/-- **[Bra24b, Proposition 3]**: for `xS = ET`, `ξF[S] ∈ G[∂_rT]` (`G[∂_rT] = ξF[−ω∂_rT]`), and for
every constant `c`, `ξF[S] + ξc ∈ G[∂_rT]`: `S + cδ ∈ [x⁻¹ET]`, `F[cδ] = c`. -/
theorem mem_radialDerivD_signumFourierD {T S : CliffordDist m} (hS : S ∈ divX (eulerD T))
    (hSt : IsTemperedD S) (c : ComplexClifford m) :
    vee S ∈ radialDerivD T ∧ signumFourierD (vee S) = vee (fourierD S) ∧
      vee (S + lmulD c (deltaD m)) ∈ radialDerivD T ∧
      signumFourierD (vee (S + lmulD c (deltaD m))) =
        vee (fourierD S) + vee (lmulD c (oneD m)) := by
  have hS' : S + lmulD c (deltaD m) ∈ divX (eulerD T) := by
    show vecMulD _ = _
    rw [map_add, vecMulD_lmulD_deltaD, add_zero]
    exact hS
  refine ⟨⟨S, hS, rfl⟩, signumFourierD_vee S, ⟨_, hS', rfl⟩, ?_⟩
  rw [signumFourierD_vee, fourierD_add hSt (isTemperedD_deltaD.lmulD c),
    fourierD_lmulD isTemperedD_deltaD, fourierD_deltaD, map_add]

/-- **[Bra24b, Proposition 3], the radial case**: for `ΓT = 0`, `−∂T ∈ [−ω∂_rT]`, so
`(−∂T)^∨ ∈ [∂_rT]`, and `G[(−∂T)^∨] = 2πiρF[T]`, `ρF[T] = r F[T]` the cross product. -/
theorem signumFourierD_radialDerivD_radial {T : CliffordDist m} (hT : IsTemperedD T)
    (hΓ : gammaD T = 0) :
    vee (-diracD T) ∈ radialDerivD T ∧
      signumFourierD (vee (-diracD T)) = (2 * Real.pi * Complex.I) • radialMulD (fourierD T) := by
  refine ⟨⟨_, neg_diracD_mem_divX_eulerD hΓ, rfl⟩, ?_⟩
  rw [signumFourierD_vee, fourierD_neg hT.diracD, fourierD_diracD hT, radialMulD, map_neg,
    map_smul, map_neg, smul_neg]

/-! ## Proposition 4, §5, Propositions 5–6 -/

/-- **[Bra24b, Proposition 4]**: `G[∂_ωT] = ∂_ξF[T]`, `∂_ωT = (ΓT)^∨`. -/
theorem signumFourierD_angularDerivD {T : CliffordDist m} (hT : IsTemperedD T) :
    signumFourierD (angularDerivD T) = angularDerivD (fourierD T) := by
  rw [angularDerivD, signumFourierD_vee, fourierD_gammaD hT, angularDerivD]

/-- **[Bra24b, §5]**: `G[x(ωT)] = −(1/2πi)DG[ωT]`. -/
theorem signumFourierD_sVecMul {T : CliffordDist m} (hT : IsTemperedD T) :
    signumFourierD (sVecMul (vee T)) =
      -(1 / (2 * Real.pi * Complex.I)) • sDirac (signumFourierD (vee T)) := by
  rw [sVecMul, signumPartner_vee, signumFourierD_vee, fourierD_vecMulD hT, signumFourierD_vee,
    sDirac_vee, map_smul]

/-- **[Bra24b, Proposition 5]**: `G[D(ωT)] = 2πi yG[ωT] = −2πiρF[T]`. -/
theorem signumFourierD_sDirac {T : CliffordDist m} (hT : IsTemperedD T) :
    signumFourierD (sDirac (vee T)) =
        (2 * Real.pi * Complex.I) • sVecMul (signumFourierD (vee T)) ∧
      signumFourierD (sDirac (vee T)) = -(2 * Real.pi * Complex.I) • radialMulD (fourierD T) := by
  have h : signumFourierD (sDirac (vee T)) =
      (2 * Real.pi * Complex.I) • vee (vecMulD (fourierD T)) := by
    rw [sDirac_vee, signumFourierD_vee, fourierD_diracD hT, map_smul]
  exact ⟨by rw [h, signumFourierD_vee, sVecMul, signumPartner_vee],
    by rw [h, radialMulD, map_neg, smul_neg, neg_smul, neg_neg]⟩

/-! ## Linearity of `G` on tempered signumdistributions -/

theorem signumFourierD_smul {U : CliffordSignum m} (hU : IsTemperedS U) (c : ℂ) :
    signumFourierD (c • U) = c • signumFourierD U := by
  rw [signumFourierD, signumFourierD, map_smul, fourierD_smul hU, map_smul]

theorem signumFourierD_neg {U : CliffordSignum m} (hU : IsTemperedS U) :
    signumFourierD (-U) = -signumFourierD U := by
  rw [signumFourierD, signumFourierD, map_neg, fourierD_neg hU, map_neg]

/-! ## Proposition 3, as printed, and Proposition 6 -/

/-- `cδ = δc`: `δ` is scalar. -/
theorem lmulD_deltaD_eq_rmulD (c : ComplexClifford m) :
    lmulD c (deltaD m) = rmulD c (deltaD m) := by
  ext φ
  simp

/-- `kerVecMulWitness i j` is tempered. -/
theorem isTemperedD_kerVecMulWitness (i j : Fin m) : IsTemperedD (kerVecMulWitness i j) := by
  exact ((isTemperedD_deltaD.coordDerivD j).lmulD _).add
    ((isTemperedD_deltaD.coordDerivD i).lmulD _)

/-- **[Bra24b, Proposition 3], as printed, fails for `m ≥ 2`**: the class `G[∂_rT]` is not
`ξF[S] + ξc` for one `S` with `xS = ET`: it contains `G[(S + e₁∂₂δ + e₂∂₁δ)^∨]`, which is
`ξF[S] + ξc` for no constant `c` (the printed proof's `[x⁻¹ET] = S + δc` is [Bra24a, Lemma 1],
refuted there). -/
theorem exists_mem_radialDerivD_signumFourierD_ne (hm : 2 ≤ m) {T S : CliffordDist m}
    (hS : S ∈ divX (eulerD T)) (hSt : IsTemperedD S) :
    ∃ R ∈ radialDerivD T, IsTemperedS R ∧
      ∀ c : ComplexClifford m, signumFourierD R ≠ vee (fourierD S) + vee (lmulD c (oneD m)) := by
  set i0 : Fin m := ⟨0, by omega⟩
  set i1 : Fin m := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have hW := isTemperedD_kerVecMulWitness i0 i1
  refine ⟨vee (S + kerVecMulWitness i0 i1), ⟨S + kerVecMulWitness i0 i1, ?_, rfl⟩,
    isTemperedS_vee (hSt.add hW), fun c hc => ?_⟩
  · show vecMulD _ = _
    rw [map_add, vecMulD_kerVecMulWitness h01, add_zero]
    exact hS
  · rw [signumFourierD_vee, fourierD_add hSt hW, map_add] at hc
    have h1 : fourierD (kerVecMulWitness i0 i1) = fourierD (lmulD c (deltaD m)) := by
      rw [fourierD_lmulD isTemperedD_deltaD, fourierD_deltaD]
      exact vee_injective (add_left_cancel hc)
    have h2 : kerVecMulWitness i0 i1 = lmulD c (deltaD m) := by
      rw [← fourierInvD_fourierD hW, h1, fourierInvD_fourierD (isTemperedD_deltaD.lmulD c)]
    exact kerVecMulWitness_ne_rmulD_deltaD hm c (h2.trans (lmulD_deltaD_eq_rmulD c))

/-- **[Bra24b, Proposition 6 (i)]**: `G[r²ωT] = −(1/4π²)ZG[ωT] = −(1/4π²)ξΔF[T]`. -/
theorem signumFourierD_sNormSqMul {T : CliffordDist m} (hT : IsTemperedD T) :
    signumFourierD (sNormSqMul (vee T)) =
        (-(1 / (4 * (Real.pi : ℂ) ^ 2))) • sLap (signumFourierD (vee T)) ∧
      signumFourierD (sNormSqMul (vee T)) =
        (-(1 / (4 * (Real.pi : ℂ) ^ 2))) • vee (lapD (fourierD T)) := by
  have h : signumFourierD (sNormSqMul (vee T)) =
      (-(1 / (4 * (Real.pi : ℂ) ^ 2))) • vee (lapD (fourierD T)) := by
    rw [sNormSqMul, signumPartner_vee, signumFourierD_vee, fourierD_normSqMulD hT, map_smul]
  exact ⟨by rw [h, signumFourierD_vee, sLap, signumPartner_vee], h⟩

/-- **[Bra24b, Proposition 6 (ii)]**: `G[EωT] = −(E + m)G[ωT] = −ξ(E + m)F[T]`. -/
theorem signumFourierD_sEuler {T : CliffordDist m} (hT : IsTemperedD T) :
    signumFourierD (sEuler (vee T)) =
        -(sEuler (signumFourierD (vee T)) + (m : ℂ) • signumFourierD (vee T)) ∧
      signumFourierD (sEuler (vee T)) = -vee (eulerD (fourierD T) + (m : ℂ) • fourierD T) := by
  have h : signumFourierD (sEuler (vee T)) =
      -vee (eulerD (fourierD T) + (m : ℂ) • fourierD T) := by
    rw [sEuler, signumPartner_vee, signumFourierD_vee, fourierD_eulerD hT, map_neg]
  exact ⟨by rw [h, signumFourierD_vee, sEuler, signumPartner_vee, map_add, map_smul], h⟩

/-- `∂_ω²` on signumdistributions, `∂_ω(∂_ω(ωT)) = (∂_ω²T)^∨`, `∂_ω² = Γ² − (m − 1)Γ`. -/
theorem angularDerivD_sAngularDeriv_vee (T : CliffordDist m) :
    angularDerivD (sAngularDeriv (vee T)) = vee (angularSqD T) := by
  rw [angularDerivD, sAngularDeriv, angularSqD, wedge_vee, wedge_vee, angOmegaD_apply,
    angOmegaD_apply, map_sub, map_smul]

/-- **[Bra24b, Proposition 6 (iii)]**: `G[∂_ω²ωT] = ∂_ξ²G[ωT] = ξ∂_ξ²F[T]`. -/
theorem signumFourierD_angularDerivD_sAngularDeriv {T : CliffordDist m} (hT : IsTemperedD T) :
    signumFourierD (angularDerivD (sAngularDeriv (vee T))) =
        angularDerivD (sAngularDeriv (signumFourierD (vee T))) ∧
      signumFourierD (angularDerivD (sAngularDeriv (vee T))) = vee (angularSqD (fourierD T)) := by
  have hF : fourierD (angularSqD T) = angularSqD (fourierD T) := by
    rw [angularSqD_eq, angularSqD_eq, fourierD_sub hT.gammaD.gammaD (hT.gammaD.smul _),
      fourierD_smul hT.gammaD, fourierD_gammaD hT.gammaD, fourierD_gammaD hT]
  have h : signumFourierD (angularDerivD (sAngularDeriv (vee T))) =
      vee (angularSqD (fourierD T)) := by
    rw [angularDerivD_sAngularDeriv_vee, signumFourierD_vee, hF]
  exact ⟨by rw [h, signumFourierD_vee, angularDerivD_sAngularDeriv_vee], h⟩

/-- **[Bra24b, Proposition 6 (iv)]**: `G[Z*ωT] = Z*G[ωT] = ξΔ*F[T]`, `Z* = Δ*^∨`. -/
theorem signumFourierD_sZStar {T : CliffordDist m} (hT : IsTemperedD T) :
    signumFourierD (sZStar (vee T)) = sZStar (signumFourierD (vee T)) ∧
      signumFourierD (sZStar (vee T)) = vee (lapBeltramiD (fourierD T)) := by
  have h : signumFourierD (sZStar (vee T)) = vee (lapBeltramiD (fourierD T)) := by
    rw [sZStar, signumPartner_vee, signumFourierD_vee, fourierD_lapBeltramiD hT]
  exact ⟨by rw [h, signumFourierD_vee, sZStar, signumPartner_vee], h⟩

/-- **[Bra24b, Proposition 6 (v)]**: `G[Δ*ωT] = Δ*G[ωT] = ξZ*F[T]`, `Δ*` on signumdistributions
being `Z*^∨`. -/
theorem signumFourierD_sLapBeltrami {T : CliffordDist m} (hT : IsTemperedD T) :
    signumFourierD (sLapBeltrami (vee T)) = sLapBeltrami (signumFourierD (vee T)) ∧
      signumFourierD (sLapBeltrami (vee T)) = vee (zStarD (fourierD T)) := by
  have h : signumFourierD (sLapBeltrami (vee T)) = vee (zStarD (fourierD T)) := by
    rw [sLapBeltrami, signumPartner_vee, signumFourierD_vee, fourierD_zStarD hT]
  exact ⟨by rw [h, signumFourierD_vee, sLapBeltrami, signumPartner_vee], h⟩

/-- **[Bra24b, Proposition 6 (vi)]**, corrected: `G[ZωT] = −4π²ρ²G[ωT] = −4π²ρ²ξF[T]`. -/
theorem signumFourierD_sLap {T : CliffordDist m} (hT : IsTemperedD T) :
    signumFourierD (sLap (vee T)) =
        (-(4 * (Real.pi : ℂ) ^ 2)) • sNormSqMul (signumFourierD (vee T)) ∧
      signumFourierD (sLap (vee T)) =
        (-(4 * (Real.pi : ℂ) ^ 2)) • vee (normSqMulD (fourierD T)) := by
  have h : signumFourierD (sLap (vee T)) =
      (-(4 * (Real.pi : ℂ) ^ 2)) • vee (normSqMulD (fourierD T)) := by
    rw [sLap, signumPartner_vee, signumFourierD_vee, fourierD_lapD hT, map_smul]
  exact ⟨by rw [h, signumFourierD_vee, sNormSqMul, signumPartner_vee], h⟩

/-- `T_2 = r²` does not vanish. -/
theorem distT_two_ne_zero (hm : 0 < m) : distT m 2 ≠ 0 := by
  have : Nontrivial 𝔼 := Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  have hs : ∀ l : ℕ, (2 : ℂ) ≠ -(m : ℂ) - 2 * l := fun l h => by
    have := congrArg Complex.re h
    simp at this
    linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l), (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hN : radialNormalizer 𝔼 (2 : ℂ) ≠ 0 := by
    rw [radialNormalizer_eq_piCpowGammaInv]
    exact piCpowGammaInv_ne_zero (ClassicalAnalysis.half_ne_neg_natCast hs)
  intro h
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Module.Dual ℂ (ComplexClifford m), ℓ 1 ≠ 0 := by
    by_contra h'
    push Not at h'
    exact one_ne_zero ((Module.forall_dual_apply_eq_zero_iff ℂ (1 : ComplexClifford m)).1 h')
  have h0 : tempT (m := m) 2 = 0 :=
    restrictT_injective (by rw [restrictT_tempT hm hs, h, map_zero])
  have h1 := LinearMap.congr_fun h0 ℓ
  rw [tempT, ofCoordT_apply, LinearMap.zero_apply] at h1
  have hc : ‖(EuclideanSpace.single (⟨0, hm⟩ : Fin m) (2 : ℝ) : 𝔼)‖ = 2 := by simp
  have ht : -(Module.finrank ℝ 𝔼 : ℝ) < (2 : ℝ) := by
    rw [finrank_euclideanSpace_fin]
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have h2 := tStar_bump_ne_zero ht hc
  push_cast at h2
  set ψ := bumpSchwartz 𝔼 (EuclideanSpace.single (⟨0, hm⟩ : Fin m) (2 : ℝ))
  have h3 : ℓ 1 * ((radialNormalizer 𝔼 2)⁻¹ * tStar 𝔼 2 ψ) = 0 := by
    have := congrArg (fun S : 𝓢'(𝔼, ℂ) => S ψ) h1
    simpa using this
  rcases mul_eq_zero.1 h3 with h3 | h3
  · exact hℓ h3
  rcases mul_eq_zero.1 h3 with h3 | h3
  · exact inv_ne_zero hN h3
  · exact h2 h3

/-- **[Bra24b, Proposition 6 (vi)], as printed, fails**: `G[ZωT] = −4πρ²G[ωT]` is false for
`T = δ`. -/
theorem not_forall_signumFourierD_sLap_printed (hm : 0 < m) :
    ¬ ∀ T : CliffordDist m, IsTemperedD T →
      signumFourierD (sLap (vee T)) =
        (-(4 * (Real.pi : ℂ))) • sNormSqMul (signumFourierD (vee T)) := by
  intro h
  have h1 := h (deltaD m) isTemperedD_deltaD
  rw [(signumFourierD_sLap isTemperedD_deltaD).2, signumFourierD_vee, sNormSqMul,
    signumPartner_vee, fourierD_deltaD, ← distT_zero_eq_oneD hm, normSqMulD_distT,
    zero_add] at h1
  have hV : vee (distT m 2) ≠ 0 := fun h0 =>
    distT_two_ne_zero hm (by rw [← wedge_vee (distT m 2), h0, map_zero])
  have h2 : (-(4 * (Real.pi : ℂ) ^ 2) - -(4 * (Real.pi : ℂ))) • vee (distT m 2) = 0 := by
    rw [sub_smul, h1, sub_self]
  rcases smul_eq_zero.1 h2 with h3 | h3
  · have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    have h4 : (Real.pi : ℂ) * ((Real.pi : ℂ) - 1) = 0 := by linear_combination -h3 / 4
    rcases mul_eq_zero.1 h4 with h5 | h5
    · exact hπ h5
    · have h6 := congrArg Complex.re h5
      simp at h6
      linarith [Real.pi_gt_three]
  · exact hV h3

/-! ## Examples 11 and 13–20 -/

/-- **[Bra24b, Example 11]**: `rδ = 0`, `F[δ] = 1` and `∂_ρF[δ] = 0`, i.e. `0 ∈ [∂_ρ1]`. -/
theorem radialMulD_deltaD_fourierD (hm : 0 < m) :
    radialMulD (deltaD m) = 0 ∧ fourierD (deltaD m) = oneD m ∧
      (0 : CliffordSignum m) ∈ radialDerivD (oneD m) := by
  have hx : vecMulD (deltaD m) = 0 := by
    simpa [lmulD_one] using vecMulD_lmulD_deltaD (m := m) 1
  refine ⟨by rw [radialMulD, hx, neg_zero, map_zero], fourierD_deltaD, ⟨0, ?_, map_zero _⟩⟩
  show vecMulD 0 = eulerD (oneD m)
  rw [map_zero, ← distT_zero_eq_oneD hm, eulerD_distT (ClassicalAnalysis.zero_ne_neg_sub hm), zero_smul]

/-- **[Bra24b, Example 13]**: `−xT_λ = −U_{λ+1}`,
`F[−U_{λ+1}] = iπ^{−λ−1−m/2}Γ((λ + m + 2)/2)/Γ(−λ/2) U_{−λ−1−m}`, its `ξ`-image
`−iπ^{−λ−1−m/2}Γ((λ + m + 2)/2)/Γ(−λ/2) ˢT_{−λ−1−m}`, `rT_λ = ˢT_{λ+1}`, `G[rT_λ]` the same, and
`−(1/2πi)∂_ρF[T_λ]` the same, for `λ ≠ −m − 2ℓ, 2ℓ`. -/
theorem signumFourierD_radialMulD_distT (hm : 0 < m) {s : ℂ}
    (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l) (hs' : ∀ l : ℕ, s ≠ 2 * l) :
    -vecMulD (distT m s) = -distU m (s + 1) ∧
      fourierD (-distU m (s + 1)) = (Complex.I * ((Real.pi : ℂ) ^ (-s - 1 - m / 2) *
        Complex.Gamma ((s + m + 2) / 2) / Complex.Gamma (-s / 2))) • distU m (-s - 1 - m) ∧
      vee (fourierD (-distU m (s + 1))) = (-Complex.I * ((Real.pi : ℂ) ^ (-s - 1 - m / 2) *
        Complex.Gamma ((s + m + 2) / 2) / Complex.Gamma (-s / 2))) • signumT m (-s - 1 - m) ∧
      radialMulD (distT m s) = signumT m (s + 1) ∧
      signumFourierD (radialMulD (distT m s)) = (-Complex.I * ((Real.pi : ℂ) ^ (-s - 1 - m / 2) *
        Complex.Gamma ((s + m + 2) / 2) / Complex.Gamma (-s / 2))) • signumT m (-s - 1 - m) ∧
      (-Complex.I * ((Real.pi : ℂ) ^ (-s - 1 - m / 2) * Complex.Gamma ((s + m + 2) / 2) /
        Complex.Gamma (-s / 2))) • signumT m (-s - 1 - m) ∈
          (-(1 / (2 * Real.pi * Complex.I))) • radialDerivD (fourierD (distT m s)) := by
  have hs1 : ∀ l : ℕ, s + 1 ≠ -(m : ℂ) - 2 * l - 1 := fun l h =>
    hs (l + 1) (by push_cast; linear_combination h)
  have hs1' : ∀ l : ℕ, s + 1 ≠ 2 * l + 1 := fun l h => hs' l (by linear_combination h)
  have ha : -vecMulD (distT m s) = -distU m (s + 1) := by rw [vecMulD_distT]
  have hb : fourierD (-distU m (s + 1)) = (Complex.I * ((Real.pi : ℂ) ^ (-s - 1 - m / 2) *
      Complex.Gamma ((s + m + 2) / 2) / Complex.Gamma (-s / 2))) • distU m (-s - 1 - m) := by
    rw [fourierD_neg (isTemperedD_distU hm hs1), fourierD_distU hm hs1 hs1', ← neg_smul]
    congr 1
    · ring_nf
    · congr 1; ring
  have hc : vee (fourierD (-distU m (s + 1))) = (-Complex.I * ((Real.pi : ℂ) ^ (-s - 1 - m / 2) *
      Complex.Gamma ((s + m + 2) / 2) / Complex.Gamma (-s / 2))) • signumT m (-s - 1 - m) := by
    rw [hb, map_smul, vee_distU, smul_neg, ← neg_smul, neg_mul]
  have he : signumFourierD (radialMulD (distT m s)) = (-Complex.I * ((Real.pi : ℂ) ^
      (-s - 1 - m / 2) * Complex.Gamma ((s + m + 2) / 2) / Complex.Gamma (-s / 2))) •
        signumT m (-s - 1 - m) := by
    rw [radialMulD, signumFourierD_vee, ha, hc]
  refine ⟨ha, hb, hc, radialMulD_distT s, he, ?_⟩
  rw [← he]
  exact signumFourierD_radialMulD_mem (isTemperedD_distT hm hs) (gammaD_distT s)

/-- **[Bra24b, Example 14]**: `−xU_λ = T_{λ+1}`,
`F[T_{λ+1}] = π^{−λ−1−m/2}Γ((λ + m + 1)/2)/Γ(−(λ + 1)/2) T_{−λ−1−m}`, its `ξ`-image the same
multiple of `ˢU_{−λ−1−m}`, `rU_λ = ˢU_{λ+1}` and `G[rU_λ]` the same, for `λ ≠ −m − 2ℓ − 1` and
`λ + 1 ≠ 2ℓ`. -/
theorem signumFourierD_radialMulD_distU (hm : 0 < m) {s : ℂ}
    (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l - 1) (hs' : ∀ l : ℕ, s + 1 ≠ 2 * l) :
    -vecMulD (distU m s) = distT m (s + 1) ∧
      fourierD (distT m (s + 1)) = ((Real.pi : ℂ) ^ (-s - 1 - m / 2) *
        Complex.Gamma ((s + m + 1) / 2) / Complex.Gamma (-(s + 1) / 2)) • distT m (-s - 1 - m) ∧
      vee (fourierD (distT m (s + 1))) = ((Real.pi : ℂ) ^ (-s - 1 - m / 2) *
        Complex.Gamma ((s + m + 1) / 2) / Complex.Gamma (-(s + 1) / 2)) •
          signumU m (-s - 1 - m) ∧
      radialMulD (distU m s) = signumU m (s + 1) ∧
      signumFourierD (radialMulD (distU m s)) = ((Real.pi : ℂ) ^ (-s - 1 - m / 2) *
        Complex.Gamma ((s + m + 1) / 2) / Complex.Gamma (-(s + 1) / 2)) •
          signumU m (-s - 1 - m) := by
  have hs1 : ∀ l : ℕ, s + 1 ≠ -(m : ℂ) - 2 * l := fun l h => hs l (by linear_combination h)
  have ha : -vecMulD (distU m s) = distT m (s + 1) := by rw [vecMulD_distU, neg_neg]
  have hb : fourierD (distT m (s + 1)) = ((Real.pi : ℂ) ^ (-s - 1 - m / 2) *
      Complex.Gamma ((s + m + 1) / 2) / Complex.Gamma (-(s + 1) / 2)) • distT m (-s - 1 - m) := by
    rw [fourierD_distT hm hs1 hs']
    congr 1
    · ring_nf
    · congr 1; ring
  have hc : vee (fourierD (distT m (s + 1))) = ((Real.pi : ℂ) ^ (-s - 1 - m / 2) *
      Complex.Gamma ((s + m + 1) / 2) / Complex.Gamma (-(s + 1) / 2)) •
        signumU m (-s - 1 - m) := by
    rw [hb, map_smul, vee_distT]
  refine ⟨ha, hb, hc, radialMulD_distU s, ?_⟩
  rw [radialMulD, signumFourierD_vee, ha, hc]

/-- **[Bra24b, Example 15]**: for `T = x`: `1 ∈ [x⁻¹Ex] = [−ω∂_rx]`, `F[1] = δ`, `ˢω ∈ [∂_rx]` and
`G[ˢω] = ξδ`. -/
theorem signumFourierD_radialDerivD_vecMulD_oneD (hm : 0 < m) :
    oneD m ∈ divX (eulerD (vecMulD (oneD m))) ∧ fourierD (oneD m) = deltaD m ∧
      vee (oneD m) ∈ radialDerivD (vecMulD (oneD m)) ∧
      signumFourierD (vee (oneD m)) = vee (deltaD m) := by
  have h1 : ∀ l : ℕ, (1 : ℂ) ≠ -(m : ℂ) - 2 * l + 1 := fun l h => by
    have := congrArg Complex.re h
    simp at this
    have : (0 : ℝ) < m := by exact_mod_cast hm
    linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
  have h : oneD m ∈ divX (eulerD (vecMulD (oneD m))) := by
    show vecMulD (oneD m) = eulerD (vecMulD (oneD m))
    rw [← distT_zero_eq_oneD hm, vecMulD_distT, zero_add, eulerD_distU h1, one_smul]
  exact ⟨h, fourierD_oneD, ⟨_, h, rfl⟩, signumFourierD_vee_oneD⟩

/-- **[Bra24b, Example 16]**: for `T = δ`: `−∂δ ∈ [x⁻¹Eδ] = [−ω∂_rδ]`, `F[−∂δ] = −2πiy`,
`ξF[−∂δ] = 2πiˢρ` and `G[∂_rδ] = 2πiˢρ`. -/
theorem signumFourierD_radialDerivD_deltaD (hm : 0 < m) :
    -diracD (deltaD m) ∈ divX (eulerD (deltaD m)) ∧
      fourierD (-diracD (deltaD m)) = -(2 * Real.pi * Complex.I) • vecMulD (oneD m) ∧
      vee (fourierD (-diracD (deltaD m))) = (2 * Real.pi * Complex.I) • signumT m 1 ∧
      signumFourierD (vee (-diracD (deltaD m))) = (2 * Real.pi * Complex.I) • signumT m 1 := by
  have hF : fourierD (-diracD (deltaD m)) = -(2 * Real.pi * Complex.I) • vecMulD (oneD m) := by
    rw [fourierD_neg isTemperedD_deltaD.diracD, fourierD_diracD_deltaD, neg_smul]
  have hv : vee (fourierD (-diracD (deltaD m))) = (2 * Real.pi * Complex.I) • signumT m 1 := by
    rw [hF, map_smul, vee_vecMulD_oneD hm, smul_neg, neg_smul, neg_neg]
  exact ⟨neg_diracD_deltaD_mem_divX, hF, hv, by rw [signumFourierD_vee, hv]⟩

/-- **[Bra24b, Example 17]**: for `T = T_λ`, `λ ≠ −m − 2ℓ, 2ℓ`: `−ω∂_rT_λ = −∂T_λ = −λU_{λ−1}`,
`F[−λU_{λ−1}] = iλπ^{−λ+1−m/2}Γ((λ + m)/2)/Γ((−λ + 2)/2) U_{−λ+1−m}`, its `ξ`-image
`2iπ^{−λ+1−m/2}Γ((λ + m)/2)/Γ(−λ/2) ˢT_{−λ+1−m}`, `λˢT_{λ−1} ∈ [∂_rT_λ]`, `G[λˢT_{λ−1}]` the same,
and `2πiρF[T_λ]` the same. -/
theorem signumFourierD_radialDerivD_distT (hm : 0 < m) {s : ℂ}
    (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l) (hs' : ∀ l : ℕ, s ≠ 2 * l) :
    -diracD (distT m s) = -(s • distU m (s - 1)) ∧
      -(s • distU m (s - 1)) ∈ divX (eulerD (distT m s)) ∧
      fourierD (-(s • distU m (s - 1))) = (Complex.I * s * ((Real.pi : ℂ) ^ (-s + 1 - m / 2) *
        Complex.Gamma ((s + m) / 2) / Complex.Gamma ((-s + 2) / 2))) • distU m (-s + 1 - m) ∧
      vee (fourierD (-(s • distU m (s - 1)))) =
        (2 * Complex.I * ((Real.pi : ℂ) ^ (-s + 1 - m / 2) *
          Complex.Gamma ((s + m) / 2) / Complex.Gamma (-s / 2))) • signumT m (-s + 1 - m) ∧
      s • signumT m (s - 1) ∈ radialDerivD (distT m s) ∧
      signumFourierD (s • signumT m (s - 1)) =
        (2 * Complex.I * ((Real.pi : ℂ) ^ (-s + 1 - m / 2) *
          Complex.Gamma ((s + m) / 2) / Complex.Gamma (-s / 2))) • signumT m (-s + 1 - m) ∧
      (2 * Real.pi * Complex.I) • radialMulD (fourierD (distT m s)) =
        (2 * Complex.I * ((Real.pi : ℂ) ^ (-s + 1 - m / 2) * Complex.Gamma ((s + m) / 2) /
          Complex.Gamma (-s / 2))) • signumT m (-s + 1 - m) := by
  have hs0 : s ≠ 0 := by simpa using hs' 0
  have hT1 : ∀ l : ℕ, s - 1 ≠ -(m : ℂ) - 2 * l - 1 := fun l h => hs l (by linear_combination h)
  have hT1' : ∀ l : ℕ, s - 1 ≠ 2 * l + 1 := fun l h =>
    hs' (l + 1) (by push_cast; linear_combination h)
  have hΓ : Complex.Gamma (-s / 2) ≠ 0 :=
    Complex.Gamma_ne_zero fun n h => hs' n (by linear_combination -2 * h)
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have ha : -diracD (distT m s) = -(s • distU m (s - 1)) := by rw [diracD_distT hs]
  have hb : -(s • distU m (s - 1)) ∈ divX (eulerD (distT m s)) := by
    rw [← ha]; exact neg_diracD_mem_divX_eulerD (gammaD_distT s)
  have hc : fourierD (-(s • distU m (s - 1))) = (Complex.I * s * ((Real.pi : ℂ) ^ (-s + 1 - m / 2) *
      Complex.Gamma ((s + m) / 2) / Complex.Gamma ((-s + 2) / 2))) • distU m (-s + 1 - m) := by
    rw [fourierD_neg ((isTemperedD_distU hm hT1).smul s), fourierD_smul (isTemperedD_distU hm hT1),
      fourierD_distU hm hT1 hT1', smul_smul, ← neg_smul]
    congr 1
    · ring_nf
    · congr 1; ring
  have hd : vee (fourierD (-(s • distU m (s - 1)))) =
      (2 * Complex.I * ((Real.pi : ℂ) ^ (-s + 1 - m / 2) *
        Complex.Gamma ((s + m) / 2) / Complex.Gamma (-s / 2))) • signumT m (-s + 1 - m) := by
    rw [hc, map_smul, vee_distU, smul_neg, ← neg_smul]
    congr 1
    rw [show (-s + 2) / 2 = -s / 2 + 1 by ring, Complex.Gamma_add_one _ (by simpa using hs0)]
    field_simp
  have hf : signumFourierD (s • signumT m (s - 1)) =
      (2 * Complex.I * ((Real.pi : ℂ) ^ (-s + 1 - m / 2) *
        Complex.Gamma ((s + m) / 2) / Complex.Gamma (-s / 2))) • signumT m (-s + 1 - m) := by
    rw [show s • signumT m (s - 1) = vee (-(s • distU m (s - 1))) by
      rw [map_neg, map_smul, vee_distU, smul_neg, neg_neg], signumFourierD_vee, hd]
  refine ⟨ha, hb, hc, hd, (radialDeriv_distT_signumU hs).1, hf, ?_⟩
  rw [fourierD_distT hm hs hs', radialMulD, map_smul, ← smul_neg, map_smul, ← radialMulD,
    radialMulD_distT, smul_smul]
  congr 1
  · rw [show -s + 1 - (m : ℂ) / 2 = (-s - m / 2) + 1 by ring, Complex.cpow_add _ _ hπ,
      Complex.cpow_one]
    ring
  · congr 1; ring

/-- **[Bra24b, Example 18]**: for `T = U_λ`: `−ω∂_rU_λ = λT_{λ−1}`,
`F[λT_{λ−1}] = λπ^{−λ+1−m/2}Γ((λ − 1 + m)/2)/Γ((−λ + 1)/2) T_{−λ+1−m}`, its `ξ`-image the same
multiple of `ˢU_{−λ+1−m}`, `λˢU_{λ−1} ∈ [∂_rU_λ]` and `G[λˢU_{λ−1}]` the same; and `2πiρF[U_λ]` is
`(λ + m − 1)/λ` times it, so not equal to it for `m ≠ 1`, `U_λ` not being radial. For
`λ ∉ {−m + 1 − n}`, `λ ≠ 2ℓ + 1`. -/
theorem signumFourierD_radialDerivD_distU (hm : 0 < m) {s : ℂ}
    (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l - 1) (hs₁ : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l + 1)
    (hs' : ∀ l : ℕ, s ≠ 2 * l + 1) :
    s • distT m (s - 1) ∈ divX (eulerD (distU m s)) ∧
      fourierD (s • distT m (s - 1)) = (s * ((Real.pi : ℂ) ^ (-s + 1 - m / 2) *
        Complex.Gamma ((s - 1 + m) / 2) / Complex.Gamma ((-s + 1) / 2))) • distT m (-s + 1 - m) ∧
      vee (fourierD (s • distT m (s - 1))) = (s * ((Real.pi : ℂ) ^ (-s + 1 - m / 2) *
        Complex.Gamma ((s - 1 + m) / 2) / Complex.Gamma ((-s + 1) / 2))) •
          signumU m (-s + 1 - m) ∧
      s • signumU m (s - 1) ∈ radialDerivD (distU m s) ∧
      signumFourierD (s • signumU m (s - 1)) = (s * ((Real.pi : ℂ) ^ (-s + 1 - m / 2) *
        Complex.Gamma ((s - 1 + m) / 2) / Complex.Gamma ((-s + 1) / 2))) •
          signumU m (-s + 1 - m) ∧
      (2 * Real.pi * Complex.I) • radialMulD (fourierD (distU m s)) =
        ((s + m - 1) * ((Real.pi : ℂ) ^ (-s + 1 - m / 2) * Complex.Gamma ((s - 1 + m) / 2) /
          Complex.Gamma ((-s + 1) / 2))) • signumU m (-s + 1 - m) := by
  have hT1 : ∀ l : ℕ, s - 1 ≠ -(m : ℂ) - 2 * l := fun l h => hs₁ l (by linear_combination h)
  have hT1' : ∀ l : ℕ, s - 1 ≠ 2 * l := fun l h => hs' l (by linear_combination h)
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have ha : s • distT m (s - 1) ∈ divX (eulerD (distU m s)) := by
    show vecMulD _ = _
    rw [map_smul, vecMulD_distT, sub_add_cancel, eulerD_distU hs₁]
  have hb : fourierD (s • distT m (s - 1)) = (s * ((Real.pi : ℂ) ^ (-s + 1 - m / 2) *
      Complex.Gamma ((s - 1 + m) / 2) / Complex.Gamma ((-s + 1) / 2))) • distT m (-s + 1 - m) := by
    rw [fourierD_smul (isTemperedD_distT hm hT1), fourierD_distT hm hT1 hT1', smul_smul]
    congr 1
    · ring_nf
    · congr 1; ring
  have hc : vee (fourierD (s • distT m (s - 1))) = (s * ((Real.pi : ℂ) ^ (-s + 1 - m / 2) *
      Complex.Gamma ((s - 1 + m) / 2) / Complex.Gamma ((-s + 1) / 2))) •
        signumU m (-s + 1 - m) := by
    rw [hb, map_smul, vee_distT]
  refine ⟨ha, hb, hc, (radialDeriv_distU_signumT hs₁).1, ?_, ?_⟩
  · rw [← vee_distT, ← map_smul, signumFourierD_vee, hc]
  · have hz : (s - 1 + m) / 2 ≠ 0 := fun h => hs₁ 0 (by push_cast; linear_combination 2 * h)
    rw [fourierD_distU hm hs hs', radialMulD, map_smul, ← smul_neg, map_smul, ← radialMulD,
      radialMulD_distU, smul_smul]
    congr 1
    · rw [show (s + m + 1) / 2 = (s - 1 + m) / 2 + 1 by ring, Complex.Gamma_add_one _ hz,
        show -s + 1 - (m : ℂ) / 2 = (-s - m / 2) + 1 by ring, Complex.cpow_add _ _ hπ,
        Complex.cpow_one]
      ring_nf
      rw [Complex.I_sq]
      ring
    · congr 1; ring

/-- **[Bra24b, Example 19]**: for `T = x`: `F[x] = −(1/2πi)∂δ`, `∂_ξF[x] = ((m − 1)/2πi)∂_ρδ`,
`ωx = −ˢr`, `G[−ˢr] = (1/2πi)∂_ρδ` and `−∂_ξξG[−ˢr] = ((m − 1)/2πi)∂_ρδ`. -/
theorem signumFourierD_vecMulD_oneD (hm : 0 < m) :
    fourierD (vecMulD (oneD m)) = -(1 / (2 * Real.pi * Complex.I)) • diracD (deltaD m) ∧
      angularDerivD (fourierD (vecMulD (oneD m))) ∈
        (((m : ℂ) - 1) / (2 * Real.pi * Complex.I)) • radialDerivD (deltaD m) ∧
      vee (vecMulD (oneD m)) = -signumT m 1 ∧
      signumFourierD (-signumT m 1) ∈ (1 / (2 * Real.pi * Complex.I)) • radialDerivD (deltaD m) ∧
      angularDerivD (wedge (signumFourierD (-signumT m 1))) ∈
        (((m : ℂ) - 1) / (2 * Real.pi * Complex.I)) • radialDerivD (deltaD m) := by
  have hγ : gammaD (diracD (deltaD m)) = ((m : ℂ) - 1) • diracD (deltaD m) := by
    have h := gammaD_diracDeltaPow_odd (m := m) 0
    rwa [show 2 * 0 + 1 = 0 + 1 from rfl, diracDeltaPow_succ, diracDeltaPow_zero] at h
  have hF := fourierD_vecMulD_oneD (m := m)
  have hA : angularDerivD (fourierD (vecMulD (oneD m))) ∈
      (((m : ℂ) - 1) / (2 * Real.pi * Complex.I)) • radialDerivD (deltaD m) := by
    refine ⟨vee (-diracD (deltaD m)), ⟨_, neg_diracD_deltaD_mem_divX, rfl⟩, ?_⟩
    show _ • vee (-diracD (deltaD m)) = _
    rw [hF, angularDerivD, map_smul, map_smul, hγ, map_smul, map_neg, smul_neg, smul_smul,
      ← neg_smul]
    congr 1
    ring
  have hG : signumFourierD (-signumT m 1) ∈
      (1 / (2 * Real.pi * Complex.I)) • radialDerivD (deltaD m) := by
    refine ⟨vee (-diracD (deltaD m)), ⟨_, neg_diracD_deltaD_mem_divX, rfl⟩, ?_⟩
    show _ • vee (-diracD (deltaD m)) = _
    rw [← vee_vecMulD_oneD hm, signumFourierD_vee, hF, map_smul, map_neg, smul_neg, neg_smul]
  refine ⟨hF, hA, vee_vecMulD_oneD hm, hG, ?_⟩
  rw [← vee_vecMulD_oneD hm, signumFourierD_vee, wedge_vee]
  exact hA

/-- **[Bra24b, Example 20]**: for `T = ω`: `F[ω] = −iΓ((m + 1)/2)/π^{(m+1)/2} U_{−m}`,
`∂_ξF[ω] = −i(1 − m)Γ((m + 1)/2)/π^{(m+1)/2} ˢT_{−m}`, `ωω = −ˢ1`,
`G[−ˢ1] = iΓ((m + 1)/2)/π^{(m+1)/2} ˢT_{−m}` and
`−∂_ξξG[−ˢ1] = −i(1 − m)Γ((m + 1)/2)/π^{(m+1)/2} ˢT_{−m}`. -/
theorem signumFourierD_distU_zero (hm : 0 < m) :
    fourierD (distU m 0) = (-Complex.I * hilbertConst 𝔼) • distU m (-m) ∧
      angularDerivD (fourierD (distU m 0)) =
        (-Complex.I * (1 - m) * hilbertConst 𝔼) • signumT m (-m) ∧
      vee (distU m 0) = -signumT m 0 ∧
      signumFourierD (-signumT m 0) = (Complex.I * hilbertConst 𝔼) • signumT m (-m) ∧
      angularDerivD (wedge (signumFourierD (-signumT m 0))) =
        (-Complex.I * (1 - m) * hilbertConst 𝔼) • signumT m (-m) := by
  have hA : angularDerivD (fourierD (distU m 0)) =
      (-Complex.I * (1 - m) * hilbertConst 𝔼) • signumT m (-m) := by
    rw [fourierD_distU_zero hm, angularDerivD, map_smul, map_smul, ← angularDerivD,
      angularDerivD_distU, smul_smul]
    congr 1
    ring
  have hv : vee (distU m 0) = -signumT m 0 := vee_distU 0
  refine ⟨fourierD_distU_zero hm, hA, hv, ?_, ?_⟩
  · rw [← hv, signumFourierD_vee, fourierD_distU_zero hm, map_smul, vee_distU, smul_neg,
      ← neg_smul, neg_mul, neg_neg]
  · rw [← hv, signumFourierD_vee, wedge_vee, hA]

/-! ## Examples 1 and 2 -/

/-- **[Bra24b, Example 1]**, corrected: for `λ ≠ −m − 2ℓ, 2ℓ`,
`F[∂T_λ] = F[λU_{λ−1}] = λ(−i)π^{−λ+1−m/2}Γ((λ + m)/2)/Γ((−λ + 2)/2) U_{−λ+1−m}
= 2iπ^{−λ+1−m/2}Γ((λ + m)/2)/Γ(−λ/2) U_{−λ+1−m}` and
`2πiyF[T_λ] = 2πiyπ^{−λ−m/2}Γ((λ + m)/2)/Γ(−λ/2) T_{−λ−m}
= 2iπ^{−λ+1−m/2}Γ((λ + m)/2)/Γ(−λ/2) U_{−λ+1−m}`: `2πiy` is the Fourier symbol of `∂`. -/
theorem fourierD_diracD_distT (hm : 0 < m) {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l)
    (hs' : ∀ l : ℕ, s ≠ 2 * l) :
    fourierD (diracD (distT m s)) = fourierD (s • distU m (s - 1)) ∧
      fourierD (s • distU m (s - 1)) = (s * -Complex.I * ((Real.pi : ℂ) ^ (-s + 1 - m / 2) *
        Complex.Gamma ((s + m) / 2) / Complex.Gamma ((-s + 2) / 2))) • distU m (-s + 1 - m) ∧
      fourierD (s • distU m (s - 1)) = (2 * Complex.I * ((Real.pi : ℂ) ^ (-s + 1 - m / 2) *
        Complex.Gamma ((s + m) / 2) / Complex.Gamma (-s / 2))) • distU m (-s + 1 - m) ∧
      (2 * Real.pi * Complex.I) • vecMulD (fourierD (distT m s)) =
        (2 * Real.pi * Complex.I) • vecMulD (((Real.pi : ℂ) ^ (-s - m / 2) *
          Complex.Gamma ((s + m) / 2) / Complex.Gamma (-s / 2)) • distT m (-s - m)) ∧
      (2 * Real.pi * Complex.I) • vecMulD (fourierD (distT m s)) =
        (2 * Complex.I * ((Real.pi : ℂ) ^ (-s + 1 - m / 2) *
          Complex.Gamma ((s + m) / 2) / Complex.Gamma (-s / 2))) • distU m (-s + 1 - m) := by
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hU1 : ∀ l : ℕ, s - 1 ≠ -(m : ℂ) - 2 * l - 1 := fun l h => hs l (by linear_combination h)
  have hU1' : ∀ l : ℕ, s - 1 ≠ 2 * l + 1 := fun l h => hs' (l + 1) (by
    push_cast; linear_combination h)
  have h2 : fourierD (s • distU m (s - 1)) = (s * -Complex.I * ((Real.pi : ℂ) ^ (-s + 1 - m / 2) *
      Complex.Gamma ((s + m) / 2) / Complex.Gamma ((-s + 2) / 2))) • distU m (-s + 1 - m) := by
    rw [fourierD_smul (isTemperedD_distU hm hU1), fourierD_distU hm hU1 hU1', smul_smul]
    congr 1
    · ring_nf
    · congr 1; ring
  have h5 : fourierD (distT m s) = ((Real.pi : ℂ) ^ (-s - m / 2) *
      Complex.Gamma ((s + m) / 2) / Complex.Gamma (-s / 2)) • distT m (-s - m) :=
    fourierD_distT hm hs hs'
  refine ⟨by rw [diracD_distT hs], h2, ?_, by rw [h5], ?_⟩
  · rw [h2]
    have hz : -s / 2 ≠ 0 := fun h => hs' 0 (by push_cast; linear_combination -2 * h)
    congr 1
    rw [show (-s + 2) / 2 = -s / 2 + 1 by ring, Complex.Gamma_add_one _ hz]
    by_cases hΓ : Complex.Gamma (-s / 2) = 0
    · simp [hΓ]
    · have hs0 : s ≠ 0 := fun h => hz (by rw [h]; simp)
      field_simp
  · rw [h5, map_smul, vecMulD_distT, smul_smul]
    congr 1
    · rw [show -s + 1 - (m : ℂ) / 2 = (-s - m / 2) + 1 by ring, Complex.cpow_add _ _ hπ,
        Complex.cpow_one]
      ring
    · congr 1; ring

/-- **[Bra24b, Example 2]**: for `λ ≠ −m − 2ℓ, 2ℓ`,
`F[xT_λ] = F[U_{λ+1}] = (−i)π^{−λ−1−m/2}Γ((λ + m + 2)/2)/Γ(−λ/2) U_{−λ−1−m}
= (−i)π^{−λ−1−m/2}((λ + m)/2)Γ((λ + m)/2)/Γ(−λ/2) U_{−λ−1−m}` and
`−(1/2πi)∂F[T_λ] = −(1/2πi)∂[π^{−λ−m/2}Γ((λ + m)/2)/Γ(−λ/2) T_{−λ−m}]
= (1/2i)π^{−λ−1−m/2}(λ + m)Γ((λ + m)/2)/Γ(−λ/2) U_{−λ−1−m}`: `−(1/2πi)∂_y` is the Fourier symbol
of `x`. -/
theorem fourierD_vecMulD_distT (hm : 0 < m) {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l)
    (hs' : ∀ l : ℕ, s ≠ 2 * l) :
    fourierD (vecMulD (distT m s)) = fourierD (distU m (s + 1)) ∧
      fourierD (distU m (s + 1)) = (-Complex.I * ((Real.pi : ℂ) ^ (-s - 1 - m / 2) *
        Complex.Gamma ((s + m + 2) / 2) / Complex.Gamma (-s / 2))) • distU m (-s - 1 - m) ∧
      fourierD (distU m (s + 1)) = (-Complex.I * ((Real.pi : ℂ) ^ (-s - 1 - m / 2) *
        ((s + m) / 2) * Complex.Gamma ((s + m) / 2) / Complex.Gamma (-s / 2))) •
          distU m (-s - 1 - m) ∧
      -(1 / (2 * Real.pi * Complex.I)) • diracD (fourierD (distT m s)) =
        -(1 / (2 * Real.pi * Complex.I)) • diracD (((Real.pi : ℂ) ^ (-s - m / 2) *
          Complex.Gamma ((s + m) / 2) / Complex.Gamma (-s / 2)) • distT m (-s - m)) ∧
      -(1 / (2 * Real.pi * Complex.I)) • diracD (fourierD (distT m s)) =
        (1 / (2 * Complex.I) * ((Real.pi : ℂ) ^ (-s - 1 - m / 2) * (s + m) *
          Complex.Gamma ((s + m) / 2) / Complex.Gamma (-s / 2))) • distU m (-s - 1 - m) := by
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hU1 : ∀ l : ℕ, s + 1 ≠ -(m : ℂ) - 2 * l - 1 := fun l h => hs (l + 1) (by
    push_cast; linear_combination h)
  have hU1' : ∀ l : ℕ, s + 1 ≠ 2 * l + 1 := fun l h => hs' l (by linear_combination h)
  have h2 : fourierD (distU m (s + 1)) = (-Complex.I * ((Real.pi : ℂ) ^ (-s - 1 - m / 2) *
      Complex.Gamma ((s + m + 2) / 2) / Complex.Gamma (-s / 2))) • distU m (-s - 1 - m) := by
    rw [fourierD_distU hm hU1 hU1']
    congr 1
    · ring_nf
    · congr 1; ring
  have h4 : fourierD (distT m s) = ((Real.pi : ℂ) ^ (-s - m / 2) *
      Complex.Gamma ((s + m) / 2) / Complex.Gamma (-s / 2)) • distT m (-s - m) :=
    fourierD_distT hm hs hs'
  have hT : ∀ l : ℕ, -s - (m : ℂ) ≠ -(m : ℂ) - 2 * l := fun l h => hs' l (by
    linear_combination -h)
  refine ⟨by rw [vecMulD_distT], h2, ?_, by rw [h4], ?_⟩
  · rw [h2]
    have hz : (s + m) / 2 ≠ 0 := fun h => hs 0 (by push_cast; linear_combination 2 * h)
    congr 1
    rw [show (s + m + 2) / 2 = (s + m) / 2 + 1 by ring, Complex.Gamma_add_one _ hz]
    ring
  · rw [h4, map_smul, diracD_distT hT, smul_smul, smul_smul]
    congr 1
    · rw [show -s - (m : ℂ) / 2 = (-s - 1 - m / 2) + 1 by ring, Complex.cpow_add _ _ hπ,
        Complex.cpow_one]
      field_simp
      ring
    · congr 1; ring

end CliffordAnalysis
