/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Distribution.TemperedClifford
public import CliffordAnalysis.Distribution.NormalizedFamilies
public import ClassicalAnalysis.Fourier.SolidHarmonicFourier

/-!
# The Fourier transforms of `δ`, `1`, `T_λ` and `U_λ`

[Bra24b, §2]. The distributions `T_λ = Fp r^λ` and `U_λ = ω Fp r^λ` of [Bra24a]
(`distT`, `distU`, `Distribution/RadialFamilies.lean`) are tempered off the poles of their
normalizations, `T_λ` the restriction of `π^{−(λ+m)/2}Γ((λ + m)/2) T*_λ` and `U_λ` of
`π^{−(λ+m+1)/2}Γ((λ + m + 1)/2) U*_λ` (`tStar`, `uStar` of
`ClassicalAnalysis/NormalizedRadial/Fourier.lean`), and their Fourier transforms are read off
`F[T*_λ] = T*_{−λ−m}`, `F[U*_λ] = −iU*_{−λ−m}`:

* `ofCoordT` — `ℓ ↦ ℓ(a)S`, the distribution `Sa` for a scalar tempered `S` and a constant `a`;
* `isTemperedD_deltaD`, `oneD`, `distT_zero_eq_oneD` — `δ` is tempered, `⟨1, φ⟩ = ∫ φ` and
  `T_0 = 1`; `fourierD_deltaD`, `fourierD_oneD` — `F[δ] = 1`, `F[1] = δ`;
* `restrictT_tempT`, `restrictT_tempU`, `isTemperedD_distT`, `isTemperedD_distU` — `T_λ`,
  `U_λ` tempered for `λ ∉ {−m − 2ℓ}`, resp. `{−m − 2ℓ − 1}`;
* `fourierD_distT` — **`F[T_λ] = π^{−λ−m/2}Γ((λ + m)/2)/Γ(−λ/2) T_{−λ−m}`**,
  `λ ≠ −m − 2ℓ, 2ℓ`; `fourierD_distU` —
  **`F[U_λ] = −iπ^{−λ−m/2}Γ((λ + m + 1)/2)/Γ((−λ + 1)/2) U_{−λ−m}`**, `λ ≠ −m − 2ℓ − 1, 2ℓ + 1`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open scoped Distributions SchwartzMap FourierTransform LineDeriv ContDiff InnerProductSpace

namespace CliffordAnalysis

open ClassicalAnalysis MeasureTheory

variable {m : ℕ}

set_option hygiene false in
local notation "𝔼" => EuclideanSpace ℝ (Fin m)

/-! ## Distributions `Sa` with a scalar tempered `S` -/

/-- **The distribution `Sa`**, `ℓ ↦ ℓ(a)S`, for a scalar tempered distribution `S` and a constant
`a ∈ ℂ ⊗ ℝ_{0,m}`. -/
def ofCoordT (a : ComplexClifford m) (S : 𝓢'(𝔼, ℂ)) : CliffordTempered m where
  toFun ℓ := ℓ a • S
  map_add' ℓ ℓ' := add_smul (ℓ a) (ℓ' a) S
  map_smul' c ℓ := mul_smul c (ℓ a) S

@[simp] theorem ofCoordT_apply (a : ComplexClifford m) (S : 𝓢'(𝔼, ℂ))
    (ℓ : Module.Dual ℂ (ComplexClifford m)) : ofCoordT a S ℓ = ℓ a • S := rfl

theorem pairT_ofCoordT (a : ComplexClifford m) (S : 𝓢'(𝔼, ℂ)) (ψ : 𝓢(𝔼, ℂ)) :
    pairT (ofCoordT a S) ψ = S ψ • a :=
  complexClifford_ext_dual fun ℓ => by
    rw [dual_pairT, ofCoordT_apply, map_smul, smul_eq_mul, mul_comm]; rfl

theorem restrictT_ofCoordT_apply (a : ComplexClifford m) (S : 𝓢'(𝔼, ℂ))
    (φ : 𝓓(euclideanOpens m, ℝ)) :
    restrictT (ofCoordT a S) φ = S (testSchwartz φ.contDiff φ.hasCompactSupport) • a := by
  rw [restrictT_apply, pairT_ofCoordT]

theorem fourierT_ofCoordT (a : ComplexClifford m) (S : 𝓢'(𝔼, ℂ)) :
    fourierT (ofCoordT a S) = ofCoordT a (𝓕 S) := by
  ext ℓ : 1
  simp [FourierTransform.fourier_smul]

theorem ofCoordT_smul (a : ComplexClifford m) (c : ℂ) (S : 𝓢'(𝔼, ℂ)) :
    ofCoordT a (c • S) = c • ofCoordT a S := by
  ext ℓ : 1
  simp [smul_smul, mul_comm]

/-! ## `δ` and `1` -/

/-- `δ` is the restriction of the tempered `δ`. -/
theorem deltaD_eq_restrictT : deltaD m = restrictT (ofCoordT 1 (TemperedDistribution.delta 0)) := by
  ext φ
  rw [restrictT_ofCoordT_apply, TemperedDistribution.delta_apply, testSchwartz_apply, map_zero,
    deltaD_apply]

/-- **`δ` is tempered.** -/
theorem isTemperedD_deltaD : IsTemperedD (deltaD m) := ⟨_, deltaD_eq_restrictT.symm⟩

variable (m) in
/-- **The constant distribution `1`**, `⟨1, φ⟩ = ∫ φ`. -/
def oneD : CliffordDist m := restrictT (ofCoordT 1 (volume.toTemperedDistribution))

theorem isTemperedD_oneD : IsTemperedD (oneD m) := ⟨_, rfl⟩

/-- **`F[δ] = 1`.** -/
theorem fourierD_deltaD : fourierD (deltaD m) = oneD m := by
  rw [deltaD_eq_restrictT, fourierD_restrictT, fourierT_ofCoordT,
    TemperedDistribution.fourier_delta_zero, oneD]

/-- **`F[1] = δ`.** -/
theorem fourierD_oneD : fourierD (oneD m) = deltaD m := by
  rw [oneD, fourierD_restrictT, fourierT_ofCoordT, fourier_volume_eq_delta, deltaD_eq_restrictT]

/-! ## `T_λ` and `U_λ` as tempered distributions -/

/-- The tempered `T_λ`, `π^{−(λ+m)/2}Γ((λ + m)/2) T*_λ`. -/
def tempT (s : ℂ) : CliffordTempered m :=
  ofCoordT 1 ((radialNormalizer 𝔼 s)⁻¹ • tStar 𝔼 s)

/-- The tempered `U_λ`, `π^{−(λ+m+1)/2}Γ((λ + m + 1)/2) U*_λ`, coordinatewise. -/
def tempU (s : ℂ) : CliffordTempered m :=
  ∑ j, ofCoordT (cliffordE j)
    ((radialNormalizer 𝔼 (s + 1))⁻¹ • uStar 𝔼 (EuclideanSpace.single j (1 : ℝ)) s)

/-- **`T_λ` is the restriction of the tempered `T_λ`**, `λ ≠ −m − 2ℓ`. -/
theorem restrictT_tempT (hm : 0 < m) {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l) :
    restrictT (tempT s) = distT m s := by
  have hN : piCpowGammaInv ((s + m) / 2) ≠ 0 := piCpowGammaInv_ne_zero (ClassicalAnalysis.half_ne_neg_natCast hs)
  ext φ
  have h := distTStar_apply_eq_tStar hm s φ
  rw [distTStar_of_ne hs, LinearMap.smul_apply] at h
  rw [tempT, restrictT_ofCoordT_apply, smul_apply, smul_eq_mul, radialNormalizer_eq_piCpowGammaInv,
    mul_smul, ← h, smul_smul, inv_mul_cancel₀ hN, one_smul]

/-- **`U_λ` is the restriction of the tempered `U_λ`**, `λ ≠ −m − 2ℓ − 1`. -/
theorem restrictT_tempU (hm : 0 < m) {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l - 1) :
    restrictT (tempU s) = distU m s := by
  have hs' : ∀ l : ℕ, s + 1 ≠ -(m : ℂ) - 2 * l := fun l h => hs l (by linear_combination h)
  have hN : piCpowGammaInv ((s + m + 1) / 2) ≠ 0 := by
    rw [show (s + m + 1) / 2 = (s + 1 + m) / 2 by ring]
    exact piCpowGammaInv_ne_zero (ClassicalAnalysis.half_ne_neg_natCast hs')
  ext φ
  have h := distUStar_apply_eq_uStar hm s φ
  rw [distUStar_of_ne hs, LinearMap.smul_apply] at h
  rw [tempU, map_sum, LinearMap.sum_apply]
  simp_rw [restrictT_ofCoordT_apply, smul_apply, smul_eq_mul, radialNormalizer_eq_piCpowGammaInv,
    show (s + 1 + m) / 2 = (s + m + 1) / 2 by ring, mul_smul, ← Finset.smul_sum, ← h, smul_smul,
    inv_mul_cancel₀ hN, one_smul]

/-- **`T_λ` is tempered** for `λ ≠ −m − 2ℓ`. -/
theorem isTemperedD_distT (hm : 0 < m) {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l) :
    IsTemperedD (distT m s) := ⟨_, restrictT_tempT hm hs⟩

/-- **`U_λ` is tempered** for `λ ≠ −m − 2ℓ − 1`. -/
theorem isTemperedD_distU (hm : 0 < m) {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l - 1) :
    IsTemperedD (distU m s) := ⟨_, restrictT_tempU hm hs⟩

/-- **`T_0 = 1`.** -/
theorem distT_zero_eq_oneD (hm : 0 < m) : distT m 0 = oneD m := by
  have hs : ∀ l : ℕ, (0 : ℂ) ≠ -(m : ℂ) - 2 * l := fun l h => by
    have := congrArg Complex.re h
    simp at this
    have : (0 : ℝ) < m := by exact_mod_cast hm
    linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
  rw [← restrictT_tempT hm hs, oneD, tempT]
  congr 2
  have hd : -(Module.finrank ℝ 𝔼 : ℝ) < (0 : ℂ).re := by
    simp only [finrank_euclideanSpace_fin, Complex.zero_re]
    exact neg_neg_of_pos (by exact_mod_cast hm)
  have hN : radialNormalizer 𝔼 0 ≠ 0 := by
    have h := ClassicalAnalysis.half_ne_neg_natCast hs
    simp only [zero_add] at h
    rw [radialNormalizer_eq_piCpowGammaInv, zero_add]
    exact piCpowGammaInv_ne_zero h
  ext φ
  change _ = ∫ x, φ x
  rw [smul_apply, (isFunctionDist_tStar hd).apply, smul_eq_mul]
  simp only [Complex.cpow_zero, mul_one]
  rw [integral_const_mul, inv_mul_cancel_left₀ hN]

/-- The constant of `F[T_λ]`: `π^{−λ−m/2}Γ((λ + m)/2)/Γ(−λ/2)`. -/
theorem radialNormalizer_inv_mul (s : ℂ) :
    (radialNormalizer 𝔼 s)⁻¹ * radialNormalizer 𝔼 (-s - m) =
      (Real.pi : ℂ) ^ (-s - m / 2) * Complex.Gamma ((s + m) / 2) / Complex.Gamma (-s / 2) := by
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  rw [radialNormalizer, radialNormalizer, finrank_euclideanSpace_fin,
    show (-s - m + m) / 2 = -s / 2 by ring, mul_inv, inv_inv]
  have e : (Real.pi : ℂ) ^ (-s - m / 2) =
      ((Real.pi : ℂ) ^ ((s + m) / 2))⁻¹ * (Real.pi : ℂ) ^ (-s / 2) := by
    rw [← Complex.cpow_neg, ← Complex.cpow_add _ _ hπ]; congr 1; ring
  rw [e, div_eq_mul_inv _ (Complex.Gamma (-s / 2))]
  ring

/-- **[Bra24b, §2], p. 6: `F[T_λ] = π^{−λ−m/2}Γ((λ + m)/2)/Γ(−λ/2) T_{−λ−m}`** for
`λ ≠ −m − 2ℓ` and `λ ≠ 2ℓ`. -/
theorem fourierD_distT (hm : 0 < m) {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l)
    (hs' : ∀ l : ℕ, s ≠ 2 * l) :
    fourierD (distT m s) =
      ((Real.pi : ℂ) ^ (-s - m / 2) * Complex.Gamma ((s + m) / 2) / Complex.Gamma (-s / 2)) •
        distT m (-s - m) := by
  have : Nontrivial 𝔼 := Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  have ht : ∀ l : ℕ, -s - (m : ℂ) ≠ -(m : ℂ) - 2 * l := fun l h => hs' l (by linear_combination -h)
  rw [← restrictT_tempT hm hs, fourierD_restrictT, tempT, fourierT_ofCoordT,
    FourierTransform.fourier_smul, fourier_tStar, finrank_euclideanSpace_fin,
    ← restrictT_tempT hm ht, tempT, ← radialNormalizer_inv_mul s, ← map_smul,
    ← ofCoordT_smul, smul_smul]
  have hN : radialNormalizer 𝔼 (-s - m) ≠ 0 := by
    rw [radialNormalizer_eq_piCpowGammaInv]
    exact piCpowGammaInv_ne_zero (ClassicalAnalysis.half_ne_neg_natCast ht)
  rw [mul_assoc, mul_inv_cancel₀ hN, mul_one]

/-- The constant of `F[U_λ]`: `π^{−λ−m/2}Γ((λ + m + 1)/2)/Γ((−λ + 1)/2)`. -/
theorem radialNormalizer_inv_mul_succ (s : ℂ) :
    (radialNormalizer 𝔼 (s + 1))⁻¹ * radialNormalizer 𝔼 (-s - m + 1) =
      (Real.pi : ℂ) ^ (-s - m / 2) * Complex.Gamma ((s + m + 1) / 2) /
        Complex.Gamma ((-s + 1) / 2) := by
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  rw [radialNormalizer, radialNormalizer, finrank_euclideanSpace_fin,
    show (-s - m + 1 + m) / 2 = (-s + 1) / 2 by ring,
    show (s + 1 + m) / 2 = (s + m + 1) / 2 by ring, mul_inv, inv_inv]
  have e : (Real.pi : ℂ) ^ (-s - m / 2) =
      ((Real.pi : ℂ) ^ ((s + m + 1) / 2))⁻¹ * (Real.pi : ℂ) ^ ((-s + 1) / 2) := by
    rw [← Complex.cpow_neg, ← Complex.cpow_add _ _ hπ]; congr 1; ring
  rw [e, div_eq_mul_inv _ (Complex.Gamma ((-s + 1) / 2))]
  ring

/-- **[Bra24b, §2], p. 6: `F[U_λ] = −iπ^{−λ−m/2}Γ((λ + m + 1)/2)/Γ((−λ + 1)/2) U_{−λ−m}`** for
`λ ≠ −m − 2ℓ − 1` and `λ ≠ 2ℓ + 1`. -/
theorem fourierD_distU (hm : 0 < m) {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l - 1)
    (hs' : ∀ l : ℕ, s ≠ 2 * l + 1) :
    fourierD (distU m s) =
      (-Complex.I * ((Real.pi : ℂ) ^ (-s - m / 2) * Complex.Gamma ((s + m + 1) / 2) /
        Complex.Gamma ((-s + 1) / 2))) • distU m (-s - m) := by
  have : Nontrivial 𝔼 := Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  have ht : ∀ l : ℕ, -s - (m : ℂ) ≠ -(m : ℂ) - 2 * l - 1 := fun l h =>
    hs' l (by linear_combination -h)
  have ht' : ∀ l : ℕ, -s - (m : ℂ) + 1 ≠ -(m : ℂ) - 2 * l := fun l h =>
    ht l (by linear_combination h)
  have hN : radialNormalizer 𝔼 (-s - m + 1) ≠ 0 := by
    rw [radialNormalizer_eq_piCpowGammaInv]
    exact piCpowGammaInv_ne_zero (ClassicalAnalysis.half_ne_neg_natCast ht')
  rw [← restrictT_tempU hm hs, fourierD_restrictT, ← restrictT_tempU hm ht, ← map_smul]
  congr 1
  rw [tempU, tempU, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [fourierT_ofCoordT, FourierTransform.fourier_smul, fourier_uStar, finrank_euclideanSpace_fin,
    ← ofCoordT_smul, smul_smul, smul_smul, ← radialNormalizer_inv_mul_succ s]
  congr 2
  field_simp

end CliffordAnalysis
