/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Distribution.CliffordPowers

/-!
# The normalized distributions `T*_λ`, `U*_λ` and signumdistributions `ˢT*_λ`, `ˢU*_λ`

[Bra24a, §11]. The normalized distributions, `λ ∈ ℂ`, with `piCpowGammaInv z = π^z/Γ(z)`:

* `distTStar`, `distUStar` — `T*_λ = π^{(λ+m)/2}T_λ/Γ((λ + m)/2)`,
  `T*_{−m−2ℓ} = π^{m/2−ℓ}/(2^{2ℓ}Γ(m/2 + ℓ)) ∂^{2ℓ}δ`, `U*_λ = π^{(λ+m+1)/2}U_λ/Γ((λ + m + 1)/2)`,
  `U*_{−m−2ℓ−1} = −π^{m/2−ℓ}/(2^{2ℓ+1}Γ(m/2 + ℓ + 1)) ∂^{2ℓ+1}δ` (the constants are
  `tStarDeltaCoeff`, `uStarDeltaCoeff` of `ClassicalAnalysis/NormalizedRadial/Distributions.lean`);
  `signumTStar`, `signumUStar` — `ˢT*_λ`, `ˢU*_λ`;
* (i)–(iii) for all `λ`: `vecMulD_distTStar` (`xT*_λ = (λ + m)/(2π) U*_{λ+1}`), `vecMulD_distUStar`
  (`xU*_λ = −T*_{λ+1}`), `diracD_distTStar` (`∂T*_λ = λU*_{λ−1}`), `diracD_distUStar`
  (`∂U*_λ = −2πT*_{λ−1}`), `rightVecMulD_distUStar`, `rightDiracD_distUStar` (`U*_λx = −T*_{λ+1}`,
  `U*_λ∂ = −2πT*_{λ−1}`), `lapD_distTStar`, `lapD_distUStar`; the homogeneity
  `eulerD_distTStar`, `eulerD_distUStar`, `gammaD_distTStar`, `gammaD_distUStar`;
* (iv): `distTStar_apply_eq_tStar`, `distUStar_apply_eq_uStar` — `T*_λ`, `U*_λ` are the tempered
  `tStar`, `uStar` of `ClassicalAnalysis/NormalizedRadial/Fourier.lean` on test functions, for every
  `λ ∈ ℂ`; `fourier_distTStar`, `fourier_distUStar` — `F[T*_λ] = T*_{−λ−m}`,
  `F[U*_λ] = −iU*_{−λ−m}` through them;
* `divX_distTStar_distUStar` (Proposition 4), `distUStar_one_sub_eq_pi_smul_distU` (Remark 12),
  `signumDiracD_distTStar_distUStar` (Proposition 5), `vee_distTStar`, `vee_distUStar`
  (Lemma 2), `sVecMul_signumTStar_signumUStar`, `sDirac_signumTStar_signumUStar`, `sDivX_sDiracClass_signumTStar_signumUStar` (Propositions 6–8).

Misprints corrected in the proofs (p. 90): `x⁻¹U_{−m−2ℓ−1}` for `x⁻¹U*_{−m−2ℓ−1}` in (ii′) of
Proposition 4; (p. 91) the stray factor `∂^{2ℓ+1}` before the bracket in (ii′) of Proposition 5.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open scoped Distributions

open ClassicalAnalysis

namespace CliffordAnalysis

variable {m : ℕ}

/-! ## The normalizing coefficient -/

/-- `π^z/Γ(z)`, entire in `z`. -/
def piCpowGammaInv (z : ℂ) : ℂ := (Real.pi : ℂ) ^ z * (Complex.Gamma z)⁻¹

theorem piCpowGammaInv_add_one {z : ℂ} (hz : z ≠ 0) :
    piCpowGammaInv (z + 1) = Real.pi / z * piCpowGammaInv z := by
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  rw [piCpowGammaInv, piCpowGammaInv, Complex.cpow_add _ _ hπ, Complex.cpow_one,
    Complex.Gamma_add_one z hz, mul_inv]
  field_simp

theorem piCpowGammaInv_one : piCpowGammaInv 1 = Real.pi := by
  rw [piCpowGammaInv, Complex.cpow_one, Complex.Gamma_one, inv_one, mul_one]

/-- `π^z/Γ(z) ≠ 0` off the poles `z = −n` of `Γ`. -/
theorem piCpowGammaInv_ne_zero {z : ℂ} (hz : ∀ n : ℕ, z ≠ -n) : piCpowGammaInv z ≠ 0 :=
  mul_ne_zero (Complex.cpow_ne_zero_iff.2 (Or.inl (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)))
    (inv_ne_zero (Complex.Gamma_ne_zero hz))

/-- `a_m = 2π^{m/2}/Γ(m/2)`, the coefficient of `T*_{−m} = π^{m/2}/Γ(m/2) δ` doubled. -/
theorem sphereArea_eq_two_mul_tStarDeltaCoeff : sphereArea m = 2 * tStarDeltaCoeff m 0 := by
  rw [sphereArea, sphereMeasure_real_univ_eq_two_mul, ClassicalAnalysis.sqrt_pi_pow,
    tStarDeltaCoeff]
  simp only [Nat.cast_zero, sub_zero, mul_zero, pow_zero, one_mul, add_zero]
  ring

theorem eq_of_neg_sub_two_mul_eq {l l' : ℕ} (h : -(m : ℂ) - 2 * l = -(m : ℂ) - 2 * l') :
    l = l' := by
  have := congrArg Complex.re h
  simp only [Complex.sub_re, Complex.neg_re, Complex.natCast_re, Complex.mul_re,
    Complex.re_ofNat, Complex.im_ofNat, Complex.natCast_im, mul_zero, sub_zero] at this
  exact_mod_cast (by linarith : (l : ℝ) = l')

/-! ## The definitions -/

variable (m) in
/-- **`T*_λ`** [Bra24a, §11]: `T*_λ = π^{(λ+m)/2} T_λ/Γ((λ + m)/2)` for `λ ≠ −m − 2ℓ`, and
`T*_{−m−2ℓ} = π^{m/2−ℓ}/(2^{2ℓ}Γ(m/2 + ℓ)) ∂^{2ℓ}δ`. -/
def distTStar (s : ℂ) : CliffordDist m := by
  classical
  exact if h : ∃ l : ℕ, s = -(m : ℂ) - 2 * l then
    ((tStarDeltaCoeff m (Nat.find h) : ℝ) : ℂ) • diracDeltaPow m (2 * Nat.find h)
  else piCpowGammaInv ((s + m) / 2) • distT m s

variable (m) in
/-- **`U*_λ`** [Bra24a, §11]: `U*_λ = π^{(λ+m+1)/2} U_λ/Γ((λ + m + 1)/2)` for `λ ≠ −m − 2ℓ − 1`,
and `U*_{−m−2ℓ−1} = −π^{m/2−ℓ}/(2^{2ℓ+1}Γ(m/2 + ℓ + 1)) ∂^{2ℓ+1}δ`. -/
def distUStar (s : ℂ) : CliffordDist m := by
  classical
  exact if h : ∃ l : ℕ, s = -(m : ℂ) - 2 * l - 1 then
    -((uStarDeltaCoeff m (Nat.find h) : ℝ) : ℂ) • diracDeltaPow m (2 * Nat.find h + 1)
  else piCpowGammaInv ((s + m + 1) / 2) • distU m s

variable (m) in
/-- **`ˢT*_λ`** [Bra24a, §11]: `ˢT*_λ = π^{(λ+m+1)/2} ˢT_λ/Γ((λ + m + 1)/2)` for
`λ ≠ −m − 2ℓ − 1`, and `ˢT*_{−m−2ℓ−1} = π^{m/2−ℓ}/(2^{2ℓ+1}Γ(m/2 + ℓ + 1)) ω∂^{2ℓ+1}δ`. -/
def signumTStar (s : ℂ) : CliffordSignum m := by
  classical
  exact if h : ∃ l : ℕ, s = -(m : ℂ) - 2 * l - 1 then
    ((uStarDeltaCoeff m (Nat.find h) : ℝ) : ℂ) • omegaD (diracDeltaPow m (2 * Nat.find h + 1))
  else piCpowGammaInv ((s + m + 1) / 2) • signumT m s

variable (m) in
/-- **`ˢU*_λ`** [Bra24a, §11]: `ˢU*_λ = π^{(λ+m)/2} ˢU_λ/Γ((λ + m)/2)` for `λ ≠ −m − 2ℓ`, and
`ˢU*_{−m−2ℓ} = π^{m/2−ℓ}/(2^{2ℓ}Γ(m/2 + ℓ)) ω∂^{2ℓ}δ`. -/
def signumUStar (s : ℂ) : CliffordSignum m := by
  classical
  exact if h : ∃ l : ℕ, s = -(m : ℂ) - 2 * l then
    ((tStarDeltaCoeff m (Nat.find h) : ℝ) : ℂ) • omegaD (diracDeltaPow m (2 * Nat.find h))
  else piCpowGammaInv ((s + m) / 2) • signumU m s

theorem distTStar_of_ne {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l) :
    distTStar m s = piCpowGammaInv ((s + m) / 2) • distT m s := by
  have h : ¬ ∃ l : ℕ, s = -(m : ℂ) - 2 * l := fun ⟨l, hl⟩ => hs l hl
  simp only [distTStar, h, ↓reduceDIte]

theorem distTStar_exceptional (l : ℕ) :
    distTStar m (-(m : ℂ) - 2 * l) = ((tStarDeltaCoeff m l : ℝ) : ℂ) • diracDeltaPow m (2 * l) := by
  classical
  have h : ∃ l' : ℕ, -(m : ℂ) - 2 * l = -(m : ℂ) - 2 * l' := ⟨l, rfl⟩
  have hl : Nat.find h = l := (eq_of_neg_sub_two_mul_eq (Nat.find_spec h)).symm
  simp only [distTStar, h, ↓reduceDIte, hl]

theorem distUStar_of_ne {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l - 1) :
    distUStar m s = piCpowGammaInv ((s + m + 1) / 2) • distU m s := by
  have h : ¬ ∃ l : ℕ, s = -(m : ℂ) - 2 * l - 1 := fun ⟨l, hl⟩ => hs l hl
  simp only [distUStar, h, ↓reduceDIte]

theorem distUStar_exceptional (l : ℕ) :
    distUStar m (-(m : ℂ) - 2 * l - 1) =
      -((uStarDeltaCoeff m l : ℝ) : ℂ) • diracDeltaPow m (2 * l + 1) := by
  classical
  have h : ∃ l' : ℕ, -(m : ℂ) - 2 * l - 1 = -(m : ℂ) - 2 * l' - 1 := ⟨l, rfl⟩
  have hl : Nat.find h = l :=
    (eq_of_neg_sub_two_mul_eq (by linear_combination Nat.find_spec h)).symm
  simp only [distUStar, h, ↓reduceDIte, hl]

theorem signumTStar_of_ne {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l - 1) :
    signumTStar m s = piCpowGammaInv ((s + m + 1) / 2) • signumT m s := by
  have h : ¬ ∃ l : ℕ, s = -(m : ℂ) - 2 * l - 1 := fun ⟨l, hl⟩ => hs l hl
  simp only [signumTStar, h, ↓reduceDIte]

theorem signumTStar_exceptional (l : ℕ) :
    signumTStar m (-(m : ℂ) - 2 * l - 1) =
      ((uStarDeltaCoeff m l : ℝ) : ℂ) • omegaD (diracDeltaPow m (2 * l + 1)) := by
  classical
  have h : ∃ l' : ℕ, -(m : ℂ) - 2 * l - 1 = -(m : ℂ) - 2 * l' - 1 := ⟨l, rfl⟩
  have hl : Nat.find h = l :=
    (eq_of_neg_sub_two_mul_eq (by linear_combination Nat.find_spec h)).symm
  simp only [signumTStar, h, ↓reduceDIte, hl]

theorem signumUStar_of_ne {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l) :
    signumUStar m s = piCpowGammaInv ((s + m) / 2) • signumU m s := by
  have h : ¬ ∃ l : ℕ, s = -(m : ℂ) - 2 * l := fun ⟨l, hl⟩ => hs l hl
  simp only [signumUStar, h, ↓reduceDIte]

theorem signumUStar_exceptional (l : ℕ) :
    signumUStar m (-(m : ℂ) - 2 * l) =
      ((tStarDeltaCoeff m l : ℝ) : ℂ) • omegaD (diracDeltaPow m (2 * l)) := by
  classical
  have h : ∃ l' : ℕ, -(m : ℂ) - 2 * l = -(m : ℂ) - 2 * l' := ⟨l, rfl⟩
  have hl : Nat.find h = l := (eq_of_neg_sub_two_mul_eq (Nat.find_spec h)).symm
  simp only [signumUStar, h, ↓reduceDIte, hl]

/-! ## The properties (i)–(iii) -/

section Properties

variable (hm : 0 < m)
include hm

/-- **[Bra24a, §11, (ii)]**: `∂T*_λ = λU*_{λ−1}` for all `λ ∈ ℂ`. -/
theorem diracD_distTStar (s : ℂ) : diracD (distTStar m s) = s • distUStar m (s - 1) := by
  by_cases h : ∃ l : ℕ, s = -(m : ℂ) - 2 * l
  · obtain ⟨l, rfl⟩ := h
    rw [distTStar_exceptional, map_smul, ← diracDeltaPow_succ, distUStar_exceptional,
      tStarDeltaCoeff_eq hm, smul_smul]
    congr 1; push_cast; ring
  · push Not at h
    rw [distTStar_of_ne h, map_smul, diracD_distT h,
      distUStar_of_ne (fun l hl => h l (by linear_combination hl)), smul_comm,
      show (s - 1 + m + 1) / 2 = (s + m) / 2 by ring]

omit hm in
/-- **[Bra24a, §11, (ii)]**: `∂U*_λ = −2πT*_{λ−1}` for all `λ ∈ ℂ`. -/
theorem diracD_distUStar (s : ℂ) :
    diracD (distUStar m s) = (-2 * (Real.pi : ℂ)) • distTStar m (s - 1) := by
  by_cases h1 : ∃ l : ℕ, s = -(m : ℂ) - 2 * l - 1
  · obtain ⟨l, rfl⟩ := h1
    rw [distUStar_exceptional, map_smul, ← diracDeltaPow_succ,
      show -(m : ℂ) - 2 * l - 1 - 1 = -(m : ℂ) - 2 * ((l + 1 : ℕ) : ℂ) by push_cast; ring,
      distTStar_exceptional, uStarDeltaCoeff_eq, show 2 * (l + 1) = 2 * l + 1 + 1 by ring,
      smul_smul]
    congr 1; push_cast; ring
  · by_cases h2 : s = 1 - m
    · subst h2
      rw [distUStar_of_ne (fun l h => h1 ⟨l, h⟩), show (1 - (m : ℂ) + m + 1) / 2 = 1 by ring,
        piCpowGammaInv_one, map_smul, diracD_distU_one_sub,
        show (1 : ℂ) - m - 1 = -(m : ℂ) - 2 * ((0 : ℕ) : ℂ) by push_cast; ring,
        distTStar_exceptional, sphereArea_eq_two_mul_tStarDeltaCoeff, mul_zero,
        diracDeltaPow_zero]
      match_scalars
      ring
    · have hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l + 1 := by
        intro l h
        rcases l with _ | l
        · exact h2 (by push_cast at h; linear_combination h)
        · exact h1 ⟨l, by push_cast at h; linear_combination h⟩
      have hz : (s - 1 + m) / 2 ≠ 0 := fun h => h2 (by linear_combination 2 * h)
      have hz' : s - 1 + m ≠ 0 := fun h => h2 (by linear_combination h)
      have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
      rw [distUStar_of_ne (fun l h => h1 ⟨l, h⟩), map_smul, diracD_distU hs,
        distTStar_of_ne (fun l h => hs l (by linear_combination h)), smul_smul, smul_smul,
        show (s + m + 1) / 2 = (s - 1 + m) / 2 + 1 by ring, piCpowGammaInv_add_one hz]
      congr 1
      field_simp
      ring

omit hm in
/-- **[Bra24a, §11, (i)]**: `xT*_λ = (λ + m)/(2π) U*_{λ+1}` for all `λ ∈ ℂ`. -/
theorem vecMulD_distTStar (s : ℂ) :
    vecMulD (distTStar m s) = ((s + m) / (2 * Real.pi)) • distUStar m (s + 1) := by
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  by_cases h : ∃ l : ℕ, s = -(m : ℂ) - 2 * l
  · obtain ⟨l, rfl⟩ := h
    rcases l with _ | l
    · rw [distTStar_exceptional, Nat.mul_zero, diracDeltaPow_zero, map_smul, vecMulD_deltaD,
        smul_zero, Nat.cast_zero, mul_zero, sub_zero, neg_add_cancel, zero_div, zero_smul]
    · rw [distTStar_exceptional, map_smul, show 2 * (l + 1) = 2 * l + 2 by ring,
        vecMulD_diracDeltaPow_even,
        show -(m : ℂ) - 2 * ((l + 1 : ℕ) : ℂ) + 1 = -(m : ℂ) - 2 * l - 1 by push_cast; ring,
        distUStar_exceptional, uStarDeltaCoeff_eq, smul_smul, smul_smul]
      congr 1; push_cast; field_simp; ring
  · push Not at h
    have hz : (s + m) / 2 ≠ 0 := fun h' => h 0 (by push_cast; linear_combination 2 * h')
    have hz' : s + m ≠ 0 := fun h' => h 0 (by push_cast; linear_combination h')
    rw [distTStar_of_ne h, map_smul, vecMulD_distT,
      distUStar_of_ne (fun l hl => h (l + 1) (by push_cast; linear_combination hl)), smul_smul,
      show (s + 1 + m + 1) / 2 = (s + m) / 2 + 1 by ring, piCpowGammaInv_add_one hz]
    congr 1; field_simp

/-- **[Bra24a, §11, (i)]**: `xU*_λ = −T*_{λ+1}` for all `λ ∈ ℂ`. -/
theorem vecMulD_distUStar (s : ℂ) : vecMulD (distUStar m s) = -distTStar m (s + 1) := by
  by_cases h : ∃ l : ℕ, s = -(m : ℂ) - 2 * l - 1
  · obtain ⟨l, rfl⟩ := h
    rw [distUStar_exceptional, map_smul, vecMulD_diracDeltaPow_odd,
      show -(m : ℂ) - 2 * l - 1 + 1 = -(m : ℂ) - 2 * l by ring, distTStar_exceptional,
      tStarDeltaCoeff_eq hm, smul_smul, ← neg_smul]
    congr 1; push_cast; ring
  · push Not at h
    rw [distUStar_of_ne h, map_smul, vecMulD_distU,
      distTStar_of_ne (fun l hl => h l (by linear_combination hl)), smul_neg,
      show (s + 1 + m) / 2 = (s + m + 1) / 2 by ring]


/-- **[Bra24a, §11, (i)]**: `U*_λx = xU*_λ = −T*_{λ+1}` for all `λ ∈ ℂ` (`x` acting from the
right). -/
theorem rightVecMulD_distUStar (s : ℂ) : rightVecMulD (distUStar m s) = -distTStar m (s + 1) := by
  rw [← vecMulD_distUStar hm]
  by_cases h : ∃ l : ℕ, s = -(m : ℂ) - 2 * l - 1
  · obtain ⟨l, rfl⟩ := h
    rw [distUStar_exceptional, map_smul, map_smul, rightVecMulD_diracDeltaPow_odd hm]
  · push Not at h
    rw [distUStar_of_ne h, map_smul, map_smul, rightVecMulD_distU, vecMulD_distU]

omit hm in
/-- **[Bra24a, §11, (ii)]**: `U*_λ∂ = ∂U*_λ = −2πT*_{λ−1}` for all `λ ∈ ℂ` (`∂` acting from the
right). -/
theorem rightDiracD_distUStar (s : ℂ) :
    rightDiracD (distUStar m s) = (-2 * (Real.pi : ℂ)) • distTStar m (s - 1) := by
  rw [← diracD_distUStar]
  by_cases h : ∃ l : ℕ, s = -(m : ℂ) - 2 * l - 1
  · obtain ⟨l, rfl⟩ := h
    rw [distUStar_exceptional, map_smul, map_smul, diracDeltaPow_succ,
      rightDiracD_diracD_of_isScalarD (isScalarD_diracDeltaPow_even l)]
  · push Not at h
    rw [distUStar_of_ne h, map_smul, map_smul, rightDiracD_distU]
/-- **[Bra24a, §11, (iii)]**: `ΔT*_λ = 2πλT*_{λ−2}` for all `λ ∈ ℂ`. -/
theorem lapD_distTStar (s : ℂ) :
    lapD (distTStar m s) = (2 * Real.pi * s : ℂ) • distTStar m (s - 2) := by
  rw [lapD_eq_neg_diracD_diracD, diracD_distTStar hm, map_smul, diracD_distUStar, smul_smul,
    show s - 1 - 1 = s - 2 by ring, ← neg_smul]
  congr 1; ring

/-- **[Bra24a, §11, (iii)]**: `ΔU*_λ = 2π(λ − 1)U*_{λ−2}` for all `λ ∈ ℂ`. -/
theorem lapD_distUStar (s : ℂ) :
    lapD (distUStar m s) = (2 * Real.pi * (s - 1) : ℂ) • distUStar m (s - 2) := by
  rw [lapD_eq_neg_diracD_diracD, diracD_distUStar, map_smul, diracD_distTStar hm, smul_smul,
    show s - 1 - 1 = s - 2 by ring, ← neg_smul]
  congr 1; ring

omit hm in
/-- `T*_λ` is homogeneous of degree `λ`: `ET*_λ = λT*_λ`. -/
theorem eulerD_distTStar (s : ℂ) : eulerD (distTStar m s) = s • distTStar m s := by
  by_cases h : ∃ l : ℕ, s = -(m : ℂ) - 2 * l
  · obtain ⟨l, rfl⟩ := h
    rw [distTStar_exceptional, map_smul, eulerD_diracDeltaPow, smul_comm]
    congr 1; push_cast; ring
  · push Not at h
    rw [distTStar_of_ne h, map_smul, eulerD_distT h, smul_comm]

omit hm in
/-- `T*_λ` is radial: `ΓT*_λ = 0`. -/
theorem gammaD_distTStar (s : ℂ) : gammaD (distTStar m s) = 0 := by
  by_cases h : ∃ l : ℕ, s = -(m : ℂ) - 2 * l
  · obtain ⟨l, rfl⟩ := h
    rw [distTStar_exceptional, map_smul, gammaD_diracDeltaPow_even, smul_zero]
  · push Not at h
    rw [distTStar_of_ne h, map_smul, gammaD_distT, smul_zero]

/-- `U*_λ` is homogeneous of degree `λ`: `EU*_λ = λU*_λ` for every `λ`, `λ = −m + 1` included
(`U*_{−m+1} = πU_{−m+1}`, `EU_{−m+1} = −(m − 1)U_{−m+1}`). -/
theorem eulerD_distUStar (s : ℂ) : eulerD (distUStar m s) = s • distUStar m s := by
  by_cases h : ∃ l : ℕ, s = -(m : ℂ) - 2 * l - 1
  · obtain ⟨l, rfl⟩ := h
    rw [distUStar_exceptional, map_smul, eulerD_diracDeltaPow, smul_comm]
    congr 1; push_cast; ring
  · push Not at h
    rw [distUStar_of_ne h, map_smul, smul_comm]
    by_cases hs : s = 1 - m
    · subst hs
      rw [eulerD_distU_one_sub hm]
    · have h' : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l + 1 := by
        intro l hl
        rcases l with _ | l
        · exact hs (by push_cast at hl; linear_combination hl)
        · exact h l (by push_cast at hl; linear_combination hl)
      rw [eulerD_distU h']

omit hm in
/-- `ΓU*_λ = (m − 1)U*_λ`. -/
theorem gammaD_distUStar (s : ℂ) : gammaD (distUStar m s) = ((m : ℂ) - 1) • distUStar m s := by
  by_cases h : ∃ l : ℕ, s = -(m : ℂ) - 2 * l - 1
  · obtain ⟨l, rfl⟩ := h
    rw [distUStar_exceptional, map_smul, gammaD_diracDeltaPow_odd, smul_comm]
  · push Not at h
    rw [distUStar_of_ne h, map_smul, gammaD_distU, smul_comm]

/-! ## Propositions 4 and 5, Remark 12 -/

/-- **[Bra24a, Proposition 4]**: `x⁻¹T*_λ ∋ −U*_{λ−1}` for all `λ`, and
`x⁻¹U*_λ ∋ 2π/(λ + m − 1) T*_{λ−1}` for `λ ≠ −m + 1`. -/
theorem divX_distTStar_distUStar (s : ℂ) :
    -distUStar m (s - 1) ∈ divX (distTStar m s) ∧
      (s ≠ 1 - m → ((2 * Real.pi) / (s + m - 1) : ℂ) • distTStar m (s - 1) ∈
        divX (distUStar m s)) := by
  refine ⟨by rw [mem_divX, map_neg, vecMulD_distUStar hm, sub_add_cancel, neg_neg], fun hs => ?_⟩
  have h1 : s + m - 1 ≠ 0 := fun h => hs (by linear_combination h)
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  rw [mem_divX, map_smul, vecMulD_distTStar, sub_add_cancel, smul_smul,
    show (2 * Real.pi) / (s + m - 1) * ((s - 1 + m) / (2 * Real.pi)) = (1 : ℂ) by
      field_simp; ring, one_smul]

omit hm in
/-- **[Bra24a, Remark 12]**: `U*_{−m+1} = πU_{−m+1}`, `x⁻¹U_{−m+1} ∋ T_{−m} + δc` for all `c`, and
`δ = T*_{−m}/(π^{m/2}/Γ(m/2))`, so that the class `x⁻¹U*_{−m+1}` contains `πT_{−m}`, which is not in
the family `T*_λ`. -/
theorem distUStar_one_sub_eq_pi_smul_distU (c : ComplexClifford m) :
    distUStar m (1 - m) = (Real.pi : ℂ) • distU m (1 - m) ∧
      distT m (-(m : ℂ)) + rmulD c (deltaD m) ∈ divX (distU m (1 - m)) ∧
      distTStar m (-(m : ℂ)) = ((tStarDeltaCoeff m 0 : ℝ) : ℂ) • deltaD m := by
  refine ⟨?_, ?_, ?_⟩
  · rw [distUStar_of_ne fun l h => by
        have := congrArg Complex.re h
        simp only [Complex.sub_re, Complex.one_re, Complex.natCast_re, Complex.neg_re,
          Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.natCast_im, mul_zero,
          sub_zero] at this
        linarith [(l.cast_nonneg : (0 : ℝ) ≤ l)],
      show (1 - (m : ℂ) + m + 1) / 2 = 1 by ring, piCpowGammaInv_one]
  · have := distT_mem_divX_distU (m := m) (1 - m)
    rw [show (1 : ℂ) - m - 1 = -(m : ℂ) by ring] at this
    exact add_deltaD_mem_divX this c
  · rw [show -(m : ℂ) = -(m : ℂ) - 2 * ((0 : ℕ) : ℂ) by push_cast; ring, distTStar_exceptional,
      Nat.mul_zero, diracDeltaPow_zero]

/-- **[Bra24a, Proposition 5]**: `DT*_λ ∋ (λ + m − 1)U*_{λ−1}` for all `λ`, and
`DU*_λ ∋ −2πλ/(λ + m − 1) T*_{λ−1}` for `λ ≠ −m + 1` (`D` on distributions is a class). -/
theorem signumDiracD_distTStar_distUStar (s : ℂ) :
    (s + m - 1) • distUStar m (s - 1) ∈ signumDiracD (distTStar m s) ∧
      (s ≠ 1 - m → (-(2 * Real.pi * s) / (s + m - 1) : ℂ) • distTStar m (s - 1) ∈
        signumDiracD (distUStar m s)) := by
  refine ⟨?_, fun hs => ?_⟩
  · rw [signumDiracD, mem_divX, map_smul, vecMulD_distUStar hm, sub_add_cancel,
      eulerD_distTStar, gammaD_distTStar]
    module
  · have h1 : s + m - 1 ≠ 0 := fun h => hs (by linear_combination h)
    have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    rw [signumDiracD, mem_divX, map_smul, vecMulD_distTStar, sub_add_cancel, smul_smul,
      eulerD_distUStar hm, gammaD_distUStar]
    match_scalars
    field_simp
    ring

/-! ## The signumdistributions: Lemma 2, Propositions 6–8 -/

omit hm in
/-- **[Bra24a, Lemma 2]**: `(T*_λ)^∨ = ωT*_λ = ˢU*_λ` for all `λ`. -/
theorem vee_distTStar (s : ℂ) : vee (distTStar m s) = signumUStar m s := by
  by_cases h : ∃ l : ℕ, s = -(m : ℂ) - 2 * l
  · obtain ⟨l, rfl⟩ := h
    rw [distTStar_exceptional, signumUStar_exceptional, map_smul, omegaD]
  · push Not at h
    rw [distTStar_of_ne h, signumUStar_of_ne h, map_smul, vee_distT]

omit hm in
/-- **[Bra24a, Lemma 2]**: `(U*_λ)^∨ = ωU*_λ = −ˢT*_λ` for all `λ`. -/
theorem vee_distUStar (s : ℂ) : vee (distUStar m s) = -signumTStar m s := by
  by_cases h : ∃ l : ℕ, s = -(m : ℂ) - 2 * l - 1
  · obtain ⟨l, rfl⟩ := h
    rw [distUStar_exceptional, signumTStar_exceptional, map_smul, omegaD, neg_smul]
  · push Not at h
    rw [distUStar_of_ne h, signumTStar_of_ne h, map_smul, vee_distU, smul_neg]

omit hm in
theorem signumTStar_eq_vee (s : ℂ) : signumTStar m s = vee (-distUStar m s) := by
  rw [map_neg, vee_distUStar, neg_neg]

/-- **[Bra24a, Proposition 6]**: `xˢT*_λ = ˢU*_{λ+1}` and `xˢU*_λ = −(λ + m)/(2π) ˢT*_{λ+1}` for
all `λ`. -/
theorem sVecMul_signumTStar_signumUStar (s : ℂ) :
    sVecMul (signumTStar m s) = signumUStar m (s + 1) ∧
      sVecMul (signumUStar m s) = -((s + m) / (2 * Real.pi) : ℂ) • signumTStar m (s + 1) := by
  constructor
  · rw [signumTStar_eq_vee, sVecMul, signumPartner_vee, map_neg, vecMulD_distUStar hm, neg_neg,
      vee_distTStar]
  · rw [← vee_distTStar, sVecMul, signumPartner_vee, vecMulD_distTStar, map_smul,
      vee_distUStar, smul_neg, neg_smul]

/-- **[Bra24a, Proposition 7]**: `DˢT*_λ = 2πˢU*_{λ−1}` and `DˢU*_λ = −λˢT*_{λ−1}` for all `λ`. -/
theorem sDirac_signumTStar_signumUStar (s : ℂ) :
    sDirac (signumTStar m s) = (2 * Real.pi : ℂ) • signumUStar m (s - 1) ∧
      sDirac (signumUStar m s) = -s • signumTStar m (s - 1) := by
  constructor
  · rw [signumTStar_eq_vee, sDirac_vee, map_neg, diracD_distUStar, map_neg, map_smul,
      vee_distTStar, ← neg_smul]
    congr 1; ring
  · rw [← vee_distTStar, sDirac_vee, diracD_distTStar hm, map_smul, vee_distUStar, smul_neg,
      neg_smul]

/-- **[Bra24a, Proposition 8]**: for `λ ≠ −m + 1`, `x⁻¹ˢT*_λ ∋ −2π/(λ + m − 1) ˢU*_{λ−1}` and
`∂ˢT*_λ ∋ 2πλ/(λ + m − 1) ˢU*_{λ−1}`; for all `λ`, `x⁻¹ˢU*_λ ∋ ˢT*_{λ−1}` and
`∂ˢU*_λ ∋ −(λ + m − 1)ˢT*_{λ−1}` (`x⁻¹` and `∂` on signumdistributions are classes). -/
theorem sDivX_sDiracClass_signumTStar_signumUStar (s : ℂ) :
    (s ≠ 1 - m → (-(2 * Real.pi) / (s + m - 1) : ℂ) • signumUStar m (s - 1) ∈
        sDivX (signumTStar m s) ∧
      ((2 * Real.pi * s) / (s + m - 1) : ℂ) • signumUStar m (s - 1) ∈
        sDiracClass (signumTStar m s)) ∧
      signumTStar m (s - 1) ∈ sDivX (signumUStar m s) ∧
      -(s + m - 1) • signumTStar m (s - 1) ∈ sDiracClass (signumUStar m s) := by
  refine ⟨fun hs => ⟨?_, ?_⟩, ?_, ?_⟩
  · have h := neg_mem_divX_neg ((divX_distTStar_distUStar hm s).2 hs)
    rw [← neg_smul, ← neg_div] at h
    have := vee_mem_signumPartnerSet h
    rwa [map_smul, vee_distTStar, ← signumTStar_eq_vee] at this
  · have h := neg_mem_signumDiracD_neg ((signumDiracD_distTStar_distUStar hm s).2 hs)
    rw [← neg_smul, neg_div, neg_neg] at h
    have := vee_mem_signumPartnerSet h
    rwa [map_smul, vee_distTStar, ← signumTStar_eq_vee] at this
  · have := vee_mem_signumPartnerSet (divX_distTStar_distUStar hm s).1
    rwa [vee_distTStar, ← signumTStar_eq_vee] at this
  · have := vee_mem_signumPartnerSet (signumDiracD_distTStar_distUStar hm s).1
    rwa [vee_distTStar, map_smul, vee_distUStar, smul_neg, ← neg_smul] at this

end Properties

/-! ## Property (iv): the tempered `T*_λ`, `U*_λ` and the Fourier transform -/

theorem piCpowGammaInv_ofReal (r : ℝ) :
    piCpowGammaInv r = ((Real.pi ^ r / Real.Gamma r : ℝ) : ℂ) := by
  rw [piCpowGammaInv, ← Complex.ofReal_cpow Real.pi_pos.le, Complex.Gamma_ofReal]
  push_cast; ring

theorem radialNormalizer_eq_piCpowGammaInv (s : ℂ) :
    ClassicalAnalysis.radialNormalizer (EuclideanSpace ℝ (Fin m)) s =
      piCpowGammaInv ((s + m) / 2) := by
  rw [ClassicalAnalysis.radialNormalizer, finrank_euclideanSpace_fin, piCpowGammaInv]

section Fourier

variable (hm : 0 < m)
include hm

/-- **`T*_λ` is the tempered `tStar`** of `ClassicalAnalysis/NormalizedRadial/Fourier.lean` on test
functions, for every `λ ∈ ℂ`: `⟨T*_λ, φ⟩ = ⟨tStar_λ, φ⟩`. -/
theorem distTStar_apply_eq_tStar (s : ℂ) (φ : 𝓓(euclideanOpens m, ℝ)) :
    distTStar m s φ = ClassicalAnalysis.tStar (EuclideanSpace ℝ (Fin m)) s
      (testSchwartz φ.contDiff φ.hasCompactSupport) • (1 : ComplexClifford m) := by
  by_cases hk : ∃ k : ℕ, s = -(m : ℂ) - k
  · obtain ⟨k, rfl⟩ := hk
    rw [show (-(m : ℂ) - k) = ((-(m : ℝ) - k : ℝ) : ℂ) by push_cast; ring,
      ← normalizedRadialT_eq_tStar hm φ.contDiff φ.hasCompactSupport]
    rcases Nat.even_or_odd' k with ⟨l, rfl | rfl⟩
    · rw [show ((-(m : ℝ) - ((2 * l : ℕ) : ℝ) : ℝ) : ℂ) = -(m : ℂ) - 2 * (l : ℂ) by push_cast; ring,
        distTStar_exceptional, LinearMap.smul_apply, diracDeltaPow_even_apply, smul_smul,
        show (-(m : ℝ) - ((2 * l : ℕ) : ℝ)) = -(m : ℝ) - 2 * l by push_cast; ring,
        normalizedRadialT_exceptional]
      push_cast; rfl
    · have hs : ∀ l' : ℕ, (-(m : ℝ) - ((2 * l + 1 : ℕ) : ℝ)) ≠ -(m : ℝ) - 2 * l' := by
        intro l' h; push_cast at h
        have : (2 * l + 1 : ℤ) = 2 * l' := by
          exact_mod_cast (by linarith : (2 * l + 1 : ℝ) = 2 * l')
        omega
      have hs' : ∀ l' : ℕ, (((-(m : ℝ) - ((2 * l + 1 : ℕ) : ℝ) : ℝ) : ℂ)) ≠ -(m : ℂ) - 2 * l' :=
        fun l' h => hs l' (by have := congrArg Complex.re h; simp at this; push_cast; linarith)
      rw [distTStar_of_ne hs', LinearMap.smul_apply, distT_apply, smul_smul,
        radialFamilyT_ofReal φ.contDiff φ.hasCompactSupport hs, normalizedRadialT_of_ne hs,
        show (((-(m : ℝ) - ((2 * l + 1 : ℕ) : ℝ) : ℝ) : ℂ) + m) / 2 =
          (((-(m : ℝ) - ((2 * l + 1 : ℕ) : ℝ) + m) / 2 : ℝ) : ℂ) by push_cast; ring,
        piCpowGammaInv_ofReal]
      push_cast; rfl
  · push Not at hk
    have hT : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l := fun l h => hk (2 * l) (by push_cast; exact h)
    rw [tStar_testSchwartz_eq_finitePartCont hm φ.contDiff φ.hasCompactSupport hk,
      radialNormalizer_eq_piCpowGammaInv, distTStar_of_ne hT, LinearMap.smul_apply, distT_apply,
      smul_smul, radialFamilyT, finitePartComplex_of_not_pole]
    intro n hn h
    exact hk (n - 1) (by
      rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; linear_combination h)

/-- **`U*_λ` is the tempered `uStar`** on test functions, for every `λ ∈ ℂ`:
`⟨U*_λ, φ⟩ = Σⱼ⟨uStar_{λ,j}, φ⟩eⱼ`. -/
theorem distUStar_apply_eq_uStar (s : ℂ) (φ : 𝓓(euclideanOpens m, ℝ)) :
    distUStar m s φ = ∑ j, ClassicalAnalysis.uStar (EuclideanSpace ℝ (Fin m))
      (EuclideanSpace.single j 1) s (testSchwartz φ.contDiff φ.hasCompactSupport) •
        cliffordE j := by
  by_cases hk : ∃ k : ℕ, s = -(m : ℂ) - k
  · obtain ⟨k, rfl⟩ := hk
    rw [show (-(m : ℂ) - k) = ((-(m : ℝ) - k : ℝ) : ℂ) by push_cast; ring]
    simp_rw [← normalizedRadialUCoord_eq_uStar hm φ.contDiff φ.hasCompactSupport]
    rcases Nat.even_or_odd' k with ⟨l, rfl | rfl⟩
    · have hs : ∀ l' : ℕ, (-(m : ℝ) - ((2 * l : ℕ) : ℝ)) ≠ -(m : ℝ) - 2 * l' - 1 := by
        intro l' h; push_cast at h
        have : (2 * l : ℤ) = 2 * l' + 1 := by
          exact_mod_cast (by linarith : (2 * l : ℝ) = 2 * l' + 1)
        omega
      have hs' : ∀ l' : ℕ, (((-(m : ℝ) - ((2 * l : ℕ) : ℝ) : ℝ) : ℂ)) ≠ -(m : ℂ) - 2 * l' - 1 :=
        fun l' h => hs l' (by have := congrArg Complex.re h; simp at this; push_cast; linarith)
      rw [distUStar_of_ne hs', LinearMap.smul_apply, distU_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_smul, radialFamilyU_ofReal φ.contDiff φ.hasCompactSupport j hs,
        normalizedRadialUCoord_of_ne j hs,
        show (((-(m : ℝ) - ((2 * l : ℕ) : ℝ) : ℝ) : ℂ) + m + 1) / 2 =
          (((-(m : ℝ) - ((2 * l : ℕ) : ℝ) + m + 1) / 2 : ℝ) : ℂ) by push_cast; ring,
        piCpowGammaInv_ofReal]
      push_cast; rfl
    · rw [show ((-(m : ℝ) - ((2 * l + 1 : ℕ) : ℝ) : ℝ) : ℂ) = -(m : ℂ) - 2 * (l : ℂ) - 1 by
          push_cast; ring,
        distUStar_exceptional, LinearMap.smul_apply, diracDeltaPow_odd_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_smul, show (-(m : ℝ) - ((2 * l + 1 : ℕ) : ℝ)) = -(m : ℝ) - 2 * l - 1 by
          push_cast; ring, normalizedRadialUCoord_exceptional]
      push_cast; ring_nf
  · push Not at hk
    have hU : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l - 1 := fun l h =>
      hk (2 * l + 1) (by push_cast; linear_combination h)
    rw [distUStar_of_ne hU, LinearMap.smul_apply, distU_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [uStar_testSchwartz_eq_finitePartCont hm φ.contDiff φ.hasCompactSupport j hk,
      radialNormalizer_eq_piCpowGammaInv, smul_smul, radialFamilyU, finitePartComplex_of_not_pole,
      show (s + 1 + m) / 2 = (s + m + 1) / 2 by ring]
    intro n hn h
    exact hk (n - 1) (by
      rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; linear_combination h)

/-- **[Bra24a, §11, (iv)]**: `F[T*_λ] = T*_{−λ−m}`, through the tempered `tStar`: `T*_λ` and
`T*_{−λ−m}` are `tStar_λ`, `tStar_{−λ−m}` on test functions, and `F[tStar_λ] = tStar_{−λ−m}`
(`fourier_tStar`, `F[f](y) = ∫ f(x)e^{−2πi⟨x, y⟩}dx`). -/
theorem fourier_distTStar (s : ℂ) :
    (∀ φ : 𝓓(euclideanOpens m, ℝ), distTStar m s φ = ClassicalAnalysis.tStar
      (EuclideanSpace ℝ (Fin m)) s (testSchwartz φ.contDiff φ.hasCompactSupport) •
        (1 : ComplexClifford m)) ∧
      FourierTransform.fourier (ClassicalAnalysis.tStar (EuclideanSpace ℝ (Fin m)) s) =
        ClassicalAnalysis.tStar (EuclideanSpace ℝ (Fin m)) (-s - m) ∧
      ∀ φ : 𝓓(euclideanOpens m, ℝ), distTStar m (-s - m) φ = ClassicalAnalysis.tStar
        (EuclideanSpace ℝ (Fin m)) (-s - m) (testSchwartz φ.contDiff φ.hasCompactSupport) •
          (1 : ComplexClifford m) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  refine ⟨distTStar_apply_eq_tStar hm s, ?_, distTStar_apply_eq_tStar hm (-s - m)⟩
  rw [ClassicalAnalysis.fourier_tStar, finrank_euclideanSpace_fin]

/-- **[Bra24a, §11, (iv)]**: `F[U*_λ] = −iU*_{−λ−m}`, through the tempered `uStar`, coordinatewise:
`F[uStar_{λ,j}] = −i uStar_{−λ−m,j}` (`fourier_uStar`). -/
theorem fourier_distUStar (s : ℂ) :
    (∀ φ : 𝓓(euclideanOpens m, ℝ), distUStar m s φ = ∑ j, ClassicalAnalysis.uStar
      (EuclideanSpace ℝ (Fin m)) (EuclideanSpace.single j 1) s
        (testSchwartz φ.contDiff φ.hasCompactSupport) • cliffordE j) ∧
      (∀ j : Fin m, FourierTransform.fourier (ClassicalAnalysis.uStar (EuclideanSpace ℝ (Fin m))
        (EuclideanSpace.single j 1) s) = (-Complex.I) • ClassicalAnalysis.uStar
          (EuclideanSpace ℝ (Fin m)) (EuclideanSpace.single j 1) (-s - m)) ∧
      ∀ φ : 𝓓(euclideanOpens m, ℝ), distUStar m (-s - m) φ = ∑ j, ClassicalAnalysis.uStar
        (EuclideanSpace ℝ (Fin m)) (EuclideanSpace.single j 1) (-s - m)
          (testSchwartz φ.contDiff φ.hasCompactSupport) • cliffordE j := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  refine ⟨distUStar_apply_eq_uStar hm s, fun j => ?_, distUStar_apply_eq_uStar hm (-s - m)⟩
  rw [ClassicalAnalysis.fourier_uStar, finrank_euclideanSpace_fin]

end Fourier

end CliffordAnalysis
