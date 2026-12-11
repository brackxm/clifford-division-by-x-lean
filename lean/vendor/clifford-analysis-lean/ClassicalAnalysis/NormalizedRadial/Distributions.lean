/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.NormalizedRadial.FinitePart

/-!
# The normalized distributions `T*_λ` and `U*_λ`

[BDeS05, §3, pp. 3–4]: the distributions `T_λ = Fp r^λ` and `U_λ = Fp r^λ ω` of [BDS04] are
normalized as

`T*_λ = π^{(λ+m)/2} T_λ / Γ((λ + m)/2)`,  `λ ≠ −m − 2l`,
`T*_{−m−2l} = π^{m/2−l}/(2^{2l} Γ(m/2 + l)) (−Δ)ˡδ`,
`U*_λ = π^{(λ+m+1)/2} U_λ / Γ((λ + m + 1)/2)`,  `λ ≠ −m − 2l − 1`,
`U*_{−m−2l−1} = −π^{m/2−l}/(2^{2l+1} Γ(m/2 + l + 1)) ∂^{2l+1}δ`.

Here `λ` is real, written `s`, the distributions act on real test functions `φ` (smooth with
compact support on `ℝ^m`), `U*` through its coordinates, with `⟨(−Δ)ˡδ, φ⟩ = (−1)ˡΔˡφ(0)` and
`⟨∂^{2l+1}δ, φ⟩ⱼ = −(−1)ˡ∂ⱼΔˡφ(0)` (`∂^{2l+1} = ∂(−Δ)ˡ`, `⟨∂ⱼT, φ⟩ = −⟨T, ∂ⱼφ⟩`):

* `normalizedRadialT`, `normalizedRadialUCoord` — `⟨T*_s, φ⟩` and `⟨U*_s, φ⟩ⱼ`, with
  `normalizedRadialT_of_ne`, `normalizedRadialT_exceptional`, `normalizedRadialUCoord_of_ne`,
  `normalizedRadialUCoord_exceptional`;
* `normalizedRadialT_eq_tStar`, `normalizedRadialUCoord_eq_uStar` — the same distributions as the
  tempered `tStar` and `uStar` of [BDeS04b] (`ClassicalAnalysis/NormalizedRadial/Fourier.lean`) on
  `testSchwartz φ`, every real `s`, the exceptional points included (`laplacian_testSchwartz`,
  `lineDerivOp_testSchwartz`); [BDeS05, Lemma 3.1] for complex `λ` is the tempered one there;
* `neg_normalizedRadialT_coordDeriv`, `sum_normalizedRadialUCoord_coordDeriv`,
  `normalizedRadialUCoord_coordDeriv_comm` — `∂T*_λ = λU*_{λ−1}`, `∂U*_λ = U*_λ∂ = −2πT*_{λ−1}` on
  real test functions, every real `λ`, as §4 uses them;
* `normalizedRadialT_hessianTrace`, `normalizedRadialUCoord_hessianTrace` — `∂²T*_λ = −2πλT*_{λ−2}`
  and `∂²U*_λ = −2π(λ − 1)U*_{λ−2}`, as `⟨T*_λ, Δφ⟩ = 2πλ⟨T*_{λ−2}, φ⟩`;
* `normalizedRadialT_hessianTrace_iterate`, `normalizedRadialUCoord_hessianTrace_iterate` — `Δᵏ`
  on `T*` and `U*`;
* `hilbertDirac_kernel`, `hilbertDirac_odd`, `hilbertDirac_even` — **[BDeS05, §4.2 and
  Proposition 4.2]**: the Hilbert–Dirac kernel `𝓗∂ = (4π/a_{m+1})T*_{−m−1} = −(2/a_{m+1}) Fp 1/r^{m+1}`
  and `𝓗∂^{2k+1} = 2(2π)^{k+1}/a_{m+1} (m + 1)(m + 3)⋯(m + 2k − 1) T*_{−m−2k−1}`,
  `𝓗∂^{2k} = −2(2π)ᵏ/a_{m+1} (m + 1)⋯(m + 2k − 1) U*_{−m−2k}`, `𝓗 = −2U*_{−m}/a_{m+1}`
  (`hilbertKernel_eq_normalizedRadialUCoord`);
* `neg_laplacian_pow_delta`, `diracPow_even_delta`, `diracPow_odd_delta` — `∂ᵖδ` through
  `T*_{−m−2k}` and `U*_{−m−2k−1}` [BDeS05, Table 1]; `half_diracPow_even_delta`,
  `half_hilbertDirac_even`, `half_diracPow_odd_delta`, `half_hilbertDirac_odd` — the parts of
  `E^{(p)}(0±) = ±½∂ᵖδ + ½𝓗∂ᵖ` [BDeS05, p. 7];
* `sqrt_neg_laplacian_kernel`, `horvathKernel_zero_const`, `lambda_kernel` — the constants of
  [BDeS05, §§3 and 6]: the kernel of `(−Δ)^{1/2}`, Horváth's `N⃗_0`, and
  `Λ = ∇⃗∘N⃗_0 = (−Δ)R_1 = R_{−1} = 𝓗∂` (Riesz's `R_α` and Horváth's `N⃗_α` are `rieszStar` and
  `neg_lineDerivOp_rieszStar` of [BDeS04b]).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory Real
open scoped ContDiff SchwartzMap LineDeriv Laplacian

namespace ClassicalAnalysis

variable {m : ℕ} {φ : EuclideanPoint m → ℝ}

/-! ## The finite parts through `finitePartPow` -/

theorem finitePartIndex_eq_floor (μ : ℝ) : finitePartIndex μ = ⌊-μ⌋₊ := by
  rw [finitePartIndex, Int.floor_toNat]

/-- `T_s` is `⟨Fp r₊^{s+m−1}, a_mΣ⁰[φ]⟩` in the sense of `finitePartPow`, off `s = −m − 2l`. -/
theorem radialFinitePart_eq_finitePartPow (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
    {s : ℝ} (hs : ∀ l : ℕ, s ≠ -(m : ℝ) - 2 * l) :
    radialFinitePart m s φ = finitePartPow (s + m - 1) (sphereIntegralRadial m φ) := by
  by_cases h : ∃ n : ℕ, 0 < n ∧ s + m - 1 = -(n : ℝ)
  · obtain ⟨n, hn, hsn⟩ := h
    rcases Nat.even_or_odd n with ⟨l, rfl⟩ | ⟨l, rfl⟩
    · rw [hsn, finitePartPow_neg_natCast hn,
        radialFinitePart_eq_pseudofunction hφ hcs (l := l) (by rw [hsn]; push_cast; ring)]
      congr 1; ring
    · exact absurd (by push_cast at hsn; linarith) (hs l)
  · push Not at h
    rw [finitePartPow_of_ne h, radialFinitePart, finitePartIndex_eq_floor]

/-! ## The normalized distributions -/

variable (m) in
/-- The coefficient `π^{m/2−l}/(2^{2l} Γ(m/2 + l))` of `(−Δ)ˡδ` in `T*_{−m−2l}`. -/
def tStarDeltaCoeff (l : ℕ) : ℝ := π ^ ((m : ℝ) / 2 - l) / (2 ^ (2 * l) * Gamma ((m : ℝ) / 2 + l))

variable (m) in
/-- The coefficient `π^{m/2−l}/(2^{2l+1} Γ(m/2 + l + 1))` of `−∂^{2l+1}δ` in `U*_{−m−2l−1}`. -/
def uStarDeltaCoeff (l : ℕ) : ℝ :=
  π ^ ((m : ℝ) / 2 - l) / (2 ^ (2 * l + 1) * Gamma ((m : ℝ) / 2 + l + 1))

variable (m) in
/-- **`⟨T*_s, φ⟩`** [BDeS05, §3, p. 3]: `π^{(s+m)/2}⟨T_s, φ⟩/Γ((s + m)/2)` for `s ≠ −m − 2l`, and
`⟨T*_{−m−2l}, φ⟩ = π^{m/2−l}/(2^{2l}Γ(m/2 + l)) ⟨(−Δ)ˡδ, φ⟩`, `⟨(−Δ)ˡδ, φ⟩ = (−1)ˡΔˡφ(0)`. -/
def normalizedRadialT (s : ℝ) (φ : EuclideanPoint m → ℝ) : ℝ := by
  classical
  exact if h : ∃ l : ℕ, s = -(m : ℝ) - 2 * l then
    tStarDeltaCoeff m (Nat.find h) * ((-1) ^ Nat.find h * (hessianTrace^[Nat.find h] φ) 0)
  else π ^ ((s + m) / 2) / Gamma ((s + m) / 2) * radialFinitePart m s φ

variable (m) in
/-- **`⟨U*_s, φ⟩ⱼ`** [BDeS05, §3, p. 4]: `π^{(s+m+1)/2}⟨U_s, φ⟩ⱼ/Γ((s + m + 1)/2)` for
`s ≠ −m − 2l − 1`, and `⟨U*_{−m−2l−1}, φ⟩ⱼ = −π^{m/2−l}/(2^{2l+1}Γ(m/2 + l + 1)) ⟨∂^{2l+1}δ, φ⟩ⱼ`,
`⟨∂^{2l+1}δ, φ⟩ⱼ = −(−1)ˡ∂ⱼΔˡφ(0)`. -/
def normalizedRadialUCoord (j : Fin m) (s : ℝ) (φ : EuclideanPoint m → ℝ) : ℝ := by
  classical
  exact if h : ∃ l : ℕ, s = -(m : ℝ) - 2 * l - 1 then
    -uStarDeltaCoeff m (Nat.find h) *
      (-(-1) ^ Nat.find h * coordDeriv j (hessianTrace^[Nat.find h] φ) 0)
  else π ^ ((s + m + 1) / 2) / Gamma ((s + m + 1) / 2) * radialFinitePartCoord m j s φ

theorem normalizedRadialT_exceptional (l : ℕ) (φ : EuclideanPoint m → ℝ) :
    normalizedRadialT m (-(m : ℝ) - 2 * l) φ =
      tStarDeltaCoeff m l * ((-1) ^ l * (hessianTrace^[l] φ) 0) := by
  classical
  have h : ∃ l' : ℕ, -(m : ℝ) - 2 * l = -(m : ℝ) - 2 * l' := ⟨l, rfl⟩
  have hl : Nat.find h = l := by
    have := Nat.find_spec h
    exact_mod_cast (by linarith : ((Nat.find h : ℕ) : ℝ) = l)
  unfold normalizedRadialT
  split_ifs with h'
  · have hl' : Nat.find h' = l := hl
    rw [hl']
  · exact absurd h h'

theorem normalizedRadialT_of_ne {s : ℝ} (hs : ∀ l : ℕ, s ≠ -(m : ℝ) - 2 * l)
    (φ : EuclideanPoint m → ℝ) :
    normalizedRadialT m s φ = π ^ ((s + m) / 2) / Gamma ((s + m) / 2) * radialFinitePart m s φ := by
  classical
  unfold normalizedRadialT
  split_ifs with h'
  · obtain ⟨l, hl⟩ := h'
    exact absurd hl (hs l)
  · rfl

theorem normalizedRadialUCoord_exceptional (j : Fin m) (l : ℕ) (φ : EuclideanPoint m → ℝ) :
    normalizedRadialUCoord m j (-(m : ℝ) - 2 * l - 1) φ =
      -uStarDeltaCoeff m l * (-(-1) ^ l * coordDeriv j (hessianTrace^[l] φ) 0) := by
  classical
  have h : ∃ l' : ℕ, -(m : ℝ) - 2 * l - 1 = -(m : ℝ) - 2 * l' - 1 := ⟨l, rfl⟩
  have hl : Nat.find h = l := by
    have := Nat.find_spec h
    exact_mod_cast (by linarith : ((Nat.find h : ℕ) : ℝ) = l)
  unfold normalizedRadialUCoord
  split_ifs with h'
  · have hl' : Nat.find h' = l := hl
    rw [hl']
  · exact absurd h h'

theorem normalizedRadialUCoord_of_ne (j : Fin m) {s : ℝ} (hs : ∀ l : ℕ, s ≠ -(m : ℝ) - 2 * l - 1)
    (φ : EuclideanPoint m → ℝ) :
    normalizedRadialUCoord m j s φ =
      π ^ ((s + m + 1) / 2) / Gamma ((s + m + 1) / 2) * radialFinitePartCoord m j s φ := by
  classical
  unfold normalizedRadialUCoord
  split_ifs with h'
  · obtain ⟨l, hl⟩ := h'
    exact absurd hl (hs l)
  · rfl

/-- `π^{m/2−l}/(2^{2l}Γ(m/2 + l)) = (m + 2l) π^{m/2−l}/(2^{2l+1}Γ(m/2 + l + 1))`. -/
theorem tStarDeltaCoeff_eq (hm : 0 < m) (l : ℕ) :
    tStarDeltaCoeff m l = ((m : ℝ) + 2 * l) * uStarDeltaCoeff m l := by
  have h0 : (m : ℝ) / 2 + l ≠ 0 := by positivity
  rw [tStarDeltaCoeff, uStarDeltaCoeff, Real.Gamma_add_one h0, pow_succ]
  have hG : Gamma ((m : ℝ) / 2 + l) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  field_simp

/-- `π^{m/2−l}/(2^{2l+1}Γ(m/2 + l + 1)) = 2π · π^{m/2−l−1}/(2^{2l+2}Γ(m/2 + l + 1))`. -/
theorem uStarDeltaCoeff_eq (l : ℕ) :
    uStarDeltaCoeff m l = 2 * π * tStarDeltaCoeff m (l + 1) := by
  rw [uStarDeltaCoeff, tStarDeltaCoeff]
  have hπ : π ^ ((m : ℝ) / 2 - l) = π * π ^ ((m : ℝ) / 2 - ((l + 1 : ℕ) : ℝ)) := by
    have := Real.rpow_add pi_pos 1 ((m : ℝ) / 2 - ((l + 1 : ℕ) : ℝ))
    rw [Real.rpow_one] at this
    rw [← this]
    congr 1; push_cast; ring
  rw [hπ, show (m : ℝ) / 2 + ((l + 1 : ℕ) : ℝ) = (m : ℝ) / 2 + l + 1 by push_cast; ring,
    show 2 * (l + 1) = (2 * l + 1) + 1 by ring, pow_succ]
  ring

/-! ## `∂T*_λ` and `∂U*_λ` on real test functions -/

/-- **`∂T*_λ = λU*_{λ−1}`** [BDeS05, Lemma 3.1 (ii)], every real `λ`:
`−⟨T*_s, ∂ⱼφ⟩ = s⟨U*_{s−1}, φ⟩ⱼ`. -/
theorem neg_normalizedRadialT_coordDeriv (hm : 0 < m) (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) (j : Fin m) (s : ℝ) :
    -normalizedRadialT m s (coordDeriv j φ) = s * normalizedRadialUCoord m j (s - 1) φ := by
  by_cases h : ∃ l : ℕ, s = -(m : ℝ) - 2 * l
  · obtain ⟨l, rfl⟩ := h
    rw [normalizedRadialT_exceptional, normalizedRadialUCoord_exceptional,
      ← coordDeriv_hessianTrace_iterate hφ, tStarDeltaCoeff_eq hm]
    ring
  · push Not at h
    rw [normalizedRadialT_of_ne h, normalizedRadialUCoord_of_ne j (fun l hl => h l (by linarith)),
      show (s - 1 + m + 1) / 2 = (s + m) / 2 by ring]
    linear_combination π ^ ((s + m) / 2) / Gamma ((s + m) / 2) *
      neg_radialFinitePart_coordDeriv_of_ne hφ hcs j h

/-- `∑ⱼ ∂ⱼΔˡ∂ⱼφ(0) = Δ^{l+1}φ(0)`. -/
theorem sum_coordDeriv_hessianTrace_iterate_coordDeriv (hφ : ContDiff ℝ ∞ φ) (l : ℕ) :
    ∑ j, coordDeriv j (hessianTrace^[l] (coordDeriv j φ)) 0 = (hessianTrace^[l + 1] φ) 0 := by
  rw [← sum_coordDeriv_coordDeriv_hessianTrace_iterate hφ l 0]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← coordDeriv_hessianTrace_iterate hφ]

/-- **`∂U*_λ = U*_λ∂ = −2πT*_{λ−1}`** [BDeS05, Lemma 3.1 (ii)], every real `λ`, the scalar part:
`∑ⱼ⟨U*_s, ∂ⱼφ⟩ⱼ = −2π⟨T*_{s−1}, φ⟩`. -/
theorem sum_normalizedRadialUCoord_coordDeriv (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) (s : ℝ) :
    ∑ j, normalizedRadialUCoord m j s (coordDeriv j φ) = -(2 * π * normalizedRadialT m (s - 1) φ) := by
  by_cases h : ∃ l : ℕ, s = -(m : ℝ) - 2 * l - 1
  · obtain ⟨l, rfl⟩ := h
    simp only [normalizedRadialUCoord_exceptional]
    rw [show -(m : ℝ) - 2 * l - 1 - 1 = -(m : ℝ) - 2 * ((l + 1 : ℕ) : ℝ) by push_cast; ring,
      normalizedRadialT_exceptional, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_coordDeriv_hessianTrace_iterate_coordDeriv hφ, uStarDeltaCoeff_eq]
    ring
  · push Not at h
    by_cases h1 : s = 1 - m
    · subst h1
      rw [Finset.sum_congr rfl fun j _ => normalizedRadialUCoord_of_ne j h _,
        ← Finset.mul_sum, sum_radialFinitePartCoord_coordDeriv_one_sub hφ hcs,
        show (1 : ℝ) - m - 1 = -(m : ℝ) - 2 * ((0 : ℕ) : ℝ) by push_cast; ring,
        normalizedRadialT_exceptional, sphereMeasure_real_univ_eq_two_mul,
        show ((1 : ℝ) - m + m + 1) / 2 = 1 by ring, Real.Gamma_one, Real.rpow_one]
      simp only [tStarDeltaCoeff, Nat.cast_zero, sub_zero, mul_zero, pow_zero, one_mul, add_zero,
        Function.iterate_zero, id]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul pi_pos.le]
      ring_nf
    · have hne : ∀ l : ℕ, s ≠ -(m : ℝ) - 2 * l + 1 := fun l hl => by
        rcases l with _ | l
        · exact h1 (by rw [hl]; push_cast; ring)
        · exact h l (by rw [hl]; push_cast; ring)
      rw [Finset.sum_congr rfl fun j _ => normalizedRadialUCoord_of_ne j h _, ← Finset.mul_sum,
        sum_radialFinitePartCoord_coordDeriv_of_ne hφ hcs hne,
        normalizedRadialT_of_ne (fun l hl => hne l (by linarith)),
        show (s + m + 1) / 2 = (s - 1 + m) / 2 + 1 by ring]
      have hz : (s - 1 + m) / 2 ≠ 0 := fun hz => h1 (by linarith)
      have key := rpow_div_Gamma_add_one_mul _ hz
      linear_combination (-radialFinitePart m (s - 1) φ) * key

/-- **`∂U*_λ` and `U*_λ∂` are scalar** [BDeS05, Lemma 3.1 (ii)]: the bivector part
`⟨U*_s, ∂ⱼφ⟩ₖ − ⟨U*_s, ∂ₖφ⟩ⱼ` vanishes, every real `s`. -/
theorem normalizedRadialUCoord_coordDeriv_comm (hφ : ContDiff ℝ ∞ φ) (j k : Fin m) (s : ℝ) :
    normalizedRadialUCoord m k s (coordDeriv j φ) = normalizedRadialUCoord m j s (coordDeriv k φ) := by
  by_cases h : ∃ l : ℕ, s = -(m : ℝ) - 2 * l - 1
  · obtain ⟨l, rfl⟩ := h
    rw [normalizedRadialUCoord_exceptional, normalizedRadialUCoord_exceptional,
      ← coordDeriv_hessianTrace_iterate hφ, ← coordDeriv_hessianTrace_iterate hφ,
      coordDeriv_comm (contDiff_hessianTrace_iterate hφ l)]
  · push Not at h
    rw [normalizedRadialUCoord_of_ne k h, normalizedRadialUCoord_of_ne j h,
      radialFinitePartCoord_coordDeriv_comm hφ j k s]

/-! ## Linearity and `∂² = −Δ` -/

theorem sphereIntegralRadial_finsetSum {ι : Type*} (I : Finset ι)
    {f : ι → EuclideanPoint m → ℝ} (hf : ∀ k ∈ I, Continuous (f k)) (r : ℝ) :
    sphereIntegralRadial m (fun y => ∑ k ∈ I, f k y) r =
      ∑ k ∈ I, sphereIntegralRadial m (f k) r := by
  simp only [sphereIntegralRadial]
  exact integral_finsetSum _ fun k hk => integrable_sphereMeasure_of_continuous (by
    have := hf k hk
    fun_prop)

/-- `T*_s` is additive off `s = −m − 2l`. -/
theorem normalizedRadialT_finsetSum {ι : Type*} (I : Finset ι) {f : ι → EuclideanPoint m → ℝ}
    (hf : ∀ k ∈ I, ContDiff ℝ ∞ (f k)) (hc : ∀ k ∈ I, HasCompactSupport (f k)) {s : ℝ}
    (hs : ∀ l : ℕ, s ≠ -(m : ℝ) - 2 * l) :
    normalizedRadialT m s (fun y => ∑ k ∈ I, f k y) = ∑ k ∈ I, normalizedRadialT m s (f k) := by
  simp only [normalizedRadialT_of_ne hs, ← Finset.mul_sum]
  congr 1
  rw [radialFinitePart_eq_finitePartPow (ContDiff.sum fun k hk => hf k hk)
      (hasCompactSupport_finsetSum_euclidean I hc) hs,
    funext (sphereIntegralRadial_finsetSum I fun k hk => (hf k hk).continuous),
    finitePartPow_finsetSum _ (fun k hk => contDiff_sphereIntegralRadial (hf k hk))
      (fun k hk => hasCompactSupport_sphereIntegralRadial (hc k hk))]
  exact Finset.sum_congr rfl fun k hk =>
    (radialFinitePart_eq_finitePartPow (hf k hk) (hc k hk) hs).symm

/-- `U*_s` is additive off `s = −m − 2l − 1`. -/
theorem normalizedRadialUCoord_finsetSum {ι : Type*} (I : Finset ι)
    {f : ι → EuclideanPoint m → ℝ} (hf : ∀ k ∈ I, ContDiff ℝ ∞ (f k))
    (hc : ∀ k ∈ I, HasCompactSupport (f k)) (j : Fin m) {s : ℝ}
    (hs : ∀ l : ℕ, s ≠ -(m : ℝ) - 2 * l - 1) :
    normalizedRadialUCoord m j s (fun y => ∑ k ∈ I, f k y) =
      ∑ k ∈ I, normalizedRadialUCoord m j s (f k) := by
  simp only [normalizedRadialUCoord_of_ne j hs, ← Finset.mul_sum]
  congr 1
  exact radialFinitePartCoord_finsetSum I hf hc j fun l hl => hs l (by push_cast at hl; linarith)

/-- **`∂²T*_λ = −2πλT*_{λ−2}`**: `⟨T*_s, Δφ⟩ = 2πs⟨T*_{s−2}, φ⟩`, every real `s`. -/
theorem normalizedRadialT_hessianTrace (hm : 0 < m) (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) (s : ℝ) :
    normalizedRadialT m s (hessianTrace φ) = 2 * π * s * normalizedRadialT m (s - 2) φ := by
  by_cases h : ∃ l : ℕ, s = -(m : ℝ) - 2 * l
  · obtain ⟨l, rfl⟩ := h
    rw [normalizedRadialT_exceptional,
      show -(m : ℝ) - 2 * l - 2 = -(m : ℝ) - 2 * ((l + 1 : ℕ) : ℝ) by push_cast; ring,
      normalizedRadialT_exceptional, ← Function.iterate_succ_apply,
      tStarDeltaCoeff_eq hm l, uStarDeltaCoeff_eq]
    ring
  · push Not at h
    have hd : ∀ i : Fin m, ContDiff ℝ ∞ (coordDeriv i (coordDeriv i φ)) := fun i =>
      contDiff_coordDeriv (contDiff_coordDeriv hφ i) i
    rw [hessianTrace_eq_sum_coordDeriv hφ,
      normalizedRadialT_finsetSum _ (fun i _ => hd i)
        (fun i _ => hasCompactSupport_coordDeriv (hasCompactSupport_coordDeriv hcs i) i) h]
    have h1 : ∀ i : Fin m, normalizedRadialT m s (coordDeriv i (coordDeriv i φ)) =
        -(s * normalizedRadialUCoord m i (s - 1) (coordDeriv i φ)) := fun i => by
      rw [← neg_normalizedRadialT_coordDeriv hm (contDiff_coordDeriv hφ i)
        (hasCompactSupport_coordDeriv hcs i), neg_neg]
    rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_neg_distrib, ← Finset.mul_sum,
      sum_normalizedRadialUCoord_coordDeriv hφ hcs, show s - 1 - 1 = s - 2 by ring]
    ring

/-- **`∂²U*_λ = −2π(λ − 1)U*_{λ−2}`**: `⟨U*_s, Δφ⟩ⱼ = 2π(s − 1)⟨U*_{s−2}, φ⟩ⱼ`, every real `s`. -/
theorem normalizedRadialUCoord_hessianTrace (hm : 0 < m) (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) (j : Fin m) (s : ℝ) :
    normalizedRadialUCoord m j s (hessianTrace φ) =
      2 * π * (s - 1) * normalizedRadialUCoord m j (s - 2) φ := by
  by_cases h : ∃ l : ℕ, s = -(m : ℝ) - 2 * l - 1
  · obtain ⟨l, rfl⟩ := h
    rw [normalizedRadialUCoord_exceptional,
      show -(m : ℝ) - 2 * l - 1 - 2 = -(m : ℝ) - 2 * ((l + 1 : ℕ) : ℝ) - 1 by push_cast; ring,
      normalizedRadialUCoord_exceptional, ← Function.iterate_succ_apply,
      uStarDeltaCoeff_eq l, tStarDeltaCoeff_eq hm (l + 1)]
    push_cast
    ring
  · push Not at h
    have hd : ∀ i : Fin m, ContDiff ℝ ∞ (coordDeriv i (coordDeriv i φ)) := fun i =>
      contDiff_coordDeriv (contDiff_coordDeriv hφ i) i
    rw [hessianTrace_eq_sum_coordDeriv hφ,
      normalizedRadialUCoord_finsetSum _ (fun i _ => hd i)
        (fun i _ => hasCompactSupport_coordDeriv (hasCompactSupport_coordDeriv hcs i) i) j h]
    have h1 : ∀ i : Fin m, normalizedRadialUCoord m j s (coordDeriv i (coordDeriv i φ)) =
        normalizedRadialUCoord m i s (coordDeriv i (coordDeriv j φ)) := fun i => by
      rw [normalizedRadialUCoord_coordDeriv_comm (contDiff_coordDeriv hφ i) i j s,
        coordDeriv_comm hφ j i]
    rw [Finset.sum_congr rfl fun i _ => h1 i,
      sum_normalizedRadialUCoord_coordDeriv (contDiff_coordDeriv hφ j)
        (hasCompactSupport_coordDeriv hcs j),
      ← neg_neg (normalizedRadialT m (s - 1) (coordDeriv j φ)),
      neg_normalizedRadialT_coordDeriv hm hφ hcs j, show s - 1 - 1 = s - 2 by ring]
    ring

/-- `T*_s(Δᵏφ) = ∏_{i<k} 2π(s − 2i) · T*_{s−2k}(φ)`. -/
theorem normalizedRadialT_hessianTrace_iterate (hm : 0 < m) (s : ℝ) (k : ℕ) :
    ∀ {φ : EuclideanPoint m → ℝ}, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      normalizedRadialT m s (hessianTrace^[k] φ) =
        (∏ i ∈ Finset.range k, (2 * π * (s - 2 * i))) * normalizedRadialT m (s - 2 * k) φ := by
  induction k with
  | zero => intro φ _ _; simp
  | succ k ih =>
    intro φ hφ hcs
    rw [Function.iterate_succ_apply, ih (contDiff_hessianTrace hφ) (hasCompactSupport_hessianTrace hφ hcs),
      normalizedRadialT_hessianTrace hm hφ hcs, Finset.prod_range_succ,
      show s - 2 * k - 2 = s - 2 * ((k + 1 : ℕ) : ℝ) by push_cast; ring]
    ring

/-- `U*_s(Δᵏφ) = ∏_{i<k} 2π(s − 2i − 1) · U*_{s−2k}(φ)`. -/
theorem normalizedRadialUCoord_hessianTrace_iterate (hm : 0 < m) (j : Fin m) (s : ℝ) (k : ℕ) :
    ∀ {φ : EuclideanPoint m → ℝ}, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      normalizedRadialUCoord m j s (hessianTrace^[k] φ) =
        (∏ i ∈ Finset.range k, (2 * π * (s - 2 * i - 1))) *
          normalizedRadialUCoord m j (s - 2 * k) φ := by
  induction k with
  | zero => intro φ _ _; simp
  | succ k ih =>
    intro φ hφ hcs
    rw [Function.iterate_succ_apply, ih (contDiff_hessianTrace hφ) (hasCompactSupport_hessianTrace hφ hcs),
      normalizedRadialUCoord_hessianTrace hm hφ hcs, Finset.prod_range_succ,
      show s - 2 * k - 2 = s - 2 * ((k + 1 : ℕ) : ℝ) by push_cast; ring]
    ring

theorem prod_two_pi_neg_odd (m k : ℕ) :
    ∏ i ∈ Finset.range k, (2 * π * (-(m : ℝ) - 1 - 2 * i)) =
      (-1) ^ k * ((2 * π) ^ k * ∏ i ∈ Finset.range k, ((m : ℝ) + 2 * i + 1)) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.prod_range_succ, ih, Finset.prod_range_succ]; ring

/-! ## Constants -/

/-- `a_{m+1} = 2π^{(m+1)/2}/Γ((m + 1)/2)`. -/
theorem sphereMeasure_succ_eq (m : ℕ) :
    (sphereMeasure (m + 1)).real univ = 2 * π ^ (((m : ℝ) + 1) / 2) / Gamma (((m : ℝ) + 1) / 2) := by
  rw [sphereMeasure_real_univ_eq_two_mul, sqrt_pi_pow]
  push_cast
  rfl

/-- `2/a_{m+1} = Γ((m + 1)/2)/π^{(m+1)/2}`. -/
theorem two_div_sphereMeasure_succ (m : ℕ) :
    2 / (sphereMeasure (m + 1)).real univ = Gamma (((m : ℝ) + 1) / 2) / π ^ (((m : ℝ) + 1) / 2) := by
  rw [sphereMeasure_succ_eq]
  have : Gamma (((m : ℝ) + 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have : π ^ (((m : ℝ) + 1) / 2) ≠ 0 := (Real.rpow_pos_of_pos pi_pos _).ne'
  field_simp

/-- `U*_{−m} = U_{−m}`: `π^{1/2}/Γ(1/2) = 1`. -/
theorem normalizedRadialUCoord_neg (j : Fin m) (φ : EuclideanPoint m → ℝ) :
    normalizedRadialUCoord m j (-(m : ℝ)) φ = radialFinitePartCoord m j (-(m : ℝ)) φ := by
  rw [normalizedRadialUCoord_of_ne j fun l hl => by linarith [show (0 : ℝ) ≤ l from l.cast_nonneg],
    show (-(m : ℝ) + m + 1) / 2 = 1 / 2 by ring, Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow,
    div_self (Real.sqrt_pos.2 pi_pos).ne', one_mul]

/-- `T*_{−m−1} = −T_{−m−1}/(2π)`: `π^{−1/2}/Γ(−1/2) = −1/(2π)`. -/
theorem normalizedRadialT_neg_sub_one (φ : EuclideanPoint m → ℝ) :
    normalizedRadialT m (-(m : ℝ) - 1) φ = -(1 / (2 * π)) * radialFinitePart m (-(m : ℝ) - 1) φ := by
  rw [normalizedRadialT_of_ne fun l hl => by
      have : (2 : ℝ) * l = 1 := by linarith
      have h2 : (2 * l : ℕ) = 1 := by exact_mod_cast this
      omega,
    show (-(m : ℝ) - 1 + m) / 2 = -(1 / 2) by ring]
  have hG : Gamma (-(1 / 2) : ℝ) = -2 * Real.sqrt π := by
    have h := Real.Gamma_add_one (s := -(1 / 2 : ℝ)) (by norm_num)
    rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, Real.Gamma_one_half_eq] at h
    linarith
  have hs : Real.sqrt π ≠ 0 := (Real.sqrt_pos.2 pi_pos).ne'
  have hss : Real.sqrt π * Real.sqrt π = π := Real.mul_self_sqrt pi_pos.le
  have key : π ^ (-(1 / 2 : ℝ)) / Gamma (-(1 / 2)) = -(1 / (2 * π)) := by
    rw [hG, Real.rpow_neg pi_pos.le, ← Real.sqrt_eq_rpow]
    field_simp
    rw [Real.sq_sqrt pi_pos.le]
  rw [key]

/-! ## [BDeS05, §4.1]: the Hilbert kernel -/

/-- **[BDeS05, §4.1, p. 5]**: `𝓗 = (2/a_{m+1}) Pv ω̄/r^m = −Γ((m + 1)/2)/π^{(m+1)/2} U*_{−m}`,
with `⟨Pv ω̄/r^m, φ⟩ⱼ = −⟨U_{−m}, φ⟩ⱼ`. -/
theorem hilbertKernel_eq_normalizedRadialUCoord (j : Fin m) (φ : EuclideanPoint m → ℝ) :
    2 / (sphereMeasure (m + 1)).real univ * -radialFinitePartCoord m j (-(m : ℝ)) φ =
      -(Gamma (((m : ℝ) + 1) / 2) / π ^ (((m : ℝ) + 1) / 2)) *
        normalizedRadialUCoord m j (-(m : ℝ)) φ := by
  rw [two_div_sphereMeasure_succ, normalizedRadialUCoord_neg]
  ring

/-- **[BDeS05, §4.2, p. 7]**: the Hilbert–Dirac kernel `𝓗∂ = ∂𝓗 = 2πΓ((m + 1)/2)/π^{(m+1)/2}
T*_{−m−1} = (4π/a_{m+1}) T*_{−m−1} = −(2/a_{m+1}) Fp 1/r^{m+1}`, with
`⟨𝓗∂, φ⟩ = ∑ⱼ⟨𝓗, ∂ⱼφ⟩ⱼ`, `⟨𝓗, ψ⟩ⱼ = −(2/a_{m+1})⟨U_{−m}, ψ⟩ⱼ`. -/
theorem hilbertDirac_kernel (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) :
    (∑ j, 2 / (sphereMeasure (m + 1)).real univ * -radialFinitePartCoord m j (-(m : ℝ))
        (coordDeriv j φ)) =
        2 * π * (Gamma (((m : ℝ) + 1) / 2) / π ^ (((m : ℝ) + 1) / 2)) *
          normalizedRadialT m (-(m : ℝ) - 1) φ ∧
      2 * π * (Gamma (((m : ℝ) + 1) / 2) / π ^ (((m : ℝ) + 1) / 2)) *
          normalizedRadialT m (-(m : ℝ) - 1) φ =
        4 * π / (sphereMeasure (m + 1)).real univ * normalizedRadialT m (-(m : ℝ) - 1) φ ∧
      4 * π / (sphereMeasure (m + 1)).real univ * normalizedRadialT m (-(m : ℝ) - 1) φ =
        -(2 / (sphereMeasure (m + 1)).real univ) * radialFinitePart m (-(m : ℝ) - 1) φ := by
  have ha : (sphereMeasure (m + 1)).real univ ≠ 0 := (sphereMeasure_real_univ_pos m.succ_pos).ne'
  have hc := two_div_sphereMeasure_succ m
  refine ⟨?_, ?_, ?_⟩
  · have h := sum_normalizedRadialUCoord_coordDeriv hφ hcs (-(m : ℝ))
    simp only [normalizedRadialUCoord_neg] at h
    rw [← Finset.mul_sum, Finset.sum_neg_distrib, h, ← hc]
    ring
  · rw [← hc]; field_simp; ring
  · rw [normalizedRadialT_neg_sub_one]; field_simp; ring

/-! ## [BDeS05, Proposition 4.2] -/

/-- **[BDeS05, Proposition 4.2], `p = 2k + 1`**: `𝓗∂^{2k+1} = ∂^{2k+1}𝓗 = (4π/a_{m+1})T*_{−m−1}∂^{2k}
= 2(2π)^{k+1}/a_{m+1} (m + 1)(m + 3)⋯(m + 2k − 1) T*_{−m−2k−1}`:
`⟨𝓗∂^{2k+1}, φ⟩ = (−1)ᵏ∑ⱼ⟨𝓗, ∂ⱼΔᵏφ⟩ⱼ`, `∂^{2k+1} = ∂(−Δ)ᵏ`. -/
theorem hilbertDirac_odd (hm : 0 < m) (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (k : ℕ) :
    (-1) ^ k * ∑ j, 2 / (sphereMeasure (m + 1)).real univ *
        -normalizedRadialUCoord m j (-(m : ℝ)) (coordDeriv j (hessianTrace^[k] φ)) =
      2 * (2 * π) ^ (k + 1) / (sphereMeasure (m + 1)).real univ *
        (∏ i ∈ Finset.range k, ((m : ℝ) + 2 * i + 1)) *
          normalizedRadialT m (-(m : ℝ) - 2 * k - 1) φ := by
  have hk := contDiff_hessianTrace_iterate hφ k
  rw [← Finset.mul_sum, Finset.sum_neg_distrib,
    sum_normalizedRadialUCoord_coordDeriv hk (hasCompactSupport_hessianTrace_iterate hφ hcs k),
    normalizedRadialT_hessianTrace_iterate hm _ k hφ hcs]
  have hp : ∏ i ∈ Finset.range k, (2 * π * (-(m : ℝ) - 1 - 2 * i)) =
      (-1) ^ k * ((2 * π) ^ k * ∏ i ∈ Finset.range k, ((m : ℝ) + 2 * i + 1)) :=
    prod_two_pi_neg_odd m k
  rw [hp, show -(m : ℝ) - 1 - 2 * k = -(m : ℝ) - 2 * k - 1 by ring]
  have h1 : ((-1 : ℝ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
  linear_combination (2 / (sphereMeasure (m + 1)).real univ * (2 * π) *
    ((2 * π) ^ k * ∏ i ∈ Finset.range k, ((m : ℝ) + 2 * i + 1)) *
      normalizedRadialT m (-(m : ℝ) - 2 * k - 1) φ) * h1

/-- **[BDeS05, Proposition 4.2], `p = 2k`**: `𝓗∂^{2k} = ∂^{2k}𝓗 = 𝓗(−Δ)ᵏ = −(2/a_{m+1})U*_{−m}∂^{2k}
= −2(2π)ᵏ/a_{m+1} (m + 1)(m + 3)⋯(m + 2k − 1) U*_{−m−2k}`: `⟨𝓗∂^{2k}, φ⟩ⱼ = (−1)ᵏ⟨𝓗, Δᵏφ⟩ⱼ`. -/
theorem hilbertDirac_even (hm : 0 < m) (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
    (j : Fin m) (k : ℕ) :
    (-1) ^ k * (2 / (sphereMeasure (m + 1)).real univ *
        -normalizedRadialUCoord m j (-(m : ℝ)) (hessianTrace^[k] φ)) =
      -(2 * (2 * π) ^ k / (sphereMeasure (m + 1)).real univ *
        (∏ i ∈ Finset.range k, ((m : ℝ) + 2 * i + 1)) *
          normalizedRadialUCoord m j (-(m : ℝ) - 2 * k) φ) := by
  rw [normalizedRadialUCoord_hessianTrace_iterate hm j _ k hφ hcs]
  have hp : ∏ i ∈ Finset.range k, (2 * π * (-(m : ℝ) - 2 * i - 1)) =
      (-1) ^ k * ((2 * π) ^ k * ∏ i ∈ Finset.range k, ((m : ℝ) + 2 * i + 1)) := by
    rw [← prod_two_pi_neg_odd m k]
    exact Finset.prod_congr rfl fun i _ => by ring
  rw [hp]
  have h1 : ((-1 : ℝ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
  linear_combination (-(2 / (sphereMeasure (m + 1)).real univ) *
    ((2 * π) ^ k * ∏ i ∈ Finset.range k, ((m : ℝ) + 2 * i + 1)) *
      normalizedRadialUCoord m j (-(m : ℝ) - 2 * k) φ) * h1

/-! ## The δ-rows: `∂ᵖδ` through `T*` and `U*` -/

theorem pi_rpow_add_natCast (x : ℝ) (k : ℕ) : π ^ (x + k) = π ^ (x - k) * π ^ (2 * k) := by
  rw [← Real.rpow_natCast π (2 * k), ← Real.rpow_add pi_pos]
  congr 1; push_cast; ring

theorem tStarDeltaCoeff_mul (hm : 0 < m) (k : ℕ) :
    2 ^ (2 * k) * Gamma ((m : ℝ) / 2 + k) / π ^ ((m : ℝ) / 2 - k) * tStarDeltaCoeff m k = 1 := by
  have hG : Gamma ((m : ℝ) / 2 + k) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hp : π ^ ((m : ℝ) / 2 - k) ≠ 0 := (Real.rpow_pos_of_pos pi_pos _).ne'
  rw [tStarDeltaCoeff]
  field_simp

theorem uStarDeltaCoeff_mul (hm : 0 < m) (k : ℕ) :
    2 ^ (2 * k + 1) * Gamma ((m : ℝ) / 2 + k + 1) / π ^ ((m : ℝ) / 2 - k) * uStarDeltaCoeff m k =
      1 := by
  have hG : Gamma ((m : ℝ) / 2 + k + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hp : π ^ ((m : ℝ) / 2 - k) ≠ 0 := (Real.rpow_pos_of_pos pi_pos _).ne'
  rw [uStarDeltaCoeff]
  field_simp

/-- **`(−Δ)ᵏδ = 2^{2k}Γ(m/2 + k)/π^{m/2−k} T*_{−m−2k}`** [BDeS05, §3, p. 3, and §6, p. 11,
`R_{−2l}`]: `(−1)ᵏΔᵏφ(0) = 2^{2k}Γ(m/2 + k)/π^{m/2−k} ⟨T*_{−m−2k}, φ⟩`. -/
theorem neg_laplacian_pow_delta (hm : 0 < m) (k : ℕ) (φ : EuclideanPoint m → ℝ) :
    (-1) ^ k * (hessianTrace^[k] φ) 0 =
      2 ^ (2 * k) * Gamma ((m : ℝ) / 2 + k) / π ^ ((m : ℝ) / 2 - k) *
        normalizedRadialT m (-(m : ℝ) - 2 * k) φ := by
  rw [normalizedRadialT_exceptional, ← mul_assoc, tStarDeltaCoeff_mul hm, one_mul]

/-- **[BDeS05, Table 1, rows 2 and 4]**: `∂^{2k} = (2π)^{2k}Γ(m/2 + k)/π^{m/2+k} T*_{−m−2k}∗`,
`⟨∂^{2k}δ, φ⟩ = (−1)ᵏΔᵏφ(0)`. -/
theorem diracPow_even_delta (hm : 0 < m) (k : ℕ) (φ : EuclideanPoint m → ℝ) :
    (-1) ^ k * (hessianTrace^[k] φ) 0 =
      (2 * π) ^ (2 * k) * Gamma ((m : ℝ) / 2 + k) / π ^ ((m : ℝ) / 2 + k) *
        normalizedRadialT m (-(m : ℝ) - 2 * k) φ := by
  rw [neg_laplacian_pow_delta hm, pi_rpow_add_natCast, mul_pow]
  have hp : π ^ (2 * k) ≠ 0 := pow_ne_zero _ pi_pos.ne'
  field_simp

/-- **[BDeS05, Table 1, rows 1 and 3]**: `∂^{2k+1} = −(2π)^{2k+1}Γ(m/2 + k + 1)/π^{m/2+k+1}
U*_{−m−2k−1}∗`, `⟨∂^{2k+1}δ, φ⟩ⱼ = −(−1)ᵏ∂ⱼΔᵏφ(0)`. -/
theorem diracPow_odd_delta (hm : 0 < m) (j : Fin m) (k : ℕ) (φ : EuclideanPoint m → ℝ) :
    -(-1) ^ k * coordDeriv j (hessianTrace^[k] φ) 0 =
      -((2 * π) ^ (2 * k + 1) * Gamma ((m : ℝ) / 2 + k + 1) / π ^ ((m : ℝ) / 2 + k + 1)) *
        normalizedRadialUCoord m j (-(m : ℝ) - 2 * k - 1) φ := by
  have h := uStarDeltaCoeff_mul hm k
  rw [normalizedRadialUCoord_exceptional]
  have hp : π ^ ((m : ℝ) / 2 + k + 1) = π ^ ((m : ℝ) / 2 - k) * π ^ (2 * k + 1) := by
    rw [← Real.rpow_natCast π (2 * k + 1), ← Real.rpow_add pi_pos]
    congr 1; push_cast; ring
  have hq : π ^ (2 * k + 1) ≠ 0 := pow_ne_zero _ pi_pos.ne'
  have hr : π ^ ((m : ℝ) / 2 - k) ≠ 0 := (Real.rpow_pos_of_pos pi_pos _).ne'
  have hC : (2 * π) ^ (2 * k + 1) * Gamma ((m : ℝ) / 2 + k + 1) / π ^ ((m : ℝ) / 2 + k + 1) =
      2 ^ (2 * k + 1) * Gamma ((m : ℝ) / 2 + k + 1) / π ^ ((m : ℝ) / 2 - k) := by
    rw [hp, mul_pow]; field_simp
  rw [hC]
  linear_combination ((-1) ^ k * coordDeriv j (hessianTrace^[k] φ) 0) * h

/-! ## [BDeS05, §4.2]: the boundary values `E^{(p)}(0±, x)` -/

/-- **[BDeS05, p. 7], `E^{(2k)}(0±)`, the term `±½∂^{2k}δ`**:
`½⟨∂^{2k}δ, φ⟩ = 2^{2k−1}Γ(m/2 + k)/π^{m/2−k} ⟨T*_{−m−2k}, φ⟩`. -/
theorem half_diracPow_even_delta (hm : 0 < m) (k : ℕ) (φ : EuclideanPoint m → ℝ) :
    1 / 2 * ((-1) ^ k * (hessianTrace^[k] φ) 0) =
      2 ^ (2 * k) / 2 * Gamma ((m : ℝ) / 2 + k) / π ^ ((m : ℝ) / 2 - k) *
        normalizedRadialT m (-(m : ℝ) - 2 * k) φ := by
  rw [neg_laplacian_pow_delta hm]
  ring

/-- `2(2π)ᵏ/a_{m+1} (m + 1)⋯(m + 2k − 1) = 2^{2k}Γ((m + 1)/2 + k)/π^{(m+1)/2−k}`. -/
theorem two_mul_two_pi_pow_div_mul_prod (m k : ℕ) :
    2 * (2 * π) ^ k / (sphereMeasure (m + 1)).real univ *
        ∏ i ∈ Finset.range k, ((m : ℝ) + 2 * i + 1) =
      2 ^ (2 * k) * Gamma (((m : ℝ) + 1) / 2 + k) / π ^ (((m : ℝ) + 1) / 2 - k) := by
  have hG : Gamma (((m : ℝ) + 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hp : π ^ (((m : ℝ) + 1) / 2 - k) ≠ 0 := (Real.rpow_pos_of_pos pi_pos _).ne'
  have hq : π ^ k ≠ 0 := pow_ne_zero _ pi_pos.ne'
  have hpk : π ^ (((m : ℝ) + 1) / 2) = π ^ (((m : ℝ) + 1) / 2 - k) * π ^ k := by
    rw [← Real.rpow_natCast π k, ← Real.rpow_add pi_pos]; congr 1; ring
  rw [show 2 * (2 * π) ^ k / (sphereMeasure (m + 1)).real univ *
      ∏ i ∈ Finset.range k, ((m : ℝ) + 2 * i + 1) = (2 * π) ^ k *
        (2 / (sphereMeasure (m + 1)).real univ) * ∏ i ∈ Finset.range k, ((m : ℝ) + 2 * i + 1) by
      ring,
    two_div_sphereMeasure_succ, prod_odd_eq_Gamma, hpk, mul_pow]
  field_simp
  ring

/-- **[BDeS05, p. 7], `E^{(2k)}(0±)`, the term `½𝓗∂^{2k}`**:
`½⟨𝓗∂^{2k}, φ⟩ⱼ = −2^{2k−1}Γ((m + 1)/2 + k)/π^{(m+1)/2−k} ⟨U*_{−m−2k}, φ⟩ⱼ`. -/
theorem half_hilbertDirac_even (hm : 0 < m) (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
    (j : Fin m) (k : ℕ) :
    1 / 2 * ((-1) ^ k * (2 / (sphereMeasure (m + 1)).real univ *
        -normalizedRadialUCoord m j (-(m : ℝ)) (hessianTrace^[k] φ))) =
      -(2 ^ (2 * k) / 2 * Gamma (((m : ℝ) + 1) / 2 + k) / π ^ (((m : ℝ) + 1) / 2 - k) *
        normalizedRadialUCoord m j (-(m : ℝ) - 2 * k) φ) := by
  rw [hilbertDirac_even hm hφ hcs j k, two_mul_two_pi_pow_div_mul_prod]
  ring

/-- **[BDeS05, p. 7], `E^{(2k+1)}(0±)`, the term `±½∂^{2k+1}δ`**:
`½⟨∂^{2k+1}δ, φ⟩ⱼ = −2^{2k}Γ(m/2 + k + 1)/π^{m/2−k} ⟨U*_{−m−2k−1}, φ⟩ⱼ`. -/
theorem half_diracPow_odd_delta (hm : 0 < m) (j : Fin m) (k : ℕ) (φ : EuclideanPoint m → ℝ) :
    1 / 2 * (-(-1) ^ k * coordDeriv j (hessianTrace^[k] φ) 0) =
      -(2 ^ (2 * k) * Gamma ((m : ℝ) / 2 + k + 1) / π ^ ((m : ℝ) / 2 - k) *
        normalizedRadialUCoord m j (-(m : ℝ) - 2 * k - 1) φ) := by
  have h := uStarDeltaCoeff_mul hm k
  rw [normalizedRadialUCoord_exceptional]
  linear_combination (1 / 2 * ((-1) ^ k * coordDeriv j (hessianTrace^[k] φ) 0)) * h

/-- **[BDeS05, p. 7], `E^{(2k+1)}(0±)`, the term `½𝓗∂^{2k+1}`**:
`½⟨𝓗∂^{2k+1}, φ⟩ = 2^{2k}Γ((m + 1)/2 + k)/π^{(m−1)/2−k} ⟨T*_{−m−2k−1}, φ⟩`. -/
theorem half_hilbertDirac_odd (hm : 0 < m) (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
    (k : ℕ) :
    1 / 2 * ((-1) ^ k * ∑ j, 2 / (sphereMeasure (m + 1)).real univ *
        -normalizedRadialUCoord m j (-(m : ℝ)) (coordDeriv j (hessianTrace^[k] φ))) =
      2 ^ (2 * k) * Gamma (((m : ℝ) + 1) / 2 + k) / π ^ (((m : ℝ) - 1) / 2 - k) *
        normalizedRadialT m (-(m : ℝ) - 2 * k - 1) φ := by
  rw [hilbertDirac_odd hm hφ hcs k]
  have h := two_mul_two_pi_pow_div_mul_prod m k
  have hp : π ^ (((m : ℝ) + 1) / 2 - k) = π * π ^ (((m : ℝ) - 1) / 2 - k) := by
    rw [show ((m : ℝ) + 1) / 2 - k = 1 + (((m : ℝ) - 1) / 2 - k) by ring, Real.rpow_add pi_pos,
      Real.rpow_one]
  have e : 2 * (2 * π) ^ (k + 1) / (sphereMeasure (m + 1)).real univ *
      ∏ i ∈ Finset.range k, ((m : ℝ) + 2 * i + 1) = 2 * π * (2 * (2 * π) ^ k /
        (sphereMeasure (m + 1)).real univ * ∏ i ∈ Finset.range k, ((m : ℝ) + 2 * i + 1)) := by
    ring
  rw [e, h, hp]
  have hq : π ^ (((m : ℝ) - 1) / 2 - k) ≠ 0 := (Real.rpow_pos_of_pos pi_pos _).ne'
  field_simp

/-! ## [BDeS05, §3]: the square root of `−Δ` -/

/-- **[BDeS05, §3, p. 4]**: the square root of the negative Laplacian,
`(−Δ)^{1/2} = 2^{2β}Γ(m/2 + β)/π^{m/2−β} T*_{−m−2β}∗` at `β = 1/2`, is
`(4π/a_{m+1}) T*_{−m−1}∗ = −Γ((m + 1)/2)/π^{(m+1)/2} Fp 1/r^{m+1}∗`, on test functions. -/
theorem sqrt_neg_laplacian_kernel (φ : EuclideanPoint m → ℝ) :
    (2 : ℝ) ^ (2 * (1 / 2 : ℝ)) * Gamma ((m : ℝ) / 2 + 1 / 2) / π ^ ((m : ℝ) / 2 - 1 / 2) *
        normalizedRadialT m (-(m : ℝ) - 2 * (1 / 2)) φ =
      4 * π / (sphereMeasure (m + 1)).real univ * normalizedRadialT m (-(m : ℝ) - 1) φ ∧
    4 * π / (sphereMeasure (m + 1)).real univ * normalizedRadialT m (-(m : ℝ) - 1) φ =
      -(Gamma (((m : ℝ) + 1) / 2) / π ^ (((m : ℝ) + 1) / 2)) * radialFinitePart m (-(m : ℝ) - 1) φ := by
  have hc := two_div_sphereMeasure_succ m
  have ha : (sphereMeasure (m + 1)).real univ ≠ 0 := (sphereMeasure_real_univ_pos m.succ_pos).ne'
  have hp : π ^ (((m : ℝ) + 1) / 2) = π * π ^ ((m : ℝ) / 2 - 1 / 2) := by
    rw [show ((m : ℝ) + 1) / 2 = 1 + ((m : ℝ) / 2 - 1 / 2) by ring, Real.rpow_add pi_pos,
      Real.rpow_one]
  have hq : π ^ ((m : ℝ) / 2 - 1 / 2) ≠ 0 := (Real.rpow_pos_of_pos pi_pos _).ne'
  have h4 : 4 * π / (sphereMeasure (m + 1)).real univ = 2 * π * (2 / (sphereMeasure (m + 1)).real univ) := by
    ring
  refine ⟨?_, ?_⟩
  · rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one, h4, hc, hp,
      show (m : ℝ) / 2 + 1 / 2 = ((m : ℝ) + 1) / 2 by ring]
    field_simp
  · rw [normalizedRadialT_neg_sub_one, h4, hc]
    field_simp

/-! ## [BDeS05, §6]: Horváth's `N⃗_0` and `Λ` -/

/-- **[BDeS05, §6, p. 13]**: `N⃗_0 = Γ((m + 1)/2)/π^{(m+1)/2} x⃗/r^{m+1} = (2/a_{m+1}) x⃗/r^{m+1}`. -/
theorem horvathKernel_zero_const (m : ℕ) :
    Gamma (((m : ℝ) + 1) / 2) / π ^ (((m : ℝ) + 1) / 2) = 2 / (sphereMeasure (m + 1)).real univ :=
  (two_div_sphereMeasure_succ m).symm

/-- **[BDeS05, §6, p. 13]**: `Λ = ∇⃗∘N⃗_0 = −∇⃗∘(∇⃗R_1) = (−Δ)R_1 = R_{−1}`, and `Λ = 𝓗∂ = ∂𝓗 =
(4π/a_{m+1}) T*_{−m−1}`, `m ≥ 2`: with `R_1 = Γ((m − 1)/2)/(2π^{(m+1)/2}) T*_{1−m}`,
`R_{−1} = 2Γ((m + 1)/2)/π^{(m−1)/2} T*_{−m−1}` and
`N⃗_0 = Γ((m + 1)/2)/π^{(m+1)/2} U*_{−m}`, `⟨∇⃗∘N⃗, φ⟩ = −∑ⱼ⟨N⃗ⱼ, ∂ⱼφ⟩`. -/
theorem lambda_kernel (hm : 2 ≤ m) (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) :
    -(Gamma (((m : ℝ) - 1) / 2) / (2 * π ^ (((m : ℝ) + 1) / 2)) *
        normalizedRadialT m (1 - m) (hessianTrace φ)) =
      2 * Gamma (((m : ℝ) + 1) / 2) / π ^ (((m : ℝ) - 1) / 2) *
        normalizedRadialT m (-(m : ℝ) - 1) φ ∧
    -∑ j, Gamma (((m : ℝ) + 1) / 2) / π ^ (((m : ℝ) + 1) / 2) *
        normalizedRadialUCoord m j (-(m : ℝ)) (coordDeriv j φ) =
      2 * Gamma (((m : ℝ) + 1) / 2) / π ^ (((m : ℝ) - 1) / 2) *
        normalizedRadialT m (-(m : ℝ) - 1) φ ∧
    2 * Gamma (((m : ℝ) + 1) / 2) / π ^ (((m : ℝ) - 1) / 2) *
        normalizedRadialT m (-(m : ℝ) - 1) φ =
      4 * π / (sphereMeasure (m + 1)).real univ * normalizedRadialT m (-(m : ℝ) - 1) φ := by
  have hm0 : 0 < m := by omega
  have hp : π ^ (((m : ℝ) + 1) / 2) = π * π ^ (((m : ℝ) - 1) / 2) := by
    rw [show ((m : ℝ) + 1) / 2 = 1 + (((m : ℝ) - 1) / 2) by ring, Real.rpow_add pi_pos,
      Real.rpow_one]
  have hq : π ^ (((m : ℝ) - 1) / 2) ≠ 0 := (Real.rpow_pos_of_pos pi_pos _).ne'
  have hG : Gamma (((m : ℝ) + 1) / 2) = ((m : ℝ) - 1) / 2 * Gamma (((m : ℝ) - 1) / 2) := by
    rw [show ((m : ℝ) + 1) / 2 = ((m : ℝ) - 1) / 2 + 1 by ring, Real.Gamma_add_one]
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    intro h; linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [normalizedRadialT_hessianTrace hm0 hφ hcs, show (1 : ℝ) - m - 2 = -(m : ℝ) - 1 by ring,
      hG, hp]
    field_simp
    ring
  · rw [← Finset.mul_sum, sum_normalizedRadialUCoord_coordDeriv hφ hcs, hp]
    field_simp
  · rw [show 4 * π / (sphereMeasure (m + 1)).real univ =
      2 * π * (2 / (sphereMeasure (m + 1)).real univ) by ring, two_div_sphereMeasure_succ, hp]
    field_simp

/-! ## The tempered `tStar` and `uStar` of [BDeS04b] -/

/-- `∂ᵢ` on `testSchwartz`. -/
theorem lineDerivOp_testSchwartz (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (i : Fin m) :
    ∂_{EuclideanSpace.single i (1 : ℝ)} (testSchwartz hφ hcs) =
      testSchwartz (contDiff_coordDeriv hφ i) (hasCompactSupport_coordDeriv hcs i) := by
  ext x
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, testSchwartz_apply]
  have hd : DifferentiableAt ℝ φ (euclideanSpaceEquiv m x) :=
    (hφ.differentiable (by simp)).differentiableAt
  have : (⇑(testSchwartz hφ hcs)) =
      Complex.ofRealCLM ∘ φ ∘ (euclideanSpaceEquiv m) := rfl
  rw [this, fderiv_comp _ Complex.ofRealCLM.differentiableAt
      (hd.comp x (euclideanSpaceEquiv m).differentiableAt),
    fderiv_comp _ hd (euclideanSpaceEquiv m).differentiableAt]
  simp [coordDeriv, ContinuousLinearEquiv.fderiv, euclideanSpaceEquiv_single]

/-- `Δ` on `testSchwartz`. -/
theorem laplacian_testSchwartz (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) :
    Δ (testSchwartz hφ hcs) =
      testSchwartz (contDiff_hessianTrace hφ) (hasCompactSupport_hessianTrace hφ hcs) := by
  rw [SchwartzMap.laplacian_eq_sum (EuclideanSpace.basisFun (Fin m) ℝ)]
  ext x
  simp only [EuclideanSpace.basisFun_apply, lineDerivOp_testSchwartz, sum_apply,
    testSchwartz_apply, hessianTrace_eq_sum_coordDeriv hφ]
  push_cast
  rfl

theorem iterate_laplacian_testSchwartz (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (l : ℕ) :
    (fun ψ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ) => Δ ψ)^[l] (testSchwartz hφ hcs) =
      testSchwartz (contDiff_hessianTrace_iterate hφ l)
        (hasCompactSupport_hessianTrace_iterate hφ hcs l) := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply', ih, laplacian_testSchwartz]
    ext x
    simp only [testSchwartz_apply, Function.iterate_succ_apply']

/-- **`T*_s` is the tempered `tStar`** on real test functions, every real `s`. -/
theorem normalizedRadialT_eq_tStar (hm : 0 < m) (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
    (s : ℝ) :
    (normalizedRadialT m s φ : ℂ) = tStar (EuclideanSpace ℝ (Fin m)) s (testSchwartz hφ hcs) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  by_cases hs : ∃ l : ℕ, s = -(m : ℝ) - 2 * l
  · obtain ⟨l, rfl⟩ := hs
    have h := tStar_neg_finrank_sub_two_mul (V := EuclideanSpace ℝ (Fin m)) l (testSchwartz hφ hcs)
    simp only [finrank_euclideanSpace_fin] at h
    rw [show (((-(m : ℝ) - 2 * l : ℝ)) : ℂ) = -(m : ℂ) - 2 * l by push_cast; ring, h,
      iterate_laplacian_testSchwartz, testSchwartz_apply, map_zero,
      normalizedRadialT_exceptional, tStarDeltaCoeff]
    push_cast
    ring
  · push Not at hs
    rw [tStar_testSchwartz_eq_radialFinitePart hm hφ hcs hs, normalizedRadialT_of_ne hs,
      radialNormalizer_ofReal]
    simp only [finrank_euclideanSpace_fin]
    push_cast
    ring

/-- **`U*_s` is the tempered `uStar`** on real test functions, coordinate `j`, every real `s`. -/
theorem normalizedRadialUCoord_eq_uStar (hm : 0 < m) (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) (j : Fin m) (s : ℝ) :
    (normalizedRadialUCoord m j s φ : ℂ) =
      uStar (EuclideanSpace ℝ (Fin m)) (EuclideanSpace.single j 1) s (testSchwartz hφ hcs) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  by_cases hs : ∃ l : ℕ, s = -(m : ℝ) - 2 * l - 1
  · obtain ⟨l, rfl⟩ := hs
    have h := uStar_neg_finrank_sub_two_mul_sub_one (V := EuclideanSpace ℝ (Fin m)) l
      (EuclideanSpace.single j 1) (testSchwartz hφ hcs)
    simp only [finrank_euclideanSpace_fin] at h
    rw [show (((-(m : ℝ) - 2 * l - 1 : ℝ)) : ℂ) = -(m : ℂ) - 2 * l - 1 by push_cast; ring, h,
      lineDerivOp_testSchwartz, iterate_laplacian_testSchwartz, testSchwartz_apply, map_zero,
      normalizedRadialUCoord_exceptional, uStarDeltaCoeff, coordDeriv_hessianTrace_iterate hφ]
    push_cast
    ring
  · push Not at hs
    rw [uStar_testSchwartz_eq_radialFinitePartCoord hm hφ hcs j hs, normalizedRadialUCoord_of_ne j hs,
      show (s : ℂ) + 1 = ((s + 1 : ℝ) : ℂ) by push_cast; ring, radialNormalizer_ofReal]
    simp only [finrank_euclideanSpace_fin, show s + 1 + (m : ℝ) = s + m + 1 by ring]
    push_cast
    ring

end ClassicalAnalysis
