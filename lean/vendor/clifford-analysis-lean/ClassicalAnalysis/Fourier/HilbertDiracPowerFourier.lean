/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.NormalizedRadial.Fourier

/-!
# Fourier symbols of the powers `∂ᵖ` and `𝓗∂ᵖ`

On top of the tempered `T*_s`, `U*_s` of `ClassicalAnalysis/NormalizedRadial/Fourier.lean`
([BDeS04b]): the Fourier side of the powers of the Dirac and Hilbert–Dirac operators,
[BDeS05, Table 1 and p. 8], on an `m`-dimensional Euclidean space `V`, a vector-valued `U*` in a
direction `v`, `∂^{2k} = (−Δ)ᵏ`:

* `fourier_lineDerivOp_apply`, `fourier_neg_laplacian_iterate`,
  `fourier_lineDerivOp_neg_laplacian_iterate` — `𝓕[∂_e f] = 2πi⟨y, e⟩𝓕[f]`,
  `𝓕[(−Δ)ᵏf] = (2πr)^{2k}𝓕[f]` and `𝓕[∂_e(−Δ)ᵏf] = 2πi⟨y, e⟩(2πr)^{2k}𝓕[f]`, the rows `∂^{2k}` and
  `∂^{2k+1}`;
* `temperedConvolve_hilbertKernel_neg_laplacian_iterate`,
  `temperedConvolve_hilbertDirac_neg_laplacian_iterate` — `𝓗∂^{2k} ∗ f = 𝓗 ∗ (−Δ)ᵏf` has the
  symbol `iω(2πr)^{2k}`, `𝓗∂^{2k+1} ∗ f = 𝓗∂ ∗ (−Δ)ᵏf` the symbol `(2πr)^{2k+1}`;
* `exists_neg_laplacian_fourier`, `exists_neg_laplacian_iterate_fourier`,
  `hilbertKernel_neg_laplacian_iterate_fourier`, `hilbertDirac_neg_laplacian_iterate_fourier`,
  `neg_lineDerivOp_neg_laplacian_iterate_fourier_apply_zero` — the parts of
  `𝓕[E^{(p)}(0±)]` on a Schwartz `φ`: `⟨𝓗∂^{2k}, 𝓕φ⟩ = ⟨iω(2πρ)^{2k}, φ⟩`,
  `⟨𝓗∂^{2k+1}, 𝓕φ⟩ = ⟨(2πρ)^{2k+1}, φ⟩`, `⟨∂^{2k+1}δ, 𝓕φ⟩ = ⟨iω(2πρ)^{2k+1}, φ⟩`;
* `not_forall_temperedConvolve_hilbertDirac_printed` — the printed symbol `2√πr` of `𝓗∂` fails;
* `integral_eq_zero_of_odd` — an odd function integrates to `0`.

Clifford-free. See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter Topology Module
open scoped FourierTransform InnerProductSpace SchwartzMap LineDeriv Laplacian

namespace ClassicalAnalysis

/-- An odd function integrates to `0` against a negation-invariant measure. -/
theorem integral_eq_zero_of_odd {G : Type*} [MeasurableSpace G] [AddGroup G] [MeasurableNeg G]
    (μ : Measure G) [μ.IsNegInvariant] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : G → F) (hodd : ∀ y, h (-y) = -h y) : ∫ y, h y ∂μ = 0 := by
  have h1 := integral_neg_eq_self h μ
  simp only [hodd, integral_neg] at h1
  have h2 : (2 : ℝ) • ∫ y, h y ∂μ = 0 := by rw [two_smul]; nth_rw 1 [← h1]; exact neg_add_cancel _
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-! ## The symbols of `∂_e`, `(−Δ)ᵏ` and `∂_e(−Δ)ᵏ` -/

/-- **`𝓕[∂_e f] = 2πi⟨y, e⟩𝓕[f]`**. -/
theorem fourier_lineDerivOp_apply (φ : 𝓢(V, ℂ)) (e x : V) :
    𝓕 (∂_{e} φ) x = (2 * π * Complex.I * ⟪x, e⟫_ℝ) * 𝓕 φ x := by
  have hv : (fun x : V => ⟪x, e⟫_ℝ).HasTemperateGrowth := ((innerSL ℝ).flip e).hasTemperateGrowth
  rw [SchwartzMap.fourier_lineDerivOp_eq, smul_apply,
    SchwartzMap.smulLeftCLM_apply_apply hv, smul_eq_mul, Complex.real_smul]
  ring

/-- **`𝓕[(−Δ)ᵏf] = (2πr)^{2k}𝓕[f]`**. -/
theorem fourier_neg_laplacian_iterate (k : ℕ) (f : 𝓢(V, ℂ)) (y : V) :
    𝓕 ((fun g : 𝓢(V, ℂ) => -(Δ g))^[k] f) y = (((2 * π * ‖y‖) ^ (2 * k) : ℝ) : ℂ) * 𝓕 f y := by
  rw [iterate_neg_apply (R := ℝ) (f := fun g : 𝓢(V, ℂ) => Δ g)
      (fun c ψ => (LineDeriv.laplacianCLM ℝ V 𝓢(V, ℂ)).map_smul c ψ), ← Complex.coe_smul,
    FourierTransform.fourier_smul, smul_apply, fourier_iterate_laplacian, smul_eq_mul, ← mul_assoc]
  congr 1
  push_cast
  rw [← mul_pow, pow_mul]
  congr 1
  ring

/-- **`𝓕[∂_e(−Δ)ᵏf] = 2πi⟨y, e⟩(2πr)^{2k}𝓕[f]`**. -/
theorem fourier_lineDerivOp_neg_laplacian_iterate (k : ℕ) (f : 𝓢(V, ℂ)) (e y : V) :
    𝓕 (∂_{e} ((fun g : 𝓢(V, ℂ) => -(Δ g))^[k] f)) y =
      (2 * π * Complex.I * ⟪y, e⟫_ℝ) * ((((2 * π * ‖y‖) ^ (2 * k) : ℝ) : ℂ) * 𝓕 f y) := by
  rw [fourier_lineDerivOp_apply, fourier_neg_laplacian_iterate]

variable [Nontrivial V]

/-! ## The symbols of `𝓗∂^{2k}` and `𝓗∂^{2k+1}` -/

/-- **`𝓕[𝓗∂^{2k} ∗ f] = iω(2πr)^{2k}𝓕[f]`**, `𝓗∂^{2k} = 𝓗(−Δ)ᵏ`,
`𝓗 = −Γ((m + 1)/2)/π^{(m+1)/2} U*_{−m}`, in the direction `v`. -/
theorem temperedConvolve_hilbertKernel_neg_laplacian_iterate (v : V) (k : ℕ) (f : 𝓢(V, ℂ))
    (y : V) :
    temperedConvolve ((((-(Real.Gamma ((finrank ℝ V + 1) / 2) /
      π ^ (((finrank ℝ V : ℝ) + 1) / 2))) : ℝ) : ℂ) • uStar V v (-(finrank ℝ V : ℂ)))
        ((fun g : 𝓢(V, ℂ) => -(Δ g))^[k] f) y =
      𝓕⁻ (fun ξ => Complex.I * ((⟪ξ, v⟫_ℝ / ‖ξ‖ * (2 * π * ‖ξ‖) ^ (2 * k) : ℝ) : ℂ) * 𝓕 f ξ) y := by
  rw [temperedConvolve_uStar_neg_finrank]
  refine congrArg (fun g : V → ℂ => 𝓕⁻ g y) (funext fun ξ => ?_)
  rw [fourier_neg_laplacian_iterate]
  push_cast
  ring

/-- **`𝓕[𝓗∂^{2k+1} ∗ f] = (2πr)^{2k+1}𝓕[f]`**, `𝓗∂^{2k+1} = 𝓗∂(−Δ)ᵏ`,
`𝓗∂ = 2πΓ((m + 1)/2)/π^{(m+1)/2} T*_{−m−1}`. -/
theorem temperedConvolve_hilbertDirac_neg_laplacian_iterate (k : ℕ) (f : 𝓢(V, ℂ)) (y : V) :
    temperedConvolve ((((2 * π * Real.Gamma ((finrank ℝ V + 1) / 2) /
      π ^ (((finrank ℝ V : ℝ) + 1) / 2)) : ℝ) : ℂ) • tStar V (-(finrank ℝ V : ℂ) - 1))
        ((fun g : 𝓢(V, ℂ) => -(Δ g))^[k] f) y =
      𝓕⁻ (fun ξ => (((2 * π * ‖ξ‖) ^ (2 * k + 1) : ℝ) : ℂ) * 𝓕 f ξ) y := by
  rw [temperedConvolve_tStar_neg_finrank_sub_one]
  refine congrArg (fun g : V → ℂ => 𝓕⁻ g y) (funext fun ξ => ?_)
  rw [fourier_neg_laplacian_iterate]
  push_cast
  ring

/-- **[BDeS05, §5], p. 10, as printed**: `𝓕[𝓗∂ ∗ f] = 2√πr𝓕[f]` fails; the symbol is `2πr`
(`temperedConvolve_tStar_neg_finrank_sub_one`). -/
theorem not_forall_temperedConvolve_hilbertDirac_printed :
    ¬ ∀ (f : 𝓢(V, ℂ)) (y : V),
      temperedConvolve ((((2 * π * Real.Gamma ((finrank ℝ V + 1) / 2) /
        π ^ (((finrank ℝ V : ℝ) + 1) / 2)) : ℝ) : ℂ) • tStar V (-(finrank ℝ V : ℂ) - 1)) f y =
        𝓕⁻ (fun ξ => ((2 * Real.sqrt π * ‖ξ‖ : ℝ) : ℂ) * 𝓕 f ξ) y := by
  intro h
  obtain ⟨c, hc⟩ := exists_norm_eq V (by norm_num : (0 : ℝ) ≤ 1)
  have h1 := h (𝓕⁻ (bumpSchwartz V c)) 0
  rw [temperedConvolve_tStar_neg_finrank_sub_one, FourierTransform.fourier_fourierInv_eq] at h1
  simp only [Real.fourierInv_eq', inner_zero_right, mul_zero, zero_mul, Complex.ofReal_zero,
    Complex.exp_zero, one_smul, bumpSchwartz_apply] at h1
  have hI : ∀ a : ℝ, ∫ ξ : V, ((a * ‖ξ‖ : ℝ) : ℂ) * ((halfUnitBump c ξ : ℝ) : ℂ) =
      ((a * ∫ ξ : V, ‖ξ‖ * halfUnitBump c ξ : ℝ) : ℂ) := fun a => by
    rw [← integral_const_mul, ← integral_complex_ofReal]
    congr 1
    funext ξ
    push_cast
    ring
  rw [hI, hI, Complex.ofReal_inj] at h1
  have hpos : 0 < ∫ ξ : V, ‖ξ‖ * halfUnitBump c ξ := by
    refine Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := c)
      (continuous_norm.mul (halfUnitBump c).continuous) (halfUnitBump c).hasCompactSupport.mul_left
      (fun ξ => mul_nonneg (norm_nonneg _) (halfUnitBump c).nonneg) ?_
    rw [hc, one_mul, (halfUnitBump c).one_of_mem_closedBall (Metric.mem_closedBall_self
      (by norm_num [halfUnitBump]))]
    exact one_ne_zero
  have h2 := mul_right_cancel₀ hpos.ne' h1
  have h3 : Real.sqrt π < π := by
    rw [Real.sqrt_lt' pi_pos]
    nlinarith [Real.two_le_pi]
  linarith

/-! ## The parts of `𝓕[E^{(p)}(0±)]` -/

omit [Nontrivial V] in
/-- `−Δ𝓕φ = 𝓕[(2π|ξ|)²φ]` on Schwartz functions. -/
theorem exists_neg_laplacian_fourier (φ : 𝓢(V, ℂ)) :
    ∃ χ : 𝓢(V, ℂ), (∀ y, χ y = (((2 * π * ‖y‖) ^ 2 : ℝ) : ℂ) * φ y) ∧ -(Δ (𝓕 φ)) = 𝓕 χ := by
  set b := stdOrthonormalBasis ℝ V
  have hj : ∀ i, ∃ ψ : 𝓢(V, ℂ), (∀ y, ψ y = (-(2 * π * Complex.I) * ⟪y, b i⟫_ℝ) ^ 2 * φ y) ∧
      ∀ x, ((fun ψ : 𝓢(V, ℂ) => ∂_{b i} ψ)^[2] (𝓕 φ)) x = 𝓕 (⇑ψ) x := fun i =>
    exists_iterate_lineDerivOp_fourier (b i) 2 φ
  choose ψ hψ1 hψ2 using hj
  refine ⟨-∑ i, ψ i, fun y => ?_, ?_⟩
  · have hs := b.sum_sq_inner_right y
    rw [show (∑ i, ⟪b i, y⟫_ℝ ^ 2) = ∑ i, ⟪y, b i⟫_ℝ ^ 2 from
      Finset.sum_congr rfl fun i _ => by rw [real_inner_comm]] at hs
    simp only [neg_apply, sum_apply, hψ1, ← Finset.sum_mul]
    have : ∑ i, (-(2 * π * Complex.I) * (⟪y, b i⟫_ℝ : ℂ)) ^ 2 =
        -(4 * π ^ 2 : ℂ) * ((∑ i, ⟪y, b i⟫_ℝ ^ 2 : ℝ) : ℂ) := by
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [this, hs]
    push_cast
    ring
  · ext x
    rw [SchwartzMap.laplacian_eq_sum b]
    simp only [neg_apply, sum_apply]
    have e : (𝓕 (-∑ i, ψ i) : 𝓢(V, ℂ)) = -∑ i, 𝓕 (ψ i) := by
      simp only [← SchwartzMap.fourierTransformCLM_apply ℂ, map_neg, map_sum]
    rw [e]
    simp only [neg_apply, sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have := hψ2 i x
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id] at this
    rw [this, SchwartzMap.fourier_coe]

omit [Nontrivial V] in
/-- `(−Δ)ᵏ𝓕φ = 𝓕[(2π|ξ|)^{2k}φ]`. -/
theorem exists_neg_laplacian_iterate_fourier (k : ℕ) (φ : 𝓢(V, ℂ)) :
    ∃ χ : 𝓢(V, ℂ), (∀ y, χ y = (((2 * π * ‖y‖) ^ (2 * k) : ℝ) : ℂ) * φ y) ∧
      (fun g : 𝓢(V, ℂ) => -(Δ g))^[k] (𝓕 φ) = 𝓕 χ := by
  induction k with
  | zero => exact ⟨φ, fun y => by simp, rfl⟩
  | succ k ih =>
    obtain ⟨χ, h1, h2⟩ := ih
    obtain ⟨χ', h1', h2'⟩ := exists_neg_laplacian_fourier χ
    refine ⟨χ', fun y => ?_, ?_⟩
    · rw [h1', h1]; push_cast; ring
    · rw [Function.iterate_succ_apply', h2, h2']

/-- **`⟨𝓗∂^{2k}, 𝓕φ⟩ = ⟨iω(2πρ)^{2k}, φ⟩`**, in the direction `v`: `𝓗∂^{2k} = 𝓗(−Δ)ᵏ`,
`𝓗 = −Γ((m + 1)/2)/π^{(m+1)/2} U*_{−m}`. -/
theorem hilbertKernel_neg_laplacian_iterate_fourier (v : V) (k : ℕ) (φ : 𝓢(V, ℂ)) :
    ((-(Real.Gamma ((finrank ℝ V + 1) / 2) / π ^ (((finrank ℝ V : ℝ) + 1) / 2)) : ℝ) : ℂ) *
        uStar V v (-(finrank ℝ V : ℂ)) ((fun g : 𝓢(V, ℂ) => -(Δ g))^[k] (𝓕 φ)) =
      Complex.I * ∫ ξ, ((⟪ξ, v⟫_ℝ / ‖ξ‖ * (2 * π * ‖ξ‖) ^ (2 * k) : ℝ) : ℂ) * φ ξ := by
  obtain ⟨χ, h1, h2⟩ := exists_neg_laplacian_iterate_fourier k φ
  have hd : (0 : ℝ) < finrank ℝ V := by exact_mod_cast finrank_pos
  have hU : uStar V v (-(finrank ℝ V : ℂ)) (𝓕 χ) = -Complex.I * uStar V v ((0 : ℝ) : ℂ) χ := by
    have h := congrArg (fun T : 𝓢'(V, ℂ) => T χ) (fourier_uStar v (-(finrank ℝ V : ℂ)))
    rw [show -(-(finrank ℝ V : ℂ)) - finrank ℝ V = ((0 : ℝ) : ℂ) by push_cast; ring] at h
    exact h
  rw [h2, hU, uStar_apply_of_lt v (by simpa using hd),
    show ((0 : ℝ) : ℂ) + 1 = ((1 : ℝ) : ℂ) by push_cast; ring, radialNormalizer_ofReal,
    radialDirFunctional_apply v (by simpa using hd), ← integral_const_mul, ← integral_const_mul,
    ← integral_const_mul, ← integral_const_mul Complex.I]
  congr 1
  funext ξ
  rw [h1, Complex.ofReal_zero, Complex.cpow_zero,
    show (1 + (finrank ℝ V : ℝ)) / 2 = ((finrank ℝ V : ℝ) + 1) / 2 by ring]
  have hG : Real.Gamma (((finrank ℝ V : ℝ) + 1) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hp : π ^ (((finrank ℝ V : ℝ) + 1) / 2) ≠ 0 := (Real.rpow_pos_of_pos pi_pos _).ne'
  generalize Real.Gamma (((finrank ℝ V : ℝ) + 1) / 2) = G at hG ⊢
  generalize π ^ (((finrank ℝ V : ℝ) + 1) / 2) = P at hp ⊢
  have hG' : (G : ℂ) ≠ 0 := by exact_mod_cast hG
  have hp' : (P : ℂ) ≠ 0 := by exact_mod_cast hp
  push_cast
  field_simp

/-- **`⟨𝓗∂^{2k+1}, 𝓕φ⟩ = ⟨(2πρ)^{2k+1}, φ⟩`**: `𝓗∂^{2k+1} = 𝓗∂(−Δ)ᵏ`,
`𝓗∂ = 2πΓ((m + 1)/2)/π^{(m+1)/2} T*_{−m−1}`. -/
theorem hilbertDirac_neg_laplacian_iterate_fourier (k : ℕ) (φ : 𝓢(V, ℂ)) :
    ((2 * π * Real.Gamma ((finrank ℝ V + 1) / 2) / π ^ (((finrank ℝ V : ℝ) + 1) / 2) : ℝ) : ℂ) *
        tStar V (-(finrank ℝ V : ℂ) - 1) ((fun g : 𝓢(V, ℂ) => -(Δ g))^[k] (𝓕 φ)) =
      ∫ ξ, (((2 * π * ‖ξ‖) ^ (2 * k + 1) : ℝ) : ℂ) * φ ξ := by
  obtain ⟨χ, h1, h2⟩ := exists_neg_laplacian_iterate_fourier k φ
  have hd : (0 : ℝ) < finrank ℝ V := by exact_mod_cast finrank_pos
  have hT : tStar V (-(finrank ℝ V : ℂ) - 1) (𝓕 χ) = tStar V ((1 : ℝ) : ℂ) χ := by
    have h := congrArg (fun T : 𝓢'(V, ℂ) => T χ) (fourier_tStar (V := V) (-(finrank ℝ V : ℂ) - 1))
    rw [show -(-(finrank ℝ V : ℂ) - 1) - finrank ℝ V = ((1 : ℝ) : ℂ) by push_cast; ring] at h
    exact h
  rw [h2, hT, tStar_apply_of_lt (by simp only [Complex.ofReal_re]; linarith),
    radialNormalizer_ofReal, radialPowerFunctional_apply (by simp only [Complex.ofReal_re]; linarith),
    ← integral_const_mul, ← integral_const_mul]
  congr 1
  funext ξ
  rw [h1, show (1 + (finrank ℝ V : ℝ)) / 2 = ((finrank ℝ V : ℝ) + 1) / 2 by ring,
    Complex.ofReal_one, Complex.cpow_one]
  have hG : Real.Gamma (((finrank ℝ V : ℝ) + 1) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hp : π ^ (((finrank ℝ V : ℝ) + 1) / 2) ≠ 0 := (Real.rpow_pos_of_pos pi_pos _).ne'
  generalize Real.Gamma (((finrank ℝ V : ℝ) + 1) / 2) = G at hG ⊢
  generalize π ^ (((finrank ℝ V : ℝ) + 1) / 2) = P at hp ⊢
  have hG' : (G : ℂ) ≠ 0 := by exact_mod_cast hG
  have hp' : (P : ℂ) ≠ 0 := by exact_mod_cast hp
  push_cast
  field_simp
  ring

omit [Nontrivial V] in
/-- **`⟨∂^{2k+1}δ, 𝓕φ⟩ = ⟨iω(2πρ)^{2k+1}, φ⟩`**, in the direction `e`:
`⟨∂^{2k+1}δ, ψ⟩_e = −∂_e(−Δ)ᵏψ(0)`. -/
theorem neg_lineDerivOp_neg_laplacian_iterate_fourier_apply_zero (k : ℕ) (φ : 𝓢(V, ℂ)) (e : V) :
    -(∂_{e} ((fun g : 𝓢(V, ℂ) => -(Δ g))^[k] (𝓕 φ))) 0 =
      Complex.I * ∫ ξ, ((⟪ξ, e⟫_ℝ / ‖ξ‖ * (2 * π * ‖ξ‖) ^ (2 * k + 1) : ℝ) : ℂ) * φ ξ := by
  obtain ⟨χ, h1, h2⟩ := exists_neg_laplacian_iterate_fourier k φ
  rw [h2, neg_lineDerivOp_fourier_apply_zero, ← integral_const_mul]
  congr 1
  funext ξ
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp [h1]
  have hn : (‖ξ‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 hξ).ne'
  rw [h1]
  push_cast
  field_simp
  ring

end ClassicalAnalysis
