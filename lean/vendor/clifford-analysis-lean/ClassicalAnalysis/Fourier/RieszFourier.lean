/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# The Fourier transform of `|x|^{−a}`

Towards [DDG23, Theorem 4.4] for even `n` (plan item 6), which rests on the Fourier transforms of
the powers `x^{−k}` of the paravector. mathlib's Fourier multipliers need symbols of temperate
growth, so the transform of the homogeneous function `|x|^{−a}` is computed directly, on a
finite-dimensional real inner product space `V` of dimension `d`, with mathlib's normalization
`𝓕 φ(ξ) = ∫ e^{−2πi⟨x, ξ⟩} φ(x) dx`:

* `rpow_neg_eq_integral_gaussian` — **Gaussian subordination**,
  `r^{−a} = π^{a/2}/Γ(a/2) ∫₀^∞ t^{a/2−1} e^{−πtr²} dt`;
* `integral_rpow_mul_exp_neg_div`, `integrableOn_rpow_mul_exp_neg_div` —
  `∫₀^∞ t^{c−1} e^{−β/t} dt = β^c Γ(−c)`, `c < 0`, the Gamma integral after `t ↦ 1/t`;
* `integral_gaussian_mul_fourier`, `integral_gaussian_smul_fourier` — the Gaussian against a Fourier
  transform, `∫ e^{−πt|x|²} 𝓕φ = t^{−d/2} ∫ e^{−π|ξ|²/t} φ`;
* `integrable_norm_rpow_neg_mul`, `integrable_norm_rpow_neg_smul` — `|x|^{−α} g` is integrable for
  `0 ≤ α < d` and `g` integrable and bounded;
* `integral_norm_rpow_neg_smul_fourier` — **Riesz's formula**, `|x|^{−a}` as a tempered
  distribution has Fourier transform `π^{a − d/2} Γ((d − a)/2)/Γ(a/2) |ξ|^{a−d}`, `0 < a < d`:
  `∫ |x|^{−a} 𝓕φ = c ∫ |ξ|^{a−d} φ` for every Schwartz `φ`, by subordination and Fubini twice;
* `inner_smul_fourier_eq`, `hasFDerivAt_gaussian_div`, `integral_inner_gaussian_smul_fourier`,
  `integral_inner_norm_rpow_neg_smul_fourier` — **with a linear weight**, `1 < a < d + 1`:
  `⟨x, m⟩ |x|^{−a}` has Fourier transform `−i π^{a − d/2 − 1} Γ((d + 2 − a)/2)/Γ(a/2) ⟨ξ, m⟩ |ξ|^{a−d−2}`,
  through `⟨x, m⟩ 𝓕φ = (2πi)⁻¹ 𝓕[∂_m φ]` and an integration by parts against the Gaussian; at
  `a = 2` these are the components of `x̄/|x|²`, the power `x^{−1}` of [DDG23, Theorem 4.4];
* `integral_inner_norm_rpow_neg_smul_fourierInv`, `integral_fourierMultiplier_inner_norm_sq_inv` —
  the inverse transform with the same weight, and so **the Fueter–Sce–Qian map on `x^{−1}`**
  [DDG23, (3.1)–(3.3), Theorem 4.4, `ℓ = −1`], coordinatewise and for every `d = n + 1 ≥ 2`, even `n`
  included: `F⁻¹[(2π|ξ|)^{n−1} F[⟨x, m⟩/|x|²]] = λₙ ⟨x, m⟩/|x|^{n+1}`, `λₙ = 2^{n−1} Γ((n+1)/2)²`, as
  tempered distributions, i.e. `τₙ[x^{−1}] = λₙ x̄/|x|^{n+1} = P^{(−1)}` without the source's factor
  `(−1)^{(1−n)/2} sgn(−x₀)^{n−1}`;
* `exists_cutoff_family`, `integral_mul_fderiv_eq_neg_of_le_rpow` — **integration by parts against a
  weight singular at `0`**: `∫ f ∂_v φ = −∫ (∂_v f) φ` for `f` differentiable off `0` with
  `|f| ≤ C|x|^{−α}`, `|∂_v f| ≤ C|x|^{−α−1}`, `α + 1 < d`, through cut-offs `1 − b((N+1)x)` and
  dominated convergence;
* `innerNormSqInvDeriv`, `contDiffOn_innerNormSqInvDeriv`, `innerNormSqInvDeriv_smul`,
  `exists_norm_innerNormSqInvDeriv_le`, `integral_innerNormSqInvDeriv_mul` — the derivatives
  `∂_e^j w` of `w = ⟨x, m⟩/|x|²`, smooth off `0`, homogeneous of degree `−1 − j`, bounded by
  `C|x|^{−1−j}`, and equal to `(−1)^j ∂_e^j w` as distributions for `j + 1 < d`;
  `iterate_lineDerivOp_fourier_apply`, `exists_iterate_lineDerivOp_fourier`, `pow_mul_fourierInv_apply`
  — `∂_e^j 𝓕φ = 𝓕[(−2πi⟨·, e⟩)^j φ]` and `(2πi⟨ξ, e⟩)^j 𝓕⁻φ = (−1)^j 𝓕⁻[∂_e^j φ]`;
  `integral_fourierMultiplier_innerNormSqInvDeriv_distrib` — **the Fueter–Sce–Qian map on `x^{−k}`, every `k`**,
  with `∂_e^{k−1} w` the distributional derivative; `integral_fourierMultiplier_innerNormSqInvDeriv` —
  **the same as functions**
  [DDG23, Theorem 4.4, `ℓ = −k`], coordinatewise for `1 ≤ k ≤ n`, every `n`: `∂_e^{k−1} w` has Fourier
  transform `(2πi⟨ξ, e⟩)^{k−1} K` and `F⁻¹[(2π|ξ|)^{n−1} (2πi⟨ξ, e⟩)^{k−1} K] = λₙ ∂_e^{k−1}(⟨x, m⟩/|x|^{n+1})`
  as distributions; with `e` the real axis, `τₙ[x^{−k}] = P^{(−k)}`;
* `innerNormRpowDeriv`, `exists_norm_innerNormRpowDeriv_le`, `integral_mul_fderiv_eq_neg_of_eq_zero_near`,
  `integral_innerNormRpowDeriv_mul_of_eq_zero_near`, `integral_fourierMultiplier_innerNormSqInvDeriv_of_eq_zero_near`
  — **off the origin it is the function `P^{(−k)}`**: against test functions vanishing near `0`,
  `F⁻¹[(2π|ξ|)^{n−1} F[∂₀^{k−1} w]] = λₙ ∂₀^{k−1}(⟨x, m⟩/|x|^{n+1})` pointwise, through the derivatives of
  `⟨x, m⟩ |x|^{−s}`, homogeneous of degree `1 − s − j`.

Clifford-free; an upstream candidate. Classical. See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter

namespace ClassicalAnalysis

/-- **Gaussian subordination**: `r^{−a} = π^{a/2}/Γ(a/2) ∫₀^∞ t^{a/2−1} e^{−π t r²} dt`, `r, a > 0`. -/
theorem rpow_neg_eq_integral_gaussian {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    r ^ (-a) = π ^ (a / 2) / Gamma (a / 2) *
      ∫ t in Ioi (0 : ℝ), t ^ (a / 2 - 1) * exp (-(π * r ^ 2) * t) := by
  have hb : 0 < π * r ^ 2 := by positivity
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := a / 2 - 1) (b := π * r ^ 2) one_pos
    (by linarith) hb
  simp only [Real.rpow_one, div_one, sub_add_cancel, mul_one] at h
  rw [h]
  have hG : 0 < Gamma (a / 2) := Gamma_pos_of_pos (by positivity)
  rw [Real.mul_rpow pi_pos.le (by positivity), ← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]
  field_simp
  have hπ : π ^ (a / 2) * π ^ (-(a / 2)) = 1 := by rw [← Real.rpow_add pi_pos]; simp
  rw [show (-(a * ((2 : ℕ) : ℝ) / 2)) = -a by push_cast; ring]
  linear_combination (-(r ^ (-a))) * hπ

/-- `∫₀^∞ t^{c−1} e^{−β/t} dt = β^c Γ(−c)`, `β > 0`, `c < 0`: the Gamma integral after `t ↦ 1/t`. -/
theorem integral_rpow_mul_exp_neg_div {c β : ℝ} (hc : c < 0) (hβ : 0 < β) :
    ∫ t in Ioi (0 : ℝ), t ^ (c - 1) * exp (-β / t) = β ^ c * Gamma (-c) := by
  have h := integral_comp_rpow_Ioi (fun u : ℝ => u ^ (c - 1) * exp (-β / u)) (p := -1)
    (by norm_num)
  have h2 := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := -c - 1) (b := β) one_pos
    (by linarith) hβ
  simp only [Real.rpow_one, div_one, sub_add_cancel, mul_one] at h2
  rw [← h, neg_neg] at *
  rw [← h2]
  refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) => ?_
  simp only [smul_eq_mul, abs_neg, abs_one, one_mul]
  rw [← Real.rpow_mul hx.le, Real.rpow_neg_one, div_inv_eq_mul, mul_comm (-β) x, ← mul_assoc,
    ← Real.rpow_add hx]
  congr 2
  ring

open scoped SchwartzMap FourierTransform InnerProductSpace
open Complex in
/-- **The Gaussian against a Fourier transform**: `∫ e^{−πt|x|²} 𝓕φ(x) dx = t^{−d/2} ∫ e^{−π|ξ|²/t} φ(ξ) dξ`,
`t > 0`, `d = dim V`, by the self-adjointness of `𝓕` and the Fourier transform of the Gaussian. -/
theorem integral_gaussian_mul_fourier {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {t : ℝ} (ht : 0 < t)
    (φ : 𝓢(V, ℂ)) :
    ∫ x, cexp (-(π * t : ℂ) * ‖x‖ ^ 2) * 𝓕 (⇑φ) x =
      (t : ℂ) ^ (-(Module.finrank ℝ V / 2 : ℂ)) * ∫ ξ, cexp (-(π / t : ℂ) * ‖ξ‖ ^ 2) * φ ξ := by
  have hb : 0 < (π * t : ℂ).re := by simp; positivity
  have J : Integrable (fun x : V => cexp (-(π * t : ℂ) * ‖x‖ ^ 2)) := by
    simpa using GaussianFourier.integrable_cexp_neg_mul_sq_norm_add hb 0 (0 : V)
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ V)
    Real.continuous_fourierChar continuous_inner J (φ.integrable (μ := volume))
  simp only [smul_eq_mul] at h
  have e1 : ∀ g : V → ℂ, VectorFourier.fourierIntegral 𝐞 volume (innerₗ V) g = 𝓕 g := fun g => rfl
  have e2 : (innerₗ V).flip = innerₗ V := by
    ext x y; simp
  rw [e2, e1, e1] at h
  rw [← h]
  simp_rw [fourier_gaussian_innerProductSpace hb]
  rw [← integral_const_mul]
  congr 1
  funext ξ
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_pos.ne'
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  rw [show (π : ℂ) / (π * t) = (t : ℂ)⁻¹ by field_simp]
  rw [Complex.inv_cpow _ _ (by simp [Complex.arg_ofReal_of_nonneg ht.le, pi_pos.ne]),
    ← Complex.cpow_neg]
  rw [show -(π : ℂ) ^ 2 * ‖ξ‖ ^ 2 / (π * t) = -(π / t) * ‖ξ‖ ^ 2 by field_simp]
  ring

open Complex in
/-- `‖x‖^{−α} g(x)` is integrable for `0 ≤ α < dim V` and `g` integrable, bounded and
a.e.-strongly measurable. -/
theorem integrable_norm_rpow_neg_mul {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {α : ℝ} (hα0 : 0 ≤ α)
    (hαd : α < Module.finrank ℝ V) {g : V → ℂ} (hg : Integrable g) {C : ℝ}
    (hC : ∀ x, ‖g x‖ ≤ C) :
    Integrable (fun x => ((‖x‖ ^ (-α) : ℝ) : ℂ) * g x) := by
  have hd : 1 ≤ Module.finrank ℝ V := by
    have : (0 : ℝ) < Module.finrank ℝ V := lt_of_le_of_lt hα0 hαd
    exact_mod_cast this
  have hmeas : AEStronglyMeasurable (fun x => ((‖x‖ ^ (-α) : ℝ) : ℂ) * g x) volume :=
    ((continuous_ofReal.measurable.comp ((continuous_norm.measurable).pow_const _)).aestronglyMeasurable).mul
      hg.aestronglyMeasurable
  have hball : IntegrableOn (fun x => ((‖x‖ ^ (-α) : ℝ) : ℂ) * g x) (Metric.ball 0 1) :=
    integrableOn_ball_of_norm_le_rpow (μ := volume) hd hαd (C := C)
      (Eventually.of_forall fun x => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_comm]
        exact mul_le_mul_of_nonneg_right (hC x) (by positivity)) hmeas
  have hout : IntegrableOn (fun x => ((‖x‖ ^ (-α) : ℝ) : ℂ) * g x) (Metric.ball 0 1)ᶜ := by
    refine (hg.norm.integrableOn).mono' hmeas.restrict ?_
    refine (ae_restrict_iff' measurableSet_ball.compl).2 (Eventually.of_forall fun x hx => ?_)
    have hx1 : 1 ≤ ‖x‖ := by simpa [Metric.mem_ball, dist_zero_right] using hx
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have : ‖x‖ ^ (-α) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
    calc ‖x‖ ^ (-α) * ‖g x‖ ≤ 1 * ‖g x‖ := mul_le_mul_of_nonneg_right this (norm_nonneg _)
      _ = ‖g x‖ := one_mul _
  simpa using hball.union hout

/-- `t ↦ t^{c−1} e^{−β/t}` is integrable on `(0, ∞)`, `c < 0`, `β > 0`. -/
theorem integrableOn_rpow_mul_exp_neg_div {c β : ℝ} (hc : c < 0) (hβ : 0 < β) :
    IntegrableOn (fun t : ℝ => t ^ (c - 1) * exp (-β / t)) (Ioi 0) := by
  refine (integrableOn_Ioi_comp_rpow_iff (fun t : ℝ => t ^ (c - 1) * exp (-β / t))
    (p := -1) (by norm_num)).1 ?_
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := -c - 1) (b := β) (by linarith)
    one_pos hβ
  refine h.congr_fun (fun x (hx : 0 < x) => ?_) measurableSet_Ioi
  simp only [smul_eq_mul, abs_neg, abs_one, one_mul, Real.rpow_one]
  rw [← Real.rpow_mul hx.le, Real.rpow_neg_one, div_inv_eq_mul, mul_comm (-β) x, ← mul_assoc,
    ← Real.rpow_add hx]
  congr 2
  ring

/-- `‖x‖^{−α} • g(x)` is integrable for `0 ≤ α < dim V` and `g` integrable, bounded and
a.e.-strongly measurable. -/
theorem integrable_norm_rpow_neg_smul {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {α : ℝ} (hα0 : 0 ≤ α)
    (hαd : α < Module.finrank ℝ V) {g : V → ℂ} (hg : Integrable g) {C : ℝ}
    (hC : ∀ x, ‖g x‖ ≤ C) :
    Integrable (fun x => ‖x‖ ^ (-α) • g x) := by
  simpa only [Complex.real_smul] using integrable_norm_rpow_neg_mul hα0 hαd hg hC

open Complex in
/-- The Gaussian pairing in real-weighted form: `∫ e^{−πt|x|²} • 𝓕φ(x) = t^{−d/2} • ∫ e^{−π|ξ|²/t} • φ(ξ)`. -/
theorem integral_gaussian_smul_fourier {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {t : ℝ} (ht : 0 < t)
    (φ : 𝓢(V, ℂ)) :
    ∫ x, rexp (-(π * ‖x‖ ^ 2) * t) • 𝓕 (⇑φ) x =
      t ^ (-(Module.finrank ℝ V / 2 : ℝ)) • ∫ ξ, rexp (-(π * ‖ξ‖ ^ 2) / t) • φ ξ := by
  have h := integral_gaussian_mul_fourier ht φ
  simp only [Complex.real_smul]
  have e1 : ∀ x : V, ((rexp (-(π * ‖x‖ ^ 2) * t) : ℝ) : ℂ) = cexp (-(π * t : ℂ) * ‖x‖ ^ 2) := by
    intro x; rw [Complex.ofReal_exp]; push_cast; ring_nf
  have e2 : ∀ x : V, ((rexp (-(π * ‖x‖ ^ 2) / t) : ℝ) : ℂ) = cexp (-(π / t : ℂ) * ‖x‖ ^ 2) := by
    intro x; rw [Complex.ofReal_exp]; push_cast; ring_nf
  have e3 : ((t ^ (-(Module.finrank ℝ V / 2 : ℝ)) : ℝ) : ℂ) =
      (t : ℂ) ^ (-(Module.finrank ℝ V / 2 : ℂ)) := by
    rw [Complex.ofReal_cpow ht.le]; push_cast; ring_nf
  simp_rw [e1, e2, e3]
  exact h

open Complex in
/-- **Riesz's formula** for the Fourier transform of `|x|^{−a}`, as tempered distributions:
`∫ |x|^{−a} 𝓕φ(x) dx = c ∫ |ξ|^{a−d} φ(ξ) dξ`, `c = π^{a − d/2} Γ((d − a)/2)/Γ(a/2)`, for
`0 < a < d = dim V` and every Schwartz `φ`, by Gaussian subordination and Fubini. -/
theorem integral_norm_rpow_neg_smul_fourier {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {a : ℝ}
    (ha : 0 < a) (had : a < Module.finrank ℝ V) (φ : 𝓢(V, ℂ)) :
    ∫ x, ‖x‖ ^ (-a) • 𝓕 (⇑φ) x =
      (π ^ (a - Module.finrank ℝ V / 2) * Real.Gamma ((Module.finrank ℝ V - a) / 2) /
        Real.Gamma (a / 2)) • ∫ ξ, ‖ξ‖ ^ (a - Module.finrank ℝ V) • φ ξ := by
  set d : ℝ := (Module.finrank ℝ V : ℝ) with hd
  have hd1 : 1 ≤ Module.finrank ℝ V := by
    have : (0 : ℝ) < Module.finrank ℝ V := ha.trans had
    exact_mod_cast this
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hae : ∀ᵐ x : V, x ≠ 0 := by
    rw [ae_iff]; simp
  set Fs : 𝓢(V, ℂ) := 𝓕 φ with hFs'
  set F : V → ℂ := 𝓕 (⇑φ) with hF
  have hFs : F = ⇑Fs := by rw [hF, hFs', SchwartzMap.fourier_coe]
  have hFc : Continuous F := by rw [hFs]; exact Fs.continuous
  have hFi : Integrable F := by rw [hFs]; exact Fs.integrable
  have hFb : ∀ x, ‖F x‖ ≤ SchwartzMap.seminorm ℝ 0 0 Fs := fun x => by
    rw [hFs]; exact Fs.norm_le_seminorm ℝ x
  have hφb : ∀ x, ‖φ x‖ ≤ SchwartzMap.seminorm ℝ 0 0 φ := fun x => φ.norm_le_seminorm ℝ x
  have hG1 : 0 < Real.Gamma (a / 2) := Real.Gamma_pos_of_pos (by positivity)
  set C₁ : ℝ := π ^ (a / 2) / Real.Gamma (a / 2) with hC₁
  have hC₁0 : 0 < C₁ := by positivity
  -- the first Fubini
  set f₁ : V × ℝ → ℂ := fun p => (C₁ * (p.2 ^ (a / 2 - 1) * rexp (-(π * ‖p.1‖ ^ 2) * p.2))) • F p.1
    with hf₁
  have hK₁ : ∀ x : V, x ≠ 0 → IntegrableOn (fun t : ℝ => t ^ (a / 2 - 1) * rexp (-(π * ‖x‖ ^ 2) * t))
      (Ioi 0) := fun x hx => by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := a / 2 - 1) (b := π * ‖x‖ ^ 2)
      (by linarith) one_pos (by have := norm_pos_iff.2 hx; positivity)
    simpa only [Real.rpow_one, mul_comm (π * ‖x‖ ^ 2)] using h
  have hsub : ∀ x : V, x ≠ 0 → ‖x‖ ^ (-a) =
      C₁ * ∫ t in Ioi (0 : ℝ), t ^ (a / 2 - 1) * rexp (-(π * ‖x‖ ^ 2) * t) := fun x hx =>
    rpow_neg_eq_integral_gaussian ha (norm_pos_iff.2 hx)
  have hf₁m : Measurable f₁ := by
    have h1 : Measurable fun p : V × ℝ =>
        C₁ * (p.2 ^ (a / 2 - 1) * rexp (-(π * ‖p.1‖ ^ 2) * p.2)) := by
      refine measurable_const.mul ((measurable_snd.pow_const _).mul ?_)
      exact Real.continuous_exp.measurable.comp ((by fun_prop : Continuous fun p : V × ℝ =>
        -(π * ‖p.1‖ ^ 2) * p.2).measurable)
    have h2 : Measurable fun p : V × ℝ => F p.1 := hFc.measurable.comp measurable_fst
    exact h1.smul h2
  have hnorm₁ : ∀ x : V, x ≠ 0 → ∫ t in Ioi (0 : ℝ), ‖f₁ (x, t)‖ = ‖x‖ ^ (-a) * ‖F x‖ := by
    intro x hx
    rw [hsub x hx]
    have : ∀ t ∈ Ioi (0 : ℝ), ‖f₁ (x, t)‖ =
        (C₁ * (t ^ (a / 2 - 1) * rexp (-(π * ‖x‖ ^ 2) * t))) * ‖F x‖ := fun t (ht : 0 < t) => by
      rw [hf₁, norm_smul, Real.norm_of_nonneg (by positivity)]
    rw [setIntegral_congr_fun measurableSet_Ioi this, integral_mul_const, integral_const_mul]
  have hint₁ : Integrable f₁ (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
    rw [integrable_prod_iff hf₁m.aestronglyMeasurable]
    refine ⟨?_, ?_⟩
    · filter_upwards [hae] with x hx
      exact ((hK₁ x hx).const_mul C₁).smul_const (F x)
    · have h := (integrable_norm_rpow_neg_smul ha.le had hFi hFb).norm
      refine h.congr ?_
      filter_upwards [hae] with x hx
      rw [hnorm₁ x hx, norm_smul, Real.norm_of_nonneg (by positivity)]
  -- the second Fubini
  set c : ℝ := (a - d) / 2 with hc
  have hc0 : c < 0 := by rw [hc]; linarith
  set C₂ : ℝ := C₁ * (π ^ c * Real.Gamma (-c)) with hC₂
  set f₂ : ℝ × V → ℂ := fun p => (C₁ * (p.1 ^ (c - 1) * rexp (-(π * ‖p.2‖ ^ 2) / p.1))) • φ p.2
    with hf₂
  have hval₂ : ∀ ξ : V, ξ ≠ 0 → ∫ t in Ioi (0 : ℝ), C₁ * (t ^ (c - 1) * rexp (-(π * ‖ξ‖ ^ 2) / t)) =
      C₂ * ‖ξ‖ ^ (a - d) := fun ξ hξ => by
    have hn := norm_pos_iff.2 hξ
    rw [integral_const_mul, integral_rpow_mul_exp_neg_div hc0 (by positivity),
      Real.mul_rpow pi_pos.le (by positivity), ← Real.rpow_natCast ‖ξ‖ 2, ← Real.rpow_mul hn.le, hC₂]
    rw [show ((2 : ℕ) : ℝ) * c = a - d by rw [hc]; push_cast; ring]
    ring
  have hf₂m : Measurable f₂ := by
    have h1 : Measurable fun p : ℝ × V => C₁ * (p.1 ^ (c - 1) * rexp (-(π * ‖p.2‖ ^ 2) / p.1)) := by
      refine measurable_const.mul ((measurable_fst.pow_const _).mul ?_)
      refine Real.continuous_exp.measurable.comp (Measurable.div ?_ measurable_fst)
      exact (by fun_prop : Continuous fun p : ℝ × V => -(π * ‖p.2‖ ^ 2)).measurable
    have h2 : Measurable fun p : ℝ × V => φ p.2 := φ.continuous.measurable.comp measurable_snd
    exact h1.smul h2
  have hint₂ : Integrable f₂ ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    rw [integrable_prod_iff' hf₂m.aestronglyMeasurable]
    refine ⟨?_, ?_⟩
    · filter_upwards [hae] with ξ hξ
      have hβ : 0 < π * ‖ξ‖ ^ 2 := by have := norm_pos_iff.2 hξ; positivity
      have hI : IntegrableOn (fun t : ℝ => t ^ (c - 1) * rexp (-(π * ‖ξ‖ ^ 2) / t)) (Ioi 0) :=
        integrableOn_rpow_mul_exp_neg_div (β := π * ‖ξ‖ ^ 2) hc0 hβ
      have hI' : Integrable (fun t : ℝ => (C₁ * (t ^ (c - 1) * rexp (-(π * ‖ξ‖ ^ 2) / t))) • φ ξ)
          (volume.restrict (Ioi 0)) := (hI.const_mul C₁).smul_const (φ ξ)
      exact hI'
    · have h := ((integrable_norm_rpow_neg_smul (α := d - a) (by linarith) (by linarith)
        (φ.integrable (μ := volume)) hφb).norm).const_mul C₂
      refine h.congr ?_
      filter_upwards [hae] with ξ hξ
      have : ∀ t ∈ Ioi (0 : ℝ), ‖f₂ (t, ξ)‖ =
          (C₁ * (t ^ (c - 1) * rexp (-(π * ‖ξ‖ ^ 2) / t))) * ‖φ ξ‖ := fun t (ht : 0 < t) => by
        rw [hf₂, norm_smul, Real.norm_of_nonneg (by positivity)]
      rw [setIntegral_congr_fun measurableSet_Ioi this, integral_mul_const, hval₂ ξ hξ, norm_smul,
        Real.norm_of_nonneg (by positivity), show -(d - a) = a - d by ring]
      ring
  -- the chain
  have hA : ∫ x, ‖x‖ ^ (-a) • F x = ∫ x, ∫ t in Ioi (0 : ℝ), f₁ (x, t) := by
    refine integral_congr_ae ?_
    filter_upwards [hae] with x hx
    simp only [hf₁]
    rw [integral_smul_const, integral_const_mul, ← hsub x hx]
  have hC : ∀ t ∈ Ioi (0 : ℝ), ∫ x, f₁ (x, t) = ∫ ξ, f₂ (t, ξ) := fun t (ht : 0 < t) => by
    have e : ∀ x, f₁ (x, t) = (C₁ * t ^ (a / 2 - 1)) • (rexp (-(π * ‖x‖ ^ 2) * t) • F x) := by
      intro x; simp only [hf₁, smul_smul]; ring_nf
    have e' : ∀ ξ, f₂ (t, ξ) = (C₁ * t ^ (a / 2 - 1) * t ^ (-(d / 2))) •
        (rexp (-(π * ‖ξ‖ ^ 2) / t) • φ ξ) := by
      intro ξ
      simp only [hf₂, smul_smul]
      congr 1
      rw [mul_assoc C₁, ← Real.rpow_add ht, hc]
      ring_nf
    simp_rw [e, e', integral_smul]
    rw [integral_gaussian_smul_fourier ht φ, smul_smul]
  have hD : ∫ ξ, ∫ t in Ioi (0 : ℝ), f₂ (t, ξ) = C₂ • ∫ ξ, ‖ξ‖ ^ (a - d) • φ ξ := by
    rw [← integral_smul]
    refine integral_congr_ae ?_
    filter_upwards [hae] with ξ hξ
    simp only [hf₂]
    rw [integral_smul_const, hval₂ ξ hξ, smul_smul]
  rw [hA, integral_integral_swap hint₁, setIntegral_congr_fun measurableSet_Ioi hC,
    integral_integral_swap hint₂, hD]
  congr 1
  rw [hC₂, hC₁, hc]
  have hπ : π ^ (a / 2) * π ^ ((a - d) / 2) = π ^ (a - d / 2) := by
    rw [← Real.rpow_add pi_pos]; ring_nf
  rw [show -((a - d) / 2) = (d - a) / 2 by ring, ← hπ]
  field_simp

/-! ## The linear weight `⟨x, m⟩ |x|^{−a}` -/

open LineDeriv

section LinearWeight

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- `⟨x, m⟩ 𝓕φ(x) = (2πi)⁻¹ 𝓕[∂_m φ](x)`. -/
theorem inner_smul_fourier_eq (φ : 𝓢(V, ℂ)) (m x : V) :
    (⟪x, m⟫_ℝ : ℝ) • 𝓕 (⇑φ) x = (2 * π * Complex.I)⁻¹ • 𝓕 (⇑(∂_{m} φ : 𝓢(V, ℂ))) x := by
  have h := congrArg (fun f : 𝓢(V, ℂ) => f x) (SchwartzMap.fourier_lineDerivOp_eq φ m)
  have hg : (fun y : V => ⟪y, m⟫_ℝ).HasTemperateGrowth := ((innerSL ℝ).flip m).hasTemperateGrowth
  simp only [smul_apply, SchwartzMap.smulLeftCLM_apply hg] at h
  have e : ∀ ψ : 𝓢(V, ℂ), 𝓕 (⇑ψ) x = (𝓕 ψ) x := fun ψ => by rw [SchwartzMap.fourier_coe]
  rw [e, e, h, smul_smul, inv_mul_cancel₀ (by simp [pi_ne_zero]), one_smul]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The derivative of the Gaussian `e^{−π|ξ|²/t}`: `ξ ↦ e^{−π|ξ|²/t} (−2π/t) ⟨ξ, ·⟩`. -/
theorem hasFDerivAt_gaussian_div (t : ℝ) (ξ : V) :
    HasFDerivAt (fun ξ : V => rexp (-(π * ‖ξ‖ ^ 2) / t))
      (rexp (-(π * ‖ξ‖ ^ 2) / t) • ((-(2 * π) / t) • innerSL ℝ ξ)) ξ := by
  have h1 := ((hasFDerivAt_id ξ).norm_sq.const_mul (-π / t)).exp
  have e : (fun ξ : V => rexp (-(π * ‖ξ‖ ^ 2) / t)) = fun ξ => rexp (-π / t * ‖id ξ‖ ^ 2) := by
    funext ξ; congr 1; simp only [id]; ring
  rw [e]
  convert h1 using 1
  ext m
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, id_eq,
    ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.id_apply]
  ring_nf

open Complex in
/-- **The linear Gaussian against a Fourier transform**: for `t > 0`,
`∫ ⟨x, m⟩ e^{−πt|x|²} 𝓕φ(x) dx = −i t^{−d/2−1} ∫ ⟨ξ, m⟩ e^{−π|ξ|²/t} φ(ξ) dξ`, by
`⟨x, m⟩ 𝓕φ = (2πi)⁻¹ 𝓕[∂_m φ]` and an integration by parts against the Gaussian. -/
theorem integral_inner_gaussian_smul_fourier {t : ℝ} (ht : 0 < t) (φ : 𝓢(V, ℂ)) (m : V) :
    ∫ x, (⟪x, m⟫_ℝ * rexp (-(π * ‖x‖ ^ 2) * t)) • 𝓕 (⇑φ) x =
      (-I * ((t ^ (-(Module.finrank ℝ V / 2 : ℝ) - 1) : ℝ) : ℂ)) *
        ∫ ξ, (⟪ξ, m⟫_ℝ * rexp (-(π * ‖ξ‖ ^ 2) / t)) • φ ξ := by
  set g : V → ℝ := fun ξ => rexp (-(π * ‖ξ‖ ^ 2) / t) with hg
  set ψ : 𝓢(V, ℂ) := ∂_{m} φ with hψ
  have h1 : ∀ x, (⟪x, m⟫_ℝ * rexp (-(π * ‖x‖ ^ 2) * t)) • 𝓕 (⇑φ) x =
      (2 * π * I)⁻¹ • (rexp (-(π * ‖x‖ ^ 2) * t) • 𝓕 (⇑ψ) x) := fun x => by
    rw [mul_comm, ← smul_smul, inner_smul_fourier_eq, smul_comm]
  simp_rw [h1]
  rw [integral_smul, integral_gaussian_smul_fourier ht ψ]
  -- integration by parts against the Gaussian
  have hψx : ∀ ξ, ψ ξ = fderiv ℝ (⇑φ) ξ m := fun ξ => SchwartzMap.lineDerivOp_apply_eq_fderiv m φ ξ
  have hgd : ∀ ξ, fderiv ℝ g ξ m = rexp (-(π * ‖ξ‖ ^ 2) / t) * ((-(2 * π) / t) * ⟪ξ, m⟫_ℝ) :=
    fun ξ => by
      rw [(hasFDerivAt_gaussian_div t ξ).fderiv]
      simp [smul_eq_mul]
  have hg1 : ∀ ξ, ‖g ξ‖ ≤ 1 := fun ξ => by
    rw [hg, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    have : 0 ≤ π * ‖ξ‖ ^ 2 := by positivity
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) ht.le
  have hgc : Continuous g := by rw [hg]; fun_prop
  have hibp := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ := volume) (f := g)
    (g := ⇑φ) (v := m) ?_ ?_ ?_ (fun ξ _ => (hasFDerivAt_gaussian_div t ξ).differentiableAt)
    (fun ξ _ => φ.differentiableAt)
  rotate_left
  · -- `g′ φ` is integrable
    have hfun : (fun ξ => fderiv ℝ g ξ m • φ ξ) =
        fun ξ => (rexp (-(π * ‖ξ‖ ^ 2) / t) * ((-(2 * π) / t) * ⟪ξ, m⟫_ℝ)) • φ ξ :=
      funext fun ξ => by rw [hgd]
    refine ((φ.integrable_pow_mul volume 1).const_mul (2 * π / t * ‖m‖)).mono' ?_ ?_
    · rw [hfun]
      exact (Continuous.smul (show Continuous fun ξ : V =>
        rexp (-(π * ‖ξ‖ ^ 2) / t) * ((-(2 * π) / t) * ⟪ξ, m⟫_ℝ) by fun_prop)
        φ.continuous).aestronglyMeasurable
    · refine Eventually.of_forall fun ξ => ?_
      rw [norm_smul, hgd, Real.norm_eq_abs, abs_mul, abs_mul, pow_one]
      have h3 : |rexp (-(π * ‖ξ‖ ^ 2) / t)| ≤ 1 := by simpa [hg] using hg1 ξ
      have h4 : |⟪ξ, m⟫_ℝ| ≤ ‖ξ‖ * ‖m‖ := abs_real_inner_le_norm ξ m
      have h5 : |-(2 * π) / t| = 2 * π / t := by
        rw [abs_div, abs_neg, abs_of_pos ht, abs_of_pos (by positivity)]
      rw [h5]
      calc |rexp (-(π * ‖ξ‖ ^ 2) / t)| * (2 * π / t * |⟪ξ, m⟫_ℝ|) * ‖φ ξ‖
          ≤ 1 * (2 * π / t * (‖ξ‖ * ‖m‖)) * ‖φ ξ‖ := by gcongr
        _ = 2 * π / t * ‖m‖ * (‖ξ‖ * ‖φ ξ‖) := by ring
  · -- `g φ′` is integrable
    refine ψ.integrable.norm.mono' ((hgc.smul ?_).aestronglyMeasurable) ?_
    · simp_rw [← hψx]; exact ψ.continuous
    · refine Eventually.of_forall fun ξ => ?_
      rw [norm_smul, ← hψx]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hg1 ξ))
  · -- `g φ` is integrable
    refine φ.integrable.norm.mono' ((hgc.smul φ.continuous).aestronglyMeasurable) ?_
    refine Eventually.of_forall fun ξ => ?_
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hg1 ξ)
  have hI : ∫ ξ, rexp (-(π * ‖ξ‖ ^ 2) / t) • ψ ξ =
      (2 * π / t) • ∫ ξ, (⟪ξ, m⟫_ℝ * rexp (-(π * ‖ξ‖ ^ 2) / t)) • φ ξ := by
    have e1 : (∫ ξ, rexp (-(π * ‖ξ‖ ^ 2) / t) • ψ ξ) = ∫ ξ, g ξ • fderiv ℝ (⇑φ) ξ m := by
      simp_rw [hψx]
      rfl
    have e2 : ∀ ξ, fderiv ℝ g ξ m • φ ξ =
        (-(2 * π / t)) • ((⟪ξ, m⟫_ℝ * rexp (-(π * ‖ξ‖ ^ 2) / t)) • φ ξ) := fun ξ => by
      rw [hgd, smul_smul]; congr 1; ring
    rw [e1, hibp]
    simp_rw [e2]
    rw [integral_smul, neg_smul, neg_neg]
  rw [hI]
  generalize (∫ ξ, (⟪ξ, m⟫_ℝ * rexp (-(π * ‖ξ‖ ^ 2) / t)) • φ ξ) = J
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  have hpow : t ^ (-(Module.finrank ℝ V / 2 : ℝ) - 1) = t ^ (-(Module.finrank ℝ V / 2 : ℝ)) / t := by
    rw [Real.rpow_sub_one ht.ne']
  simp only [Complex.real_smul, smul_eq_mul, hpow]
  push_cast
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

open Complex in
/-- **Riesz's formula with a linear weight**: for `1 < a < d + 1`, `⟨x, m⟩ |x|^{−a}` has Fourier
transform `−i π^{a − d/2 − 1} Γ((d + 2 − a)/2)/Γ(a/2) ⟨ξ, m⟩ |ξ|^{a − d − 2}` as a tempered
distribution: `∫ ⟨x, m⟩ |x|^{−a} 𝓕φ = c ∫ ⟨ξ, m⟩ |ξ|^{a−d−2} φ` for every Schwartz `φ`. -/
theorem integral_inner_norm_rpow_neg_smul_fourier {a : ℝ} (ha : 1 < a)
    (had : a < Module.finrank ℝ V + 1) (φ : 𝓢(V, ℂ)) (m : V) :
    ∫ x, (⟪x, m⟫_ℝ * ‖x‖ ^ (-a)) • 𝓕 (⇑φ) x =
      (-I * ((π ^ (a - Module.finrank ℝ V / 2 - 1) * Real.Gamma ((Module.finrank ℝ V + 2 - a) / 2) /
        Real.Gamma (a / 2) : ℝ) : ℂ)) *
        ∫ ξ, (⟪ξ, m⟫_ℝ * ‖ξ‖ ^ (a - Module.finrank ℝ V - 2)) • φ ξ := by
  set d : ℝ := (Module.finrank ℝ V : ℝ) with hd
  have ha0 : 0 < a := by linarith
  have hd1 : 1 ≤ Module.finrank ℝ V := by
    have : (0 : ℝ) < Module.finrank ℝ V := by linarith
    exact_mod_cast this
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hae : ∀ᵐ x : V, x ≠ 0 := by
    rw [ae_iff]; simp
  set Fs : 𝓢(V, ℂ) := 𝓕 φ with hFs'
  set F : V → ℂ := 𝓕 (⇑φ) with hF
  have hFs : F = ⇑Fs := by rw [hF, hFs', SchwartzMap.fourier_coe]
  have hFc : Continuous F := by rw [hFs]; exact Fs.continuous
  have hFi : Integrable F := by rw [hFs]; exact Fs.integrable
  have hFb : ∀ x, ‖F x‖ ≤ SchwartzMap.seminorm ℝ 0 0 Fs := fun x => by
    rw [hFs]; exact Fs.norm_le_seminorm ℝ x
  have hφb : ∀ x, ‖φ x‖ ≤ SchwartzMap.seminorm ℝ 0 0 φ := fun x => φ.norm_le_seminorm ℝ x
  have hG1 : 0 < Real.Gamma (a / 2) := Real.Gamma_pos_of_pos (by positivity)
  set C₁ : ℝ := π ^ (a / 2) / Real.Gamma (a / 2) with hC₁
  have hC₁0 : 0 < C₁ := by positivity
  have hinner : ∀ x : V, |⟪x, m⟫_ℝ| ≤ ‖m‖ * ‖x‖ := fun x => by
    rw [mul_comm]; exact abs_real_inner_le_norm x m
  -- `‖x‖ ‖x‖^{−a} = ‖x‖^{1−a}`
  have hpow1 : ∀ x : V, x ≠ 0 → ‖x‖ * ‖x‖ ^ (-a) = ‖x‖ ^ (-(a - 1)) := fun x hx => by
    have hn := norm_pos_iff.2 hx
    rw [show -(a - 1) = 1 + -a by ring, Real.rpow_add hn, Real.rpow_one]
  -- the first Fubini
  set f₁ : V × ℝ → ℂ := fun p =>
    (C₁ * (p.2 ^ (a / 2 - 1) * rexp (-(π * ‖p.1‖ ^ 2) * p.2))) • (⟪p.1, m⟫_ℝ • F p.1) with hf₁
  have hK₁ : ∀ x : V, x ≠ 0 → IntegrableOn (fun t : ℝ => t ^ (a / 2 - 1) * rexp (-(π * ‖x‖ ^ 2) * t))
      (Ioi 0) := fun x hx => by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := a / 2 - 1) (b := π * ‖x‖ ^ 2)
      (by linarith) one_pos (by have := norm_pos_iff.2 hx; positivity)
    simpa only [Real.rpow_one, mul_comm (π * ‖x‖ ^ 2)] using h
  have hsub : ∀ x : V, x ≠ 0 → ‖x‖ ^ (-a) =
      C₁ * ∫ t in Ioi (0 : ℝ), t ^ (a / 2 - 1) * rexp (-(π * ‖x‖ ^ 2) * t) := fun x hx =>
    rpow_neg_eq_integral_gaussian ha0 (norm_pos_iff.2 hx)
  have hf₁m : Measurable f₁ := by
    have h1 : Measurable fun p : V × ℝ =>
        C₁ * (p.2 ^ (a / 2 - 1) * rexp (-(π * ‖p.1‖ ^ 2) * p.2)) := by
      refine measurable_const.mul ((measurable_snd.pow_const _).mul ?_)
      exact Real.continuous_exp.measurable.comp ((by fun_prop : Continuous fun p : V × ℝ =>
        -(π * ‖p.1‖ ^ 2) * p.2).measurable)
    have h2 : Measurable fun p : V × ℝ => ⟪p.1, m⟫_ℝ • F p.1 :=
      ((by fun_prop : Continuous fun p : V × ℝ => ⟪p.1, m⟫_ℝ).smul
        (hFc.comp continuous_fst)).measurable
    exact h1.smul h2
  have hnorm₁ : ∀ x : V, x ≠ 0 →
      ∫ t in Ioi (0 : ℝ), ‖f₁ (x, t)‖ = ‖x‖ ^ (-a) * ‖⟪x, m⟫_ℝ • F x‖ := by
    intro x hx
    rw [hsub x hx]
    have : ∀ t ∈ Ioi (0 : ℝ), ‖f₁ (x, t)‖ =
        (C₁ * (t ^ (a / 2 - 1) * rexp (-(π * ‖x‖ ^ 2) * t))) * ‖⟪x, m⟫_ℝ • F x‖ :=
      fun t (ht : 0 < t) => by rw [hf₁, norm_smul _ (⟪x, m⟫_ℝ • F x), Real.norm_of_nonneg (by positivity)]
    rw [setIntegral_congr_fun measurableSet_Ioi this, integral_mul_const, integral_const_mul]
  have hint₁ : Integrable f₁ (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
    rw [integrable_prod_iff hf₁m.aestronglyMeasurable]
    refine ⟨?_, ?_⟩
    · filter_upwards [hae] with x hx
      exact ((hK₁ x hx).const_mul C₁).smul_const (⟪x, m⟫_ℝ • F x)
    · have h := ((integrable_norm_rpow_neg_smul (α := a - 1) (by linarith) (by linarith) hFi
        hFb).norm).const_mul ‖m‖
      refine h.mono' ?_ ?_
      · have hm : Measurable fun x : V => ‖x‖ ^ (-a) * ‖⟪x, m⟫_ℝ • F x‖ :=
          (measurable_norm.pow_const _).mul ((by fun_prop : Continuous fun x : V => ⟪x, m⟫_ℝ).smul
            hFc).norm.measurable
        refine hm.aestronglyMeasurable.congr ?_
        filter_upwards [hae] with x hx
        exact (hnorm₁ x hx).symm
      · filter_upwards [hae] with x hx
        rw [hnorm₁ x hx, Real.norm_of_nonneg (by positivity), norm_smul, norm_smul,
          Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), ← mul_assoc, mul_comm (‖x‖ ^ (-a)),
          ← hpow1 x hx]
        calc |⟪x, m⟫_ℝ| * ‖x‖ ^ (-a) * ‖F x‖ ≤ (‖m‖ * ‖x‖) * ‖x‖ ^ (-a) * ‖F x‖ := by
              gcongr; exact hinner x
          _ = ‖m‖ * (‖x‖ * ‖x‖ ^ (-a) * ‖F x‖) := by ring
  -- the second Fubini
  set c : ℝ := (a - d - 2) / 2 with hc
  have hc0 : c < 0 := by rw [hc]; linarith
  set C₂ : ℝ := C₁ * (π ^ c * Real.Gamma (-c)) with hC₂
  have hC₂0 : 0 < C₂ := by
    have : 0 < Real.Gamma (-c) := Real.Gamma_pos_of_pos (by linarith)
    positivity
  set f₂ : ℝ × V → ℂ := fun p =>
    (C₁ * (p.1 ^ (c - 1) * rexp (-(π * ‖p.2‖ ^ 2) / p.1))) • (⟪p.2, m⟫_ℝ • φ p.2) with hf₂
  have hval₂ : ∀ ξ : V, ξ ≠ 0 → ∫ t in Ioi (0 : ℝ), C₁ * (t ^ (c - 1) * rexp (-(π * ‖ξ‖ ^ 2) / t)) =
      C₂ * ‖ξ‖ ^ (a - d - 2) := fun ξ hξ => by
    have hn := norm_pos_iff.2 hξ
    rw [integral_const_mul, integral_rpow_mul_exp_neg_div hc0 (by positivity),
      Real.mul_rpow pi_pos.le (by positivity), ← Real.rpow_natCast ‖ξ‖ 2, ← Real.rpow_mul hn.le, hC₂]
    rw [show ((2 : ℕ) : ℝ) * c = a - d - 2 by rw [hc]; push_cast; ring]
    ring
  have hpow2 : ∀ ξ : V, ξ ≠ 0 → ‖ξ‖ * ‖ξ‖ ^ (a - d - 2) = ‖ξ‖ ^ (-(d + 1 - a)) := fun ξ hξ => by
    have hn := norm_pos_iff.2 hξ
    rw [show -(d + 1 - a) = 1 + (a - d - 2) by ring, Real.rpow_add hn, Real.rpow_one]
  have hf₂m : Measurable f₂ := by
    have h1 : Measurable fun p : ℝ × V => C₁ * (p.1 ^ (c - 1) * rexp (-(π * ‖p.2‖ ^ 2) / p.1)) := by
      refine measurable_const.mul ((measurable_fst.pow_const _).mul ?_)
      refine Real.continuous_exp.measurable.comp (Measurable.div ?_ measurable_fst)
      exact (by fun_prop : Continuous fun p : ℝ × V => -(π * ‖p.2‖ ^ 2)).measurable
    have h2 : Measurable fun p : ℝ × V => ⟪p.2, m⟫_ℝ • φ p.2 :=
      ((by fun_prop : Continuous fun p : ℝ × V => ⟪p.2, m⟫_ℝ).smul
        (φ.continuous.comp continuous_snd)).measurable
    exact h1.smul h2
  have hnorm₂ : ∀ ξ : V, ξ ≠ 0 →
      ∫ t in Ioi (0 : ℝ), ‖f₂ (t, ξ)‖ = C₂ * ‖ξ‖ ^ (a - d - 2) * ‖⟪ξ, m⟫_ℝ • φ ξ‖ := by
    intro ξ hξ
    have : ∀ t ∈ Ioi (0 : ℝ), ‖f₂ (t, ξ)‖ =
        (C₁ * (t ^ (c - 1) * rexp (-(π * ‖ξ‖ ^ 2) / t))) * ‖⟪ξ, m⟫_ℝ • φ ξ‖ :=
      fun t (ht : 0 < t) => by rw [hf₂, norm_smul _ (⟪ξ, m⟫_ℝ • φ ξ), Real.norm_of_nonneg (by positivity)]
    rw [setIntegral_congr_fun measurableSet_Ioi this, integral_mul_const, hval₂ ξ hξ]
  have hint₂ : Integrable f₂ ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    rw [integrable_prod_iff' hf₂m.aestronglyMeasurable]
    refine ⟨?_, ?_⟩
    · filter_upwards [hae] with ξ hξ
      have hβ : 0 < π * ‖ξ‖ ^ 2 := by have := norm_pos_iff.2 hξ; positivity
      have hI : IntegrableOn (fun t : ℝ => t ^ (c - 1) * rexp (-(π * ‖ξ‖ ^ 2) / t)) (Ioi 0) :=
        integrableOn_rpow_mul_exp_neg_div (β := π * ‖ξ‖ ^ 2) hc0 hβ
      have hI' : Integrable (fun t : ℝ => (C₁ * (t ^ (c - 1) * rexp (-(π * ‖ξ‖ ^ 2) / t))) •
          (⟪ξ, m⟫_ℝ • φ ξ)) (volume.restrict (Ioi 0)) := (hI.const_mul C₁).smul_const _
      exact hI'
    · have h := ((integrable_norm_rpow_neg_smul (α := d + 1 - a) (by linarith) (by linarith)
        (φ.integrable (μ := volume)) hφb).norm).const_mul (C₂ * ‖m‖)
      refine h.mono' ?_ ?_
      · have hm : Measurable fun ξ : V => C₂ * ‖ξ‖ ^ (a - d - 2) * ‖⟪ξ, m⟫_ℝ • φ ξ‖ :=
          (measurable_const.mul (measurable_norm.pow_const _)).mul
            ((by fun_prop : Continuous fun ξ : V => ⟪ξ, m⟫_ℝ).smul φ.continuous).norm.measurable
        refine hm.aestronglyMeasurable.congr ?_
        filter_upwards [hae] with ξ hξ
        exact (hnorm₂ ξ hξ).symm
      · filter_upwards [hae] with ξ hξ
        rw [hnorm₂ ξ hξ, Real.norm_of_nonneg (by positivity), norm_smul, norm_smul,
          Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), ← hpow2 ξ hξ]
        calc C₂ * ‖ξ‖ ^ (a - d - 2) * (|⟪ξ, m⟫_ℝ| * ‖φ ξ‖)
            ≤ C₂ * ‖ξ‖ ^ (a - d - 2) * ((‖m‖ * ‖ξ‖) * ‖φ ξ‖) := by gcongr; exact hinner ξ
          _ = C₂ * ‖m‖ * (‖ξ‖ * ‖ξ‖ ^ (a - d - 2) * ‖φ ξ‖) := by ring
  -- the chain
  have hA : ∫ x, (⟪x, m⟫_ℝ * ‖x‖ ^ (-a)) • F x = ∫ x, ∫ t in Ioi (0 : ℝ), f₁ (x, t) := by
    refine integral_congr_ae ?_
    filter_upwards [hae] with x hx
    simp only [hf₁]
    rw [integral_smul_const, integral_const_mul, ← hsub x hx, smul_smul, mul_comm]
  have hC : ∀ t ∈ Ioi (0 : ℝ), ∫ x, f₁ (x, t) = -I * ∫ ξ, f₂ (t, ξ) := fun t (ht : 0 < t) => by
    have e : ∀ x, f₁ (x, t) = (C₁ * t ^ (a / 2 - 1)) •
        ((⟪x, m⟫_ℝ * rexp (-(π * ‖x‖ ^ 2) * t)) • F x) := by
      intro x; simp only [hf₁, smul_smul]; ring_nf
    have e' : ∀ ξ, f₂ (t, ξ) = (C₁ * t ^ (a / 2 - 1) * t ^ (-(d / 2) - 1)) •
        ((⟪ξ, m⟫_ℝ * rexp (-(π * ‖ξ‖ ^ 2) / t)) • φ ξ) := by
      intro ξ
      simp only [hf₂, smul_smul]
      congr 1
      have hp : t ^ (c - 1) = t ^ (a / 2 - 1) * t ^ (-(d / 2) - 1) := by
        rw [← Real.rpow_add ht, hc]; ring_nf
      rw [hp]
      ring
    simp_rw [e, e', integral_smul]
    rw [integral_inner_gaussian_smul_fourier ht φ m]
    generalize (∫ ξ, (⟪ξ, m⟫_ℝ * rexp (-(π * ‖ξ‖ ^ 2) / t)) • φ ξ) = J
    simp only [Complex.real_smul]
    push_cast
    ring
  have hD : ∫ ξ, ∫ t in Ioi (0 : ℝ), f₂ (t, ξ) =
      C₂ • ∫ ξ, (⟪ξ, m⟫_ℝ * ‖ξ‖ ^ (a - d - 2)) • φ ξ := by
    rw [← integral_smul]
    refine integral_congr_ae ?_
    filter_upwards [hae] with ξ hξ
    simp only [hf₂]
    rw [integral_smul_const, hval₂ ξ hξ, smul_smul, smul_smul]
    congr 1
    ring
  rw [hA, integral_integral_swap hint₁, setIntegral_congr_fun measurableSet_Ioi hC,
    integral_const_mul, integral_integral_swap hint₂, hD, Complex.real_smul, ← mul_assoc]
  congr 2
  rw [hC₂, hC₁, hc]
  have hπ : π ^ (a / 2) * π ^ ((a - d - 2) / 2) = π ^ (a - d / 2 - 1) := by
    rw [← Real.rpow_add pi_pos]; ring_nf
  rw [show -((a - d - 2) / 2) = (d + 2 - a) / 2 by ring, ← hπ]
  push_cast
  field_simp

open Complex in
/-- **The inverse transform with a linear weight**: for `1 < a < d + 1`,
`∫ ⟨ξ, m⟩ |ξ|^{−a} 𝓕⁻φ = i π^{a − d/2 − 1} Γ((d + 2 − a)/2)/Γ(a/2) ∫ ⟨x, m⟩ |x|^{a−d−2} φ`, from
`𝓕⁻φ(ξ) = 𝓕φ(−ξ)` and the oddness of the weight. -/
theorem integral_inner_norm_rpow_neg_smul_fourierInv {a : ℝ} (ha : 1 < a)
    (had : a < Module.finrank ℝ V + 1) (φ : 𝓢(V, ℂ)) (m : V) :
    ∫ ξ, (⟪ξ, m⟫_ℝ * ‖ξ‖ ^ (-a)) • 𝓕⁻ (⇑φ) ξ =
      (I * ((π ^ (a - Module.finrank ℝ V / 2 - 1) * Real.Gamma ((Module.finrank ℝ V + 2 - a) / 2) /
        Real.Gamma (a / 2) : ℝ) : ℂ)) *
        ∫ x, (⟪x, m⟫_ℝ * ‖x‖ ^ (a - Module.finrank ℝ V - 2)) • φ x := by
  have h := integral_inner_norm_rpow_neg_smul_fourier ha had φ m
  simp_rw [fourierInv_eq_fourier_neg]
  rw [← integral_neg_eq_self]
  simp only [neg_neg, inner_neg_left, norm_neg, neg_mul, neg_smul]
  rw [integral_neg, h]
  ring

open Complex in
/-- **The Fueter–Sce–Qian map on `x^{−1}`, coordinatewise** [DDG23, (3.1)–(3.3), Theorem 4.4,
`ℓ = −1`], for `d = dim V ≥ 2`: with `K(ξ) = −i π^{1−d/2} Γ(d/2) ⟨ξ, m⟩ |ξ|^{−d}` the Fourier transform of
`⟨x, m⟩ |x|^{−2}`, `F⁻¹[(2π|ξ|)^{d−2} K] = 2^{d−2} Γ(d/2)² ⟨x, m⟩ |x|^{−d}` as tempered distributions.
At `d = n + 1` the weights `⟨x, m⟩/|x|²` are the coordinates of `x^{−1} = x̄/|x|²`, the multiplier is
`(2π|ξ|)^{n−1}`, and `2^{n−1} Γ((n+1)/2)² = λₙ`, so this is `τₙ[x^{−1}] = λₙ x̄/|x|^{n+1} = P^{(−1)}`
for every `n ≥ 1`, without the source's factor `(−1)^{(1−n)/2} sgn(−x₀)^{n−1}`. -/
theorem integral_fourierMultiplier_inner_norm_sq_inv (hd : 2 ≤ Module.finrank ℝ V)
    (φ : 𝓢(V, ℂ)) (m : V) :
    (∫ x, (⟪x, m⟫_ℝ * ‖x‖ ^ (-2 : ℝ)) • 𝓕 (⇑φ) x =
      ∫ ξ, (-I * ((π ^ (1 - Module.finrank ℝ V / 2 : ℝ) * Real.Gamma (Module.finrank ℝ V / 2) : ℝ) : ℂ)) *
        ((⟪ξ, m⟫_ℝ * ‖ξ‖ ^ (-(Module.finrank ℝ V : ℝ)) : ℝ) : ℂ) * φ ξ) ∧
    ∫ ξ, ((2 * π * ‖ξ‖) ^ (Module.finrank ℝ V - 2 : ℝ) : ℝ) •
        ((-I * ((π ^ (1 - Module.finrank ℝ V / 2 : ℝ) * Real.Gamma (Module.finrank ℝ V / 2) : ℝ) : ℂ)) *
          ((⟪ξ, m⟫_ℝ * ‖ξ‖ ^ (-(Module.finrank ℝ V : ℝ)) : ℝ) : ℂ) * 𝓕⁻ (⇑φ) ξ) =
      ((2 ^ (Module.finrank ℝ V - 2 : ℝ) * Real.Gamma (Module.finrank ℝ V / 2) ^ 2 : ℝ) : ℂ) *
        ∫ x, (⟪x, m⟫_ℝ * ‖x‖ ^ (-(Module.finrank ℝ V : ℝ))) • φ x := by
  set d : ℝ := (Module.finrank ℝ V : ℝ) with hdd
  have hd2 : (2 : ℝ) ≤ d := by rw [hdd]; exact_mod_cast hd
  have hR := integral_inner_norm_rpow_neg_smul_fourier (a := 2) one_lt_two (by linarith) φ m
  have hRi := integral_inner_norm_rpow_neg_smul_fourierInv (a := 2) one_lt_two (by linarith) φ m
  have hc : π ^ (2 - d / 2 - 1) * Real.Gamma ((d + 2 - 2) / 2) / Real.Gamma (2 / 2) =
      π ^ (1 - d / 2) * Real.Gamma (d / 2) := by
    rw [show (2 : ℝ) / 2 = 1 by norm_num, Real.Gamma_one, div_one, show 2 - d / 2 - 1 = 1 - d / 2 by ring,
      show (d + 2 - 2) / 2 = d / 2 by ring]
  have he : (2 : ℝ) - d - 2 = -d := by ring
  rw [hc, he] at hR hRi
  set c : ℝ := π ^ (1 - d / 2) * Real.Gamma (d / 2) with hcdef
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hae : ∀ᵐ x : V, x ≠ 0 := by
    rw [ae_iff]; simp
  refine ⟨?_, ?_⟩
  · rw [hR, ← integral_const_mul]
    congr 1
    funext ξ
    rw [Complex.real_smul]
    ring
  · have hmul : ∀ ξ : V, ξ ≠ 0 → ((2 * π * ‖ξ‖) ^ (d - 2) : ℝ) •
        ((-I * (c : ℂ)) * ((⟪ξ, m⟫_ℝ * ‖ξ‖ ^ (-d) : ℝ) : ℂ) * 𝓕⁻ (⇑φ) ξ) =
        (-I * (c : ℂ) * (((2 * π) ^ (d - 2) : ℝ) : ℂ)) *
          ((⟪ξ, m⟫_ℝ * ‖ξ‖ ^ (-2 : ℝ)) • 𝓕⁻ (⇑φ) ξ) := fun ξ hξ => by
      have hn := norm_pos_iff.2 hξ
      have hp : (2 * π * ‖ξ‖) ^ (d - 2) * ‖ξ‖ ^ (-d) = (2 * π) ^ (d - 2) * ‖ξ‖ ^ (-2 : ℝ) := by
        rw [Real.mul_rpow (by positivity) hn.le, mul_assoc, ← Real.rpow_add hn]
        congr 2
        ring
      rw [Complex.real_smul, Complex.real_smul]
      have hp' : (((2 * π * ‖ξ‖) ^ (d - 2) : ℝ) : ℂ) * ((⟪ξ, m⟫_ℝ * ‖ξ‖ ^ (-d) : ℝ) : ℂ) =
          (((2 * π) ^ (d - 2) : ℝ) : ℂ) * ((⟪ξ, m⟫_ℝ * ‖ξ‖ ^ (-2 : ℝ) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
        congr 1
        rw [mul_comm ⟪ξ, m⟫_ℝ, ← mul_assoc, hp]
        ring
      linear_combination (-I * (c : ℂ) * 𝓕⁻ (⇑φ) ξ) * hp'
    rw [integral_congr_ae (by filter_upwards [hae] with ξ hξ; exact hmul ξ hξ),
      integral_const_mul, hRi, ← mul_assoc]
    congr 1
    have hπ : 0 < π := pi_pos
    have h2 : ((2 * π) ^ (d - 2) : ℝ) = 2 ^ (d - 2) * π ^ (d - 2) :=
      Real.mul_rpow (by norm_num) hπ.le
    have h3 : π ^ (1 - d / 2) * π ^ (1 - d / 2) * π ^ (d - 2) = 1 := by
      rw [← Real.rpow_add hπ, ← Real.rpow_add hπ]
      simp only [show 1 - d / 2 + (1 - d / 2) + (d - 2) = 0 by ring, Real.rpow_zero]
    have key : c * (2 * π) ^ (d - 2) * c = 2 ^ (d - 2) * Real.Gamma (d / 2) ^ 2 := by
      rw [hcdef, h2]
      calc π ^ (1 - d / 2) * Real.Gamma (d / 2) * (2 ^ (d - 2) * π ^ (d - 2)) *
            (π ^ (1 - d / 2) * Real.Gamma (d / 2)) =
          2 ^ (d - 2) * Real.Gamma (d / 2) ^ 2 * (π ^ (1 - d / 2) * π ^ (1 - d / 2) * π ^ (d - 2)) := by
            ring
        _ = _ := by rw [h3, mul_one]
    have keyC := congrArg (fun r : ℝ => (r : ℂ)) key
    simp only [Complex.ofReal_mul] at keyC
    have hI : I * I = -1 := Complex.I_mul_I
    rw [Complex.ofReal_mul (2 ^ (d - 2))]
    linear_combination (-((c : ℂ) * (((2 * π) ^ (d - 2) : ℝ) : ℂ) * (c : ℂ))) * hI + keyC

/-! ## Integration by parts against a weight singular at `0` -/

open Topology

omit [MeasurableSpace V] [BorelSpace V] in
/-- The cut-offs `h_N(x) = 1 − b((N+1) x)`, `b` a bump equal to `1` on the ball of radius `1/2`
and supported in the unit ball: `h_N = 0` near `0`, `h_N(x) = 1` for `‖x‖ ≥ 1/(N+1)`, and
`|∂_v h_N(x)| ≤ M ‖v‖/‖x‖`. -/
theorem exists_cutoff_family :
    ∃ (h : ℕ → V → ℝ) (M : ℝ), 0 ≤ M ∧ (∀ N : ℕ, ContDiff ℝ 1 (h N)) ∧
      (∀ (N : ℕ) (x : V), 0 ≤ h N x ∧ h N x ≤ 1) ∧
      (∀ (N : ℕ) (x : V), ‖x‖ < 1 / (2 * ((N : ℝ) + 1)) → h N x = 0) ∧
      (∀ (N : ℕ) (x : V), 1 / ((N : ℝ) + 1) ≤ ‖x‖ → h N x = 1 ∧ fderiv ℝ (h N) x = 0) ∧
      (∀ (N : ℕ) (x v : V), x ≠ 0 → ‖fderiv ℝ (h N) x v‖ ≤ M * ‖v‖ / ‖x‖) := by
  let b : ContDiffBump (0 : V) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hbc : ContDiff ℝ 1 b := b.contDiff
  have hbs : HasCompactSupport (fderiv ℝ b) := b.hasCompactSupport.fderiv (𝕜 := ℝ)
  obtain ⟨M, hM⟩ := (hbc.continuous_fderiv one_ne_zero).bounded_above_of_compact_support hbs
  have hbd : Differentiable ℝ b := hbc.differentiable one_ne_zero
  have hfd : ∀ (c : ℝ) (x : V), fderiv ℝ (fun x => 1 - b (c • x)) x =
      -(c • fderiv ℝ b (c • x)) := by
    intro c x
    have h1 : HasFDerivAt (fun x : V => b (c • x)) ((fderiv ℝ b (c • x)).comp
        (c • ContinuousLinearMap.id ℝ V)) x :=
      (hbd (c • x)).hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul c)
    rw [(h1.const_sub 1).fderiv]
    ext v
    simp
  have hzero : ∀ y : V, b y = 0 → fderiv ℝ b y = 0 := fun y hy =>
    IsLocalMin.fderiv_eq_zero (Filter.Eventually.of_forall fun z => by rw [hy]; exact b.nonneg' z)
  refine ⟨fun N x => 1 - b (((N : ℝ) + 1) • x), max M 0, le_max_right _ _, ?_, ?_, ?_, ?_, ?_⟩
  · intro N
    exact contDiff_const.sub (hbc.comp (contDiff_const_smul _))
  · intro N x
    exact ⟨by linarith [b.le_one (x := ((N : ℝ) + 1) • x)], by linarith [b.nonneg' (((N : ℝ) + 1) • x)]⟩
  · intro N x hx
    have hN : (0 : ℝ) < N + 1 := by positivity
    have : b (((N : ℝ) + 1) • x) = 1 := b.one_of_mem_closedBall (by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hN.le]
      have : ‖x‖ * (2 * ((N : ℝ) + 1)) < 1 := by rwa [lt_div_iff₀ (by positivity)] at hx
      show ((N : ℝ) + 1) * ‖x‖ ≤ 1 / 2
      linarith)
    simp [this]
  · intro N x hx
    have hN : (0 : ℝ) < N + 1 := by positivity
    have hb0 : b (((N : ℝ) + 1) • x) = 0 := b.zero_of_le_dist (by
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hN.le]
      show (1 : ℝ) ≤ ((N : ℝ) + 1) * ‖x‖
      rwa [div_le_iff₀ hN, mul_comm] at hx)
    refine ⟨by simp [hb0], ?_⟩
    rw [hfd, hzero _ hb0, smul_zero, neg_zero]
  · intro N x v hx
    have hN : (0 : ℝ) < N + 1 := by positivity
    have hxn := norm_pos_iff.2 hx
    rw [hfd, neg_apply, norm_neg, smul_apply, norm_smul,
      Real.norm_of_nonneg hN.le]
    by_cases hc : ((N : ℝ) + 1) * ‖x‖ < 1
    · have h1 : ‖fderiv ℝ b (((N : ℝ) + 1) • x) v‖ ≤ max M 0 * ‖v‖ :=
        ((fderiv ℝ b _).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right ((hM _).trans (le_max_left _ _)) (norm_nonneg _))
      have h2 : (N : ℝ) + 1 ≤ 1 / ‖x‖ := by rw [le_div_iff₀ hxn]; linarith
      calc ((N : ℝ) + 1) * ‖fderiv ℝ b (((N : ℝ) + 1) • x) v‖ ≤ (1 / ‖x‖) * (max M 0 * ‖v‖) :=
            mul_le_mul h2 h1 (norm_nonneg _) (by positivity)
        _ = max M 0 * ‖v‖ / ‖x‖ := by ring
    · push Not at hc
      have hb0 : b (((N : ℝ) + 1) • x) = 0 := b.zero_of_le_dist (by
        rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hN.le]; exact hc)
      rw [hzero _ hb0]
      simp only [zero_apply, norm_zero, mul_zero]
      positivity

open LineDeriv in
/-- **Integration by parts against a weight singular at `0`**: for `f` differentiable off `0` with
`‖f x‖ ≤ C ‖x‖^{−α}` and `‖∂_v f x‖ ≤ C ‖x‖^{−α−1}`, `0 ≤ α`, `α + 1 < dim V`, and every Schwartz `φ`,
`∫ f ∂_v φ = −∫ (∂_v f) φ`, through the cut-offs `exists_cutoff_family` and dominated convergence. -/
theorem integral_mul_fderiv_eq_neg_of_le_rpow {f : V → ℂ} {v : V} {α C : ℝ} (hα : 0 ≤ α)
    (hαd : α + 1 < Module.finrank ℝ V) (hdiff : ∀ x ≠ 0, DifferentiableAt ℝ f x)
    (hb : ∀ x ≠ 0, ‖f x‖ ≤ C * ‖x‖ ^ (-α))
    (hb' : ∀ x ≠ 0, ‖fderiv ℝ f x v‖ ≤ C * ‖x‖ ^ (-(α + 1))) (φ : 𝓢(V, ℂ)) :
    ∫ x, f x * fderiv ℝ (⇑φ) x v = -∫ x, fderiv ℝ f x v * φ x := by
  obtain ⟨h, M, hM0, hcd, h01, hz, h1, hdb⟩ := exists_cutoff_family (V := V)
  have hd1 : 1 ≤ Module.finrank ℝ V := by
    have : (0 : ℝ) < Module.finrank ℝ V := by linarith
    exact_mod_cast this
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hae : ∀ᵐ x : V, x ≠ 0 := by
    rw [ae_iff]; simp
  set ψ : 𝓢(V, ℂ) := ∂_{v} φ with hψ
  have hψx : ∀ x, fderiv ℝ (⇑φ) x v = ψ x := fun x =>
    (SchwartzMap.lineDerivOp_apply_eq_fderiv v φ x).symm
  have hC0 : 0 ≤ C := by
    obtain ⟨x, hx⟩ := exists_ne (0 : V)
    have h0 := (norm_nonneg _).trans (hb x hx)
    have : 0 < ‖x‖ ^ (-α) := Real.rpow_pos_of_pos (norm_pos_iff.2 hx) _
    exact nonneg_of_mul_nonneg_left h0 this
  -- measurability
  have hfm : AEStronglyMeasurable f volume := by
    have hc : ContinuousOn f {0}ᶜ := fun x hx => (hdiff x hx).continuousAt.continuousWithinAt
    have := hc.aestronglyMeasurable (μ := volume) (measurableSet_singleton 0).compl
    rwa [restrict_compl_singleton] at this
  have hf'm : AEStronglyMeasurable (fun x => fderiv ℝ f x v) volume :=
    (measurable_fderiv_apply_const ℝ f v).aestronglyMeasurable
  -- the dominating functions
  have hI0 := integrable_norm_rpow_neg_mul (α := α) hα (by linarith) φ.integrable
    (fun x => φ.norm_le_seminorm ℝ x)
  have hI0' := integrable_norm_rpow_neg_mul (α := α) hα (by linarith) ψ.integrable
    (fun x => ψ.norm_le_seminorm ℝ x)
  have hI1 := integrable_norm_rpow_neg_mul (α := α + 1) (by linarith) hαd φ.integrable
    (fun x => φ.norm_le_seminorm ℝ x)
  have hpow : ∀ x : V, x ≠ 0 → ‖x‖ ^ (-α) * (1 / ‖x‖) = ‖x‖ ^ (-(α + 1)) := fun x hx => by
    have hn := norm_pos_iff.2 hx
    rw [show -(α + 1) = -α + -1 by ring, Real.rpow_add hn, Real.rpow_neg_one, one_div]
  -- the cut-off functions
  set g : ℕ → V → ℂ := fun N x => (h N x : ℂ) * φ x with hg
  have hhd : ∀ N, Differentiable ℝ (h N) := fun N => (hcd N).differentiable one_ne_zero
  have hgv : ∀ N x, fderiv ℝ (g N) x v =
      (fderiv ℝ (h N) x v : ℂ) * φ x + (h N x : ℂ) * ψ x := by
    intro N x
    have h1 : HasFDerivAt (fun x => (h N x : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ (h N) x)) x :=
      Complex.ofRealCLM.hasFDerivAt.comp x (hhd N x).hasFDerivAt
    have h2 := h1.mul (φ.differentiableAt (x := x)).hasFDerivAt
    rw [show fderiv ℝ (g N) x = _ from h2.fderiv, ← hψx]
    simp only [add_apply, smul_apply, smul_eq_mul,
      ContinuousLinearMap.coe_comp, Function.comp_apply, Complex.ofRealCLM_apply]
    ring
  have hgdiff : ∀ N, Differentiable ℝ (g N) := fun N =>
    ((Complex.ofRealCLM.differentiable.comp (hhd N)).mul φ.differentiable)
  have htsupp : ∀ N, ∀ x ∈ tsupport (g N), x ≠ 0 := by
    intro N x hx
    have hsub : Function.support (g N) ⊆ {x : V | 1 / (2 * ((N : ℝ) + 1)) ≤ ‖x‖} := by
      intro y hy
      by_contra hc
      simp only [Set.mem_ofPred_eq, not_le] at hc
      exact hy (by simp [hg, hz N y hc])
    have hcl := closure_minimal hsub (isClosed_le continuous_const continuous_norm)
    have hx' := hcl hx
    simp only [Set.mem_ofPred_eq] at hx'
    intro h0
    rw [h0, norm_zero] at hx'
    have : (0 : ℝ) < 1 / (2 * ((N : ℝ) + 1)) := by positivity
    linarith
  have hh1 : ∀ N x, ‖(h N x : ℂ)‖ ≤ 1 := fun N x => by
    rw [Complex.norm_real, Real.norm_of_nonneg (h01 N x).1]; exact (h01 N x).2
  have hcast : ∀ (r : ℝ) (z : ℂ), 0 ≤ r → ‖(r : ℂ) * z‖ = r * ‖z‖ := fun r z hr => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr]
  -- the dominating functions
  have iA : Integrable fun x : V => C * (‖x‖ ^ (-α) * ‖ψ x‖) :=
    (hI0'.norm.const_mul C).congr (Eventually.of_forall fun x => by
      simp only; rw [hcast _ _ (by positivity)])
  have iB : Integrable fun x : V => C * (‖x‖ ^ (-(α + 1)) * ‖φ x‖) :=
    (hI1.norm.const_mul C).congr (Eventually.of_forall fun x => by
      simp only; rw [hcast _ _ (by positivity)])
  have iC : Integrable fun x : V => C * M * ‖v‖ * (‖x‖ ^ (-(α + 1)) * ‖φ x‖) :=
    (hI1.norm.const_mul (C * M * ‖v‖)).congr (Eventually.of_forall fun x => by
      simp only; rw [hcast _ _ (by positivity)])
  -- the bounds
  have bA : ∀ N, ∀ᵐ x : V, ‖f x * ((h N x : ℂ) * ψ x)‖ ≤ C * (‖x‖ ^ (-α) * ‖ψ x‖) := by
    intro N
    filter_upwards [hae] with x hx
    rw [norm_mul, norm_mul]
    calc ‖f x‖ * (‖(h N x : ℂ)‖ * ‖ψ x‖) ≤ (C * ‖x‖ ^ (-α)) * (1 * ‖ψ x‖) := by
          gcongr; exacts [hb x hx, hh1 N x]
      _ = C * (‖x‖ ^ (-α) * ‖ψ x‖) := by ring
  have bB : ∀ N, ∀ᵐ x : V, ‖fderiv ℝ f x v * g N x‖ ≤ C * (‖x‖ ^ (-(α + 1)) * ‖φ x‖) := by
    intro N
    filter_upwards [hae] with x hx
    rw [hg, norm_mul, norm_mul]
    calc ‖fderiv ℝ f x v‖ * (‖(h N x : ℂ)‖ * ‖φ x‖) ≤ (C * ‖x‖ ^ (-(α + 1))) * (1 * ‖φ x‖) := by
          gcongr; exacts [hb' x hx, hh1 N x]
      _ = C * (‖x‖ ^ (-(α + 1)) * ‖φ x‖) := by ring
  have bC : ∀ N, ∀ᵐ x : V, ‖f x * ((fderiv ℝ (h N) x v : ℂ) * φ x)‖ ≤
      C * M * ‖v‖ * (‖x‖ ^ (-(α + 1)) * ‖φ x‖) := by
    intro N
    filter_upwards [hae] with x hx
    rw [norm_mul, norm_mul, Complex.norm_real, ← hpow x hx]
    have hd := hdb N x v hx
    calc ‖f x‖ * (‖fderiv ℝ (h N) x v‖ * ‖φ x‖) ≤ (C * ‖x‖ ^ (-α)) * ((M * ‖v‖ / ‖x‖) * ‖φ x‖) := by
          gcongr; exact hb x hx
      _ = C * M * ‖v‖ * (‖x‖ ^ (-α) * (1 / ‖x‖) * ‖φ x‖) := by ring
  have iD : Integrable fun x : V => C * (‖x‖ ^ (-α) * ‖φ x‖) :=
    (hI0.norm.const_mul C).congr (Eventually.of_forall fun x => by
      simp only; rw [hcast _ _ (by positivity)])
  have bD : ∀ N, ∀ᵐ x : V, ‖f x * g N x‖ ≤ C * (‖x‖ ^ (-α) * ‖φ x‖) := by
    intro N
    filter_upwards [hae] with x hx
    rw [hg, norm_mul, norm_mul]
    calc ‖f x‖ * (‖(h N x : ℂ)‖ * ‖φ x‖) ≤ (C * ‖x‖ ^ (-α)) * (1 * ‖φ x‖) := by
          gcongr; exacts [hb x hx, hh1 N x]
      _ = C * (‖x‖ ^ (-α) * ‖φ x‖) := by ring
  -- measurability
  have hhm : ∀ N, AEStronglyMeasurable (fun x => (h N x : ℂ)) volume := fun N =>
    (Complex.continuous_ofReal.comp (hcd N).continuous).aestronglyMeasurable
  have hh'm : ∀ N, AEStronglyMeasurable (fun x => (fderiv ℝ (h N) x v : ℂ)) volume := fun N =>
    (Complex.continuous_ofReal.comp ((hcd N).continuous_fderiv one_ne_zero |>.clm_apply
      continuous_const)).aestronglyMeasurable
  have mA : ∀ N, AEStronglyMeasurable (fun x => f x * ((h N x : ℂ) * ψ x)) volume := fun N =>
    hfm.mul ((hhm N).mul ψ.continuous.aestronglyMeasurable)
  have mB : ∀ N, AEStronglyMeasurable (fun x => fderiv ℝ f x v * g N x) volume := fun N =>
    hf'm.mul ((hhm N).mul φ.continuous.aestronglyMeasurable)
  have mC : ∀ N, AEStronglyMeasurable (fun x => f x * ((fderiv ℝ (h N) x v : ℂ) * φ x)) volume :=
    fun N => hfm.mul ((hh'm N).mul φ.continuous.aestronglyMeasurable)
  have mD : ∀ N, AEStronglyMeasurable (fun x => f x * g N x) volume := fun N =>
    hfm.mul ((hhm N).mul φ.continuous.aestronglyMeasurable)
  -- integration by parts for each cut-off
  have hN : ∀ N, (∫ x, f x * ((h N x : ℂ) * ψ x)) +
      ∫ x, f x * ((fderiv ℝ (h N) x v : ℂ) * φ x) = -∫ x, fderiv ℝ f x v * g N x := by
    intro N
    have hA := iA.mono' (mA N) (bA N)
    have hC := iC.mono' (mC N) (bC N)
    have hfg' : Integrable (fun x => f x * fderiv ℝ (g N) x v) := by
      simp_rw [hgv, mul_add]
      exact hC.add hA
    have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := f)
      (g := g N) (v := v) (iB.mono' (mB N) (bB N)) hfg' (iD.mono' (mD N) (bD N))
      (fun x hx => hdiff x (htsupp N x hx)) (fun x _ => hgdiff N x)
    simp_rw [hgv, mul_add] at hibp
    rw [integral_add hC hA] at hibp
    rw [← hibp]
    ring
  -- the limits
  have hev : ∀ x : V, x ≠ 0 → ∀ᶠ N : ℕ in atTop, 1 / ((N : ℝ) + 1) ≤ ‖x‖ := by
    intro x hx
    obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt (norm_pos_iff.2 hx)
    refine eventually_atTop.2 ⟨N₀, fun N hN => ?_⟩
    refine le_trans ?_ hN₀.le
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hN)
  have tA : Tendsto (fun N : ℕ => ∫ x, f x * ((h N x : ℂ) * ψ x)) atTop (𝓝 (∫ x, f x * ψ x)) := by
    refine tendsto_integral_of_dominated_convergence _ mA iA bA ?_
    filter_upwards [hae] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev x hx] with N hN
    rw [(h1 N x hN).1]; simp
  have tB : Tendsto (fun N : ℕ => ∫ x, fderiv ℝ f x v * g N x) atTop
      (𝓝 (∫ x, fderiv ℝ f x v * φ x)) := by
    refine tendsto_integral_of_dominated_convergence _ mB iB bB ?_
    filter_upwards [hae] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev x hx] with N hN
    rw [hg]; simp only; rw [(h1 N x hN).1]; simp
  have tC : Tendsto (fun N : ℕ => ∫ x, f x * ((fderiv ℝ (h N) x v : ℂ) * φ x)) atTop (𝓝 0) := by
    have h0 : (∫ x : V, (0 : ℂ)) = 0 := integral_zero _ _
    rw [← h0]
    refine tendsto_integral_of_dominated_convergence _ mC iC bC ?_
    filter_upwards [hae] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev x hx] with N hN
    rw [(h1 N x hN).2]; simp
  have hlim := tendsto_nhds_unique ((tA.add tC).congr fun N => hN N) tB.neg
  simp_rw [hψx]
  rw [add_zero] at hlim
  exact hlim

end LinearWeight

/-! ## The negative powers `x^{−k}`, coordinatewise -/

section NegativePowers

open scoped ContDiff Topology

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The iterated directional derivatives `∂_e^j w` of `w(x) = ⟨x, m⟩/|x|²`. -/
def innerNormSqInvDeriv (e m : V) : ℕ → V → ℂ
  | 0 => fun x => ((⟪x, m⟫_ℝ * (‖x‖ ^ 2)⁻¹ : ℝ) : ℂ)
  | j + 1 => fun x => fderiv ℝ (innerNormSqInvDeriv e m j) x e

omit [FiniteDimensional ℝ V] in
theorem contDiffOn_innerNormSqInvDeriv (e m : V) (j : ℕ) :
    ContDiffOn ℝ ∞ (innerNormSqInvDeriv e m j) {0}ᶜ := by
  induction j with
  | zero =>
    simp only [innerNormSqInvDeriv]
    refine Complex.ofRealCLM.contDiff.comp_contDiffOn ?_
    refine ((contDiff_id.inner ℝ contDiff_const).contDiffOn).mul ?_
    refine ContDiffOn.inv (contDiff_norm_sq ℝ).contDiffOn fun x hx => ?_
    simpa using hx
  | succ j ih =>
    simp only [innerNormSqInvDeriv]
    have hU : IsOpen ({0}ᶜ : Set V) := isOpen_compl_singleton
    exact ((ih.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const)

omit [FiniteDimensional ℝ V] in
theorem differentiableAt_innerNormSqInvDeriv (e m : V) (j : ℕ) {x : V} (hx : x ≠ 0) :
    DifferentiableAt ℝ (innerNormSqInvDeriv e m j) x :=
  ((contDiffOn_innerNormSqInvDeriv e m j).contDiffAt (isOpen_compl_singleton.mem_nhds hx)).differentiableAt
    (by simp)

omit [FiniteDimensional ℝ V] in
/-- `∂_e^j w` is homogeneous of degree `−1 − j` off `0`. -/
theorem innerNormSqInvDeriv_smul (e m : V) (j : ℕ) {t : ℝ} (ht : 0 < t) {x : V} (hx : x ≠ 0) :
    innerNormSqInvDeriv e m j (t • x) = ((t ^ (-((j : ℝ) + 1)) : ℝ) : ℂ) * innerNormSqInvDeriv e m j x := by
  induction j generalizing x with
  | zero =>
    simp only [innerNormSqInvDeriv, inner_smul_left, norm_smul, Real.norm_of_nonneg ht.le,
      RCLike.conj_to_real, CharP.cast_eq_zero, zero_add, Real.rpow_neg_one]
    have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
    push_cast
    field_simp
  | succ j ih =>
    have hU : IsOpen ({0}ᶜ : Set V) := isOpen_compl_singleton
    have htx : t • x ≠ 0 := smul_ne_zero ht.ne' hx
    -- `y ↦ ∂_e^j w(t y)` agrees with `t^{−1−j} ∂_e^j w` near `x`
    have hev : (fun y => innerNormSqInvDeriv e m j (t • y)) =ᶠ[𝓝 x]
        fun y => ((t ^ (-((j : ℝ) + 1)) : ℝ) : ℂ) * innerNormSqInvDeriv e m j y := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact ih hy
    have h1 : HasFDerivAt (fun y => innerNormSqInvDeriv e m j (t • y))
        ((fderiv ℝ (innerNormSqInvDeriv e m j) (t • x)).comp (t • ContinuousLinearMap.id ℝ V)) x :=
      (differentiableAt_innerNormSqInvDeriv e m j htx).hasFDerivAt.comp x
        ((hasFDerivAt_id x).const_smul t)
    have h2 := hev.fderiv_eq (𝕜 := ℝ)
    rw [h1.fderiv, fderiv_const_mul (differentiableAt_innerNormSqInvDeriv e m j hx)] at h2
    have h3 := congrArg (fun L => L e) h2
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, map_smul] at h3
    simp only [innerNormSqInvDeriv]
    have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    have hp : ((t ^ (-(((j + 1 : ℕ) : ℝ) + 1)) : ℝ) : ℂ) = ((t ^ (-((j : ℝ) + 1)) : ℝ) : ℂ) / t := by
      rw [← Complex.ofReal_div, show -(((j + 1 : ℕ) : ℝ) + 1) = -((j : ℝ) + 1) - 1 by push_cast; ring,
        Real.rpow_sub_one ht.ne']
    rw [hp]
    rw [Complex.real_smul] at h3
    field_simp
    linear_combination h3

/-- `|∂_e^j w(x)| ≤ C |x|^{−1−j}` off `0`, by homogeneity and compactness of the sphere. -/
theorem exists_norm_innerNormSqInvDeriv_le (e m : V) (j : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ x : V, x ≠ 0 → ‖innerNormSqInvDeriv e m j x‖ ≤ C * ‖x‖ ^ (-((j : ℝ) + 1)) := by
  have hK : IsCompact (Metric.sphere (0 : V) 1) := isCompact_sphere 0 1
  have hc : ContinuousOn (innerNormSqInvDeriv e m j) (Metric.sphere (0 : V) 1) :=
    (contDiffOn_innerNormSqInvDeriv e m j).continuousOn.mono fun y hy => by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      intro h0; rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hy; exact zero_ne_one hy
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc
  refine ⟨max C 0, le_max_right _ _, fun x hx => ?_⟩
  have hn := norm_pos_iff.2 hx
  set u : V := ‖x‖⁻¹ • x with hu
  have hu1 : u ∈ Metric.sphere (0 : V) 1 := by
    rw [mem_sphere_zero_iff_norm, hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have hu0 : u ≠ 0 := by
    intro h0; rw [h0] at hu1; simp at hu1
  have hxu : x = ‖x‖ • u := by rw [hu, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  rw [hxu, innerNormSqInvDeriv_smul e m j hn hu0, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), norm_smul, norm_norm, mem_sphere_zero_iff_norm.1 hu1, mul_one,
    mul_comm]
  exact mul_le_mul_of_nonneg_right ((hC u hu1).trans (le_max_left _ _)) (by positivity)

variable [MeasurableSpace V] [BorelSpace V]

open LineDeriv in
/-- **`∂_e^j w` as a distribution** is `(−1)^j ∂_e^j` of `w`: `∫ ∂_e^j w · χ = (−1)^j ∫ w ∂_e^j χ` for
Schwartz `χ`, `j + 1 < dim V`, by the integration by parts against singular weights. -/
theorem integral_innerNormSqInvDeriv_mul (e m : V) {j : ℕ} (hj : (j : ℝ) + 1 < Module.finrank ℝ V)
    (χ : 𝓢(V, ℂ)) :
    ∫ x, innerNormSqInvDeriv e m j x * χ x =
      (-1) ^ j * ∫ x, innerNormSqInvDeriv e m 0 x * ((fun ψ : 𝓢(V, ℂ) => ∂_{e} ψ)^[j] χ) x := by
  induction j generalizing χ with
  | zero => simp
  | succ j ih =>
    obtain ⟨C₁, hC₁0, hC₁⟩ := exists_norm_innerNormSqInvDeriv_le e m j
    obtain ⟨C₂, hC₂0, hC₂⟩ := exists_norm_innerNormSqInvDeriv_le e m (j + 1)
    have hibp := integral_mul_fderiv_eq_neg_of_le_rpow (f := innerNormSqInvDeriv e m j) (v := e)
      (α := (j : ℝ) + 1) (C := max C₁ C₂) (by positivity) (by push_cast at hj; linarith)
      (fun x hx => differentiableAt_innerNormSqInvDeriv e m j hx)
      (fun x hx => (hC₁ x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by
        have := norm_nonneg x; positivity)))
      (fun x hx => by
        have h := hC₂ x hx
        simp only [innerNormSqInvDeriv] at h
        refine h.trans (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (by
          have := norm_nonneg x; positivity)))
        push_cast; ring_nf) χ
    have hψ : ∀ x, fderiv ℝ (⇑χ) x e = (∂_{e} χ) x := fun x =>
      (SchwartzMap.lineDerivOp_apply_eq_fderiv e χ x).symm
    simp only [hψ] at hibp
    have ih' := ih (by push_cast at hj; linarith) (∂_{e} χ)
    have hdef : innerNormSqInvDeriv e m (j + 1) = fun x => fderiv ℝ (innerNormSqInvDeriv e m j) x e :=
      rfl
    rw [hdef, Function.iterate_succ_apply]
    rw [ih'] at hibp
    linear_combination hibp

open LineDeriv Complex in
/-- `∂_e^j 𝓕φ = 𝓕[(−2πi⟨·, e⟩)^j φ]`, pointwise. -/
theorem iterate_lineDerivOp_fourier_apply (e : V) (j : ℕ) (φ : 𝓢(V, ℂ)) (x : V) :
    ((fun ψ : 𝓢(V, ℂ) => ∂_{e} ψ)^[j] (𝓕 φ)) x =
      𝓕 (fun y => (-(2 * π * I) * ⟪y, e⟫_ℝ) ^ j * φ y) x := by
  have hg : (fun y : V => ⟪y, e⟫_ℝ).HasTemperateGrowth := ((innerSL ℝ).flip e).hasTemperateGrowth
  set Mop : 𝓢(V, ℂ) → 𝓢(V, ℂ) := fun ψ => -(2 * π * I) • SchwartzMap.smulLeftCLM ℂ (⟪·, e⟫_ℝ) ψ
  have hM : ∀ ψ : 𝓢(V, ℂ), ∂_{e} (𝓕 ψ) = 𝓕 (Mop ψ) := fun ψ => SchwartzMap.lineDerivOp_fourier_eq ψ e
  have hS : ∀ k (ψ : 𝓢(V, ℂ)), (fun ψ : 𝓢(V, ℂ) => ∂_{e} ψ)^[k] (𝓕 ψ) = 𝓕 (Mop^[k] ψ) := by
    intro k
    induction k with
    | zero => intro ψ; rfl
    | succ k ih =>
      intro ψ
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hM, ih]
  have hP : ∀ k (ψ : 𝓢(V, ℂ)) (y : V), (Mop^[k] ψ) y = (-(2 * π * I) * ⟪y, e⟫_ℝ) ^ k * ψ y := by
    intro k
    induction k with
    | zero => intro ψ y; simp
    | succ k ih =>
      intro ψ y
      rw [Function.iterate_succ_apply, ih]
      simp only [Mop, smul_apply, SchwartzMap.smulLeftCLM_apply_apply hg, smul_eq_mul,
        Complex.real_smul]
      ring
  have e0 : ∀ ψ : 𝓢(V, ℂ), (𝓕 ψ : 𝓢(V, ℂ)) x = 𝓕 (⇑ψ) x := fun ψ => by rw [SchwartzMap.fourier_coe]
  have hf : (⇑(Mop^[j] φ)) = fun y => (-(2 * π * I) * ⟪y, e⟫_ℝ) ^ j * φ y := funext (hP j φ)
  rw [hS, e0, hf]

open LineDeriv Complex in
/-- `(2πi⟨ξ, e⟩)^j 𝓕⁻φ(ξ) = (−1)^j 𝓕⁻[∂_e^j φ](ξ)`. -/
theorem pow_mul_fourierInv_apply (e : V) (j : ℕ) (φ : 𝓢(V, ℂ)) (ξ : V) :
    (2 * π * I * ⟪ξ, e⟫_ℝ) ^ j * 𝓕⁻ (⇑φ) ξ =
      (-1) ^ j * 𝓕⁻ (⇑((fun ψ : 𝓢(V, ℂ) => ∂_{e} ψ)^[j] φ)) ξ := by
  have hg : (fun y : V => ⟪y, e⟫_ℝ).HasTemperateGrowth := ((innerSL ℝ).flip e).hasTemperateGrowth
  have e1 : ∀ ψ : 𝓢(V, ℂ), 𝓕⁻ (⇑ψ) ξ = (𝓕⁻ ψ : 𝓢(V, ℂ)) ξ := fun ψ => by
    rw [SchwartzMap.fourierInv_coe]
  have hstep : ∀ ψ : 𝓢(V, ℂ), (2 * π * I * ⟪ξ, e⟫_ℝ) * 𝓕⁻ (⇑ψ) ξ = -𝓕⁻ (⇑(∂_{e} ψ : 𝓢(V, ℂ))) ξ := by
    intro ψ
    rw [e1, e1, SchwartzMap.fourierInv_lineDerivOp_eq]
    simp only [smul_apply, SchwartzMap.smulLeftCLM_apply_apply hg, smul_eq_mul,
      Complex.real_smul]
    ring
  induction j generalizing φ with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, mul_assoc, hstep, mul_neg, ih (∂_{e} φ), Function.iterate_succ_apply]
    ring

open LineDeriv Complex in
/-- `∂_e^j 𝓕φ = 𝓕ψ` for the Schwartz function `ψ = (−2πi⟨·, e⟩)^j φ`. -/
theorem exists_iterate_lineDerivOp_fourier (e : V) (j : ℕ) (φ : 𝓢(V, ℂ)) :
    ∃ ψ : 𝓢(V, ℂ), (∀ y, ψ y = (-(2 * π * I) * ⟪y, e⟫_ℝ) ^ j * φ y) ∧
      ∀ x, ((fun ψ : 𝓢(V, ℂ) => ∂_{e} ψ)^[j] (𝓕 φ)) x = 𝓕 (⇑ψ) x := by
  have hg : (fun y : V => ⟪y, e⟫_ℝ).HasTemperateGrowth := ((innerSL ℝ).flip e).hasTemperateGrowth
  set Mop : 𝓢(V, ℂ) → 𝓢(V, ℂ) := fun ψ => -(2 * π * I) • SchwartzMap.smulLeftCLM ℂ (⟪·, e⟫_ℝ) ψ
  have hP : ∀ k (ψ : 𝓢(V, ℂ)) (y : V), (Mop^[k] ψ) y = (-(2 * π * I) * ⟪y, e⟫_ℝ) ^ k * ψ y := by
    intro k
    induction k with
    | zero => intro ψ y; simp
    | succ k ih =>
      intro ψ y
      rw [Function.iterate_succ_apply, ih]
      simp only [Mop, smul_apply, SchwartzMap.smulLeftCLM_apply_apply hg, smul_eq_mul,
        Complex.real_smul]
      ring
  refine ⟨Mop^[j] φ, hP j φ, fun x => ?_⟩
  rw [iterate_lineDerivOp_fourier_apply, show (⇑(Mop^[j] φ)) = _ from funext (hP j φ)]

open LineDeriv Complex in
/-- **The Fueter–Sce–Qian map on `x^{−k}` as distributions, every `k`** [DDG23, (3.1)–(3.3),
Theorem 4.4, `ℓ = −k`]: with `∂_e^j w` the distributional derivative `χ ↦ (−1)^j ∫ w ∂_e^j χ` of
`w = ⟨x, m⟩/|x|²`, (i) its Fourier transform is `(2πi⟨ξ, e⟩)^j K(ξ)`,
`K(ξ) = −i π^{1−d/2} Γ(d/2) ⟨ξ, m⟩ |ξ|^{−d}`, and (ii)
`F⁻¹[(2π|ξ|)^{d−2} (2πi⟨ξ, e⟩)^j K] = λ ∂_e^j(⟨x, m⟩ |x|^{−d})`, `λ = 2^{d−2} Γ(d/2)²`, the
distributional derivative again; no bound on `j`. For `j + 1 < d` the distributional derivatives are the
functions (`integral_fourierMultiplier_innerNormSqInvDeriv`). -/
theorem integral_fourierMultiplier_innerNormSqInvDeriv_distrib (e m : V) (j : ℕ)
    (hd : 2 ≤ Module.finrank ℝ V) (φ : 𝓢(V, ℂ)) :
    ((-1) ^ j * ∫ x, innerNormSqInvDeriv e m 0 x *
        ((fun ψ : 𝓢(V, ℂ) => ∂_{e} ψ)^[j] (𝓕 φ)) x =
      ∫ ξ, (-I * ((π ^ (1 - Module.finrank ℝ V / 2 : ℝ) * Real.Gamma (Module.finrank ℝ V / 2) : ℝ) : ℂ)) *
        (2 * π * I * ⟪ξ, e⟫_ℝ) ^ j * ((⟪ξ, m⟫_ℝ * ‖ξ‖ ^ (-(Module.finrank ℝ V : ℝ)) : ℝ) : ℂ) * φ ξ) ∧
    ∫ ξ, ((2 * π * ‖ξ‖) ^ (Module.finrank ℝ V - 2 : ℝ) : ℝ) •
        ((-I * ((π ^ (1 - Module.finrank ℝ V / 2 : ℝ) * Real.Gamma (Module.finrank ℝ V / 2) : ℝ) : ℂ)) *
          (2 * π * I * ⟪ξ, e⟫_ℝ) ^ j * ((⟪ξ, m⟫_ℝ * ‖ξ‖ ^ (-(Module.finrank ℝ V : ℝ)) : ℝ) : ℂ) *
            𝓕⁻ (⇑φ) ξ) =
      ((2 ^ (Module.finrank ℝ V - 2 : ℝ) * Real.Gamma (Module.finrank ℝ V / 2) ^ 2 : ℝ) : ℂ) * (-1) ^ j *
        ∫ x, (⟪x, m⟫_ℝ * ‖x‖ ^ (-(Module.finrank ℝ V : ℝ))) •
          ((fun ψ : 𝓢(V, ℂ) => ∂_{e} ψ)^[j] φ) x := by
  set c : ℂ := (-I * ((π ^ (1 - Module.finrank ℝ V / 2 : ℝ) * Real.Gamma (Module.finrank ℝ V / 2) : ℝ) : ℂ))
    with hc
  have hw : ∀ x : V, ((⟪x, m⟫_ℝ * ‖x‖ ^ (-2 : ℝ) : ℝ) : ℂ) = innerNormSqInvDeriv e m 0 x := fun x => by
    simp only [innerNormSqInvDeriv]
    rw [Real.rpow_neg (norm_nonneg _), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  refine ⟨?_, ?_⟩
  · obtain ⟨ψ, hψ, hψF⟩ := exists_iterate_lineDerivOp_fourier e j φ
    simp_rw [hψF]
    have h1 := (integral_fourierMultiplier_inner_norm_sq_inv hd ψ m).1
    simp only [Complex.real_smul, hw] at h1
    rw [h1, ← integral_const_mul]
    congr 1
    funext ξ
    rw [hψ]
    have hm1 : ((-1 : ℂ) ^ j) * ((-1) ^ j) = 1 := by rw [← mul_pow]; norm_num
    have hp : (-(2 * π * I) * (⟪ξ, e⟫_ℝ : ℂ)) ^ j = (-1) ^ j * (2 * π * I * ⟪ξ, e⟫_ℝ) ^ j := by
      rw [← mul_pow]; ring_nf
    rw [hp, hc]
    linear_combination (-I * ((π ^ (1 - Module.finrank ℝ V / 2 : ℝ) *
      Real.Gamma (Module.finrank ℝ V / 2) : ℝ) : ℂ)) * (2 * π * I * ⟪ξ, e⟫_ℝ) ^ j *
      ((⟪ξ, m⟫_ℝ * ‖ξ‖ ^ (-(Module.finrank ℝ V : ℝ)) : ℝ) : ℂ) * φ ξ * hm1
  · have h2 := (integral_fourierMultiplier_inner_norm_sq_inv hd
      ((fun ψ : 𝓢(V, ℂ) => ∂_{e} ψ)^[j] φ) m).2
    have hint : ∀ ξ : V, ((2 * π * ‖ξ‖) ^ (Module.finrank ℝ V - 2 : ℝ) : ℝ) •
        (c * (2 * π * I * ⟪ξ, e⟫_ℝ) ^ j * ((⟪ξ, m⟫_ℝ * ‖ξ‖ ^ (-(Module.finrank ℝ V : ℝ)) : ℝ) : ℂ) *
          𝓕⁻ (⇑φ) ξ) =
        (-1) ^ j * (((2 * π * ‖ξ‖) ^ (Module.finrank ℝ V - 2 : ℝ) : ℝ) •
          (c * ((⟪ξ, m⟫_ℝ * ‖ξ‖ ^ (-(Module.finrank ℝ V : ℝ)) : ℝ) : ℂ) *
            𝓕⁻ (⇑((fun ψ : 𝓢(V, ℂ) => ∂_{e} ψ)^[j] φ)) ξ)) := fun ξ => by
      have hp := pow_mul_fourierInv_apply e j φ ξ
      simp only [Complex.real_smul]
      linear_combination (((2 * π * ‖ξ‖) ^ (Module.finrank ℝ V - 2 : ℝ) : ℝ) : ℂ) * c *
        ((⟪ξ, m⟫_ℝ * ‖ξ‖ ^ (-(Module.finrank ℝ V : ℝ)) : ℝ) : ℂ) * hp
    simp_rw [hint]
    rw [integral_const_mul, h2]
    ring


open LineDeriv Complex in
/-- **The Fueter–Sce–Qian map on `x^{−k}`, coordinatewise** [DDG23, (3.1)–(3.3), Theorem 4.4,
`ℓ = −k`], `k = j + 1 < d = dim V`: (i) `∂_e^j w`, `w = ⟨x, m⟩/|x|²`, has Fourier transform
`(2πi⟨ξ, e⟩)^j K(ξ)`, `K(ξ) = −i π^{1−d/2} Γ(d/2) ⟨ξ, m⟩ |ξ|^{−d}`; (ii)
`F⁻¹[(2π|ξ|)^{d−2} (2πi⟨ξ, e⟩)^j K] = λ ∂_e^j(⟨x, m⟩ |x|^{−d})`, `λ = 2^{d−2} Γ(d/2)²`, as tempered
distributions. With `e` the real axis, `∂₀^j w` is a coordinate of `(−1)^j j! x^{−(j+1)}`, so this is
`τₙ[x^{−k}] = ((−1)^{k−1} λₙ/(k−1)!) ∂₀^{k−1}(x̄/|x|^{n+1}) = P^{(−k)}` for `1 ≤ k ≤ n`, every `n`. -/
theorem integral_fourierMultiplier_innerNormSqInvDeriv (e m : V) {j : ℕ}
    (hj : (j : ℝ) + 1 < Module.finrank ℝ V) (φ : 𝓢(V, ℂ)) :
    (∫ x, innerNormSqInvDeriv e m j x * 𝓕 (⇑φ) x =
      ∫ ξ, (-I * ((π ^ (1 - Module.finrank ℝ V / 2 : ℝ) * Real.Gamma (Module.finrank ℝ V / 2) : ℝ) : ℂ)) *
        (2 * π * I * ⟪ξ, e⟫_ℝ) ^ j * ((⟪ξ, m⟫_ℝ * ‖ξ‖ ^ (-(Module.finrank ℝ V : ℝ)) : ℝ) : ℂ) * φ ξ) ∧
    ∫ ξ, ((2 * π * ‖ξ‖) ^ (Module.finrank ℝ V - 2 : ℝ) : ℝ) •
        ((-I * ((π ^ (1 - Module.finrank ℝ V / 2 : ℝ) * Real.Gamma (Module.finrank ℝ V / 2) : ℝ) : ℂ)) *
          (2 * π * I * ⟪ξ, e⟫_ℝ) ^ j * ((⟪ξ, m⟫_ℝ * ‖ξ‖ ^ (-(Module.finrank ℝ V : ℝ)) : ℝ) : ℂ) *
            𝓕⁻ (⇑φ) ξ) =
      ((2 ^ (Module.finrank ℝ V - 2 : ℝ) * Real.Gamma (Module.finrank ℝ V / 2) ^ 2 : ℝ) : ℂ) * (-1) ^ j *
        ∫ x, (⟪x, m⟫_ℝ * ‖x‖ ^ (-(Module.finrank ℝ V : ℝ))) •
          ((fun ψ : 𝓢(V, ℂ) => ∂_{e} ψ)^[j] φ) x := by
  have hd : 2 ≤ Module.finrank ℝ V := by
    have : (1 : ℝ) < Module.finrank ℝ V := by have : (0 : ℝ) ≤ j := Nat.cast_nonneg j; linarith
    exact_mod_cast this
  obtain ⟨h1, h2⟩ := integral_fourierMultiplier_innerNormSqInvDeriv_distrib e m j hd φ
  refine ⟨?_, h2⟩
  have hF : ∀ x, 𝓕 (⇑φ) x = (𝓕 φ : 𝓢(V, ℂ)) x := fun x => by rw [SchwartzMap.fourier_coe]
  simp_rw [hF]
  rw [integral_innerNormSqInvDeriv_mul e m hj (𝓕 φ), h1]

end NegativePowers

/-! ## Off the origin -/

section OffOrigin

open scoped ContDiff Topology

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The iterated directional derivatives `∂_e^j u` of `u(x) = ⟨x, m⟩ |x|^{−s}`. -/
def innerNormRpowDeriv (s : ℝ) (e m : V) : ℕ → V → ℂ
  | 0 => fun x => ((⟪x, m⟫_ℝ * ‖x‖ ^ (-s) : ℝ) : ℂ)
  | j + 1 => fun x => fderiv ℝ (innerNormRpowDeriv s e m j) x e

omit [FiniteDimensional ℝ V] in
theorem contDiffOn_innerNormRpowDeriv (s : ℝ) (e m : V) (j : ℕ) :
    ContDiffOn ℝ ∞ (innerNormRpowDeriv s e m j) {0}ᶜ := by
  induction j with
  | zero =>
    simp only [innerNormRpowDeriv]
    refine Complex.ofRealCLM.contDiff.comp_contDiffOn ?_
    refine ((contDiff_id.inner ℝ contDiff_const).contDiffOn).mul ?_
    intro x hx
    have hx0 : x ≠ 0 := by simpa using hx
    exact ((contDiffAt_norm ℝ hx0).rpow_const_of_ne (norm_ne_zero_iff.2 hx0)).contDiffWithinAt
  | succ j ih =>
    simp only [innerNormRpowDeriv]
    exact ((ih.fderiv_of_isOpen isOpen_compl_singleton (by simp)).clm_apply contDiffOn_const)

omit [FiniteDimensional ℝ V] in
theorem differentiableAt_innerNormRpowDeriv (s : ℝ) (e m : V) (j : ℕ) {x : V} (hx : x ≠ 0) :
    DifferentiableAt ℝ (innerNormRpowDeriv s e m j) x :=
  ((contDiffOn_innerNormRpowDeriv s e m j).contDiffAt
    (isOpen_compl_singleton.mem_nhds hx)).differentiableAt (by simp)

omit [FiniteDimensional ℝ V] in
/-- `∂_e^j u` is homogeneous of degree `1 − s − j` off `0`. -/
theorem innerNormRpowDeriv_smul (s : ℝ) (e m : V) (j : ℕ) {t : ℝ} (ht : 0 < t) {x : V}
    (hx : x ≠ 0) :
    innerNormRpowDeriv s e m j (t • x) = ((t ^ (1 - s - j) : ℝ) : ℂ) * innerNormRpowDeriv s e m j x := by
  induction j generalizing x with
  | zero =>
    simp only [innerNormRpowDeriv, inner_smul_left, norm_smul, Real.norm_of_nonneg ht.le,
      RCLike.conj_to_real, CharP.cast_eq_zero, sub_zero]
    rw [Real.mul_rpow ht.le (norm_nonneg _), Real.rpow_sub ht, Real.rpow_one, Real.rpow_neg ht.le]
    push_cast
    have : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    field_simp
  | succ j ih =>
    have htx : t • x ≠ 0 := smul_ne_zero ht.ne' hx
    have hev : (fun y => innerNormRpowDeriv s e m j (t • y)) =ᶠ[𝓝 x]
        fun y => ((t ^ (1 - s - j) : ℝ) : ℂ) * innerNormRpowDeriv s e m j y := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
      exact ih hy
    have h1 : HasFDerivAt (fun y => innerNormRpowDeriv s e m j (t • y))
        ((fderiv ℝ (innerNormRpowDeriv s e m j) (t • x)).comp (t • ContinuousLinearMap.id ℝ V)) x :=
      (differentiableAt_innerNormRpowDeriv s e m j htx).hasFDerivAt.comp x
        ((hasFDerivAt_id x).const_smul t)
    have h2 := hev.fderiv_eq (𝕜 := ℝ)
    rw [h1.fderiv, fderiv_const_mul (differentiableAt_innerNormRpowDeriv s e m j hx)] at h2
    have h3 := congrArg (fun L => L e) h2
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, map_smul] at h3
    simp only [innerNormRpowDeriv]
    have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    have hp : ((t ^ (1 - s - ((j + 1 : ℕ) : ℝ)) : ℝ) : ℂ) = ((t ^ (1 - s - j) : ℝ) : ℂ) / t := by
      rw [← Complex.ofReal_div, show 1 - s - ((j + 1 : ℕ) : ℝ) = (1 - s - j) - 1 by push_cast; ring,
        Real.rpow_sub_one ht.ne']
    rw [hp]
    rw [Complex.real_smul] at h3
    field_simp
    linear_combination h3

/-- `|∂_e^j u(x)| ≤ C |x|^{1−s−j}` off `0`. -/
theorem exists_norm_innerNormRpowDeriv_le (s : ℝ) (e m : V) (j : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ x : V, x ≠ 0 → ‖innerNormRpowDeriv s e m j x‖ ≤ C * ‖x‖ ^ (1 - s - j) := by
  have hK : IsCompact (Metric.sphere (0 : V) 1) := isCompact_sphere 0 1
  have hc : ContinuousOn (innerNormRpowDeriv s e m j) (Metric.sphere (0 : V) 1) :=
    (contDiffOn_innerNormRpowDeriv s e m j).continuousOn.mono fun y hy => by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      intro h0; rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hy; exact zero_ne_one hy
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc
  refine ⟨max C 0, le_max_right _ _, fun x hx => ?_⟩
  have hn := norm_pos_iff.2 hx
  set u : V := ‖x‖⁻¹ • x with hu
  have hu1 : u ∈ Metric.sphere (0 : V) 1 := by
    rw [mem_sphere_zero_iff_norm, hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have hu0 : u ≠ 0 := by
    intro h0; rw [h0] at hu1; simp at hu1
  have hxu : x = ‖x‖ • u := by rw [hu, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  rw [hxu, innerNormRpowDeriv_smul s e m j hn hu0, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), norm_smul, norm_norm, mem_sphere_zero_iff_norm.1 hu1, mul_one,
    mul_comm]
  exact mul_le_mul_of_nonneg_right ((hC u hu1).trans (le_max_left _ _)) (by positivity)

variable [MeasurableSpace V] [BorelSpace V]

/-- **Integration by parts against test functions vanishing near `0`**: for `f` differentiable off
`0` with `f` and `∂_v f` bounded on `{‖x‖ ≥ r}`, and `ψ` Schwartz vanishing on `{‖x‖ < r}`,
`∫ f ∂_v ψ = −∫ (∂_v f) ψ`. -/
theorem integral_mul_fderiv_eq_neg_of_eq_zero_near {f : V → ℂ} {v : V} {r C : ℝ} (hr : 0 < r)
    (hdiff : ∀ x ≠ 0, DifferentiableAt ℝ f x) (hb : ∀ x : V, r ≤ ‖x‖ → ‖f x‖ ≤ C)
    (hb' : ∀ x : V, r ≤ ‖x‖ → ‖fderiv ℝ f x v‖ ≤ C) (ψ : 𝓢(V, ℂ))
    (hψ : ∀ x : V, ‖x‖ < r → ψ x = 0) :
    ∫ x, f x * fderiv ℝ (⇑ψ) x v = -∫ x, fderiv ℝ f x v * ψ x := by
  have hψ' : ∀ x : V, ‖x‖ < r → fderiv ℝ (⇑ψ) x = 0 := fun x hx => by
    have hev : (⇑ψ) =ᶠ[𝓝 x] fun _ => (0 : ℂ) := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
      exact hψ y hy
    rw [hev.fderiv_eq]; simp
  have hfm : AEStronglyMeasurable f volume := by
    by_cases hV : Nontrivial V
    · have hc : ContinuousOn f {0}ᶜ := fun x hx => (hdiff x hx).continuousAt.continuousWithinAt
      have := hc.aestronglyMeasurable (μ := volume) (measurableSet_singleton 0).compl
      rwa [restrict_compl_singleton] at this
    · have : Subsingleton V := not_nontrivial_iff_subsingleton.1 hV
      exact (continuous_of_const fun x y => by rw [Subsingleton.elim x y]).aestronglyMeasurable
  have hf'm : AEStronglyMeasurable (fun x => fderiv ℝ f x v) volume :=
    (measurable_fderiv_apply_const ℝ f v).aestronglyMeasurable
  set ψ' : 𝓢(V, ℂ) := LineDeriv.lineDerivOp v ψ with hψ'def
  have hψ'x : ∀ x, fderiv ℝ (⇑ψ) x v = ψ' x := fun x =>
    (SchwartzMap.lineDerivOp_apply_eq_fderiv v ψ x).symm
  have b1 : ∀ x, ‖fderiv ℝ f x v * ψ x‖ ≤ C * ‖ψ x‖ := fun x => by
    by_cases hx : r ≤ ‖x‖
    · rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hb' x hx) (norm_nonneg _)
    · rw [hψ x (not_le.1 hx)]; simp
  have b2 : ∀ x, ‖f x * fderiv ℝ (⇑ψ) x v‖ ≤ C * ‖ψ' x‖ := fun x => by
    by_cases hx : r ≤ ‖x‖
    · rw [norm_mul, hψ'x]; exact mul_le_mul_of_nonneg_right (hb x hx) (norm_nonneg _)
    · rw [← hψ'x, hψ' x (not_le.1 hx)]; simp
  have b3 : ∀ x, ‖f x * ψ x‖ ≤ C * ‖ψ x‖ := fun x => by
    by_cases hx : r ≤ ‖x‖
    · rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hb x hx) (norm_nonneg _)
    · rw [hψ x (not_le.1 hx)]; simp
  have hψc : Continuous fun x => fderiv ℝ (⇑ψ) x v := by
    simp_rw [hψ'x]; exact ψ'.continuous
  refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((ψ.integrable.norm.const_mul C).mono' (hf'm.mul ψ.continuous.aestronglyMeasurable)
      (Eventually.of_forall b1))
    ((ψ'.integrable.norm.const_mul C).mono' (hfm.mul hψc.aestronglyMeasurable)
      (Eventually.of_forall b2))
    ((ψ.integrable.norm.const_mul C).mono' (hfm.mul ψ.continuous.aestronglyMeasurable)
      (Eventually.of_forall b3)) (fun x hx => hdiff x ?_) (fun x _ => ψ.differentiableAt)
  intro h0
  have hsub : Function.support (⇑ψ) ⊆ {x : V | r ≤ ‖x‖} := fun y hy => by
    by_contra hc
    exact hy (hψ y (by simpa using hc))
  have := closure_minimal hsub (isClosed_le continuous_const continuous_norm) hx
  simp only [Set.mem_ofPred_eq, h0, norm_zero] at this
  linarith

open LineDeriv in
/-- Off the origin `∂_e^j u` is the distributional derivative: `∫ u ∂_e^j χ = (−1)^j ∫ ∂_e^j u · χ`
for Schwartz `χ` vanishing on `{‖x‖ < r}`, `s ≥ 1`. -/
theorem integral_innerNormRpowDeriv_mul_of_eq_zero_near {s : ℝ} (hs : 1 ≤ s) (e m : V) (j : ℕ)
    {r : ℝ} (hr : 0 < r) (χ : 𝓢(V, ℂ)) (hχ : ∀ x : V, ‖x‖ < r → χ x = 0) :
    ∫ x, innerNormRpowDeriv s e m 0 x * ((fun ψ : 𝓢(V, ℂ) => ∂_{e} ψ)^[j] χ) x =
      (-1) ^ j * ∫ x, innerNormRpowDeriv s e m j x * χ x := by
  induction j generalizing χ with
  | zero => simp
  | succ j ih =>
    have hχ' : ∀ x : V, ‖x‖ < r → (∂_{e} χ) x = 0 := fun x hx => by
      rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
      have hev : (⇑χ) =ᶠ[𝓝 x] fun _ => (0 : ℂ) := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
        exact hχ y hy
      rw [hev.fderiv_eq]; simp
    rw [Function.iterate_succ_apply, ih (∂_{e} χ) hχ']
    obtain ⟨C₁, hC₁0, hC₁⟩ := exists_norm_innerNormRpowDeriv_le s e m j
    obtain ⟨C₂, hC₂0, hC₂⟩ := exists_norm_innerNormRpowDeriv_le s e m (j + 1)
    have hbd : ∀ (C : ℝ) (k : ℕ), 0 ≤ C → ∀ x : V, r ≤ ‖x‖ →
        C * ‖x‖ ^ (1 - s - k) ≤ C * r ^ (1 - s - k) := fun C k hC x hx =>
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hr hx (by
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith)) hC
    have hibp := integral_mul_fderiv_eq_neg_of_eq_zero_near (f := innerNormRpowDeriv s e m j) (v := e)
      (C := max (C₁ * r ^ (1 - s - j)) (C₂ * r ^ (1 - s - ((j + 1 : ℕ) : ℝ)))) hr
      (fun x hx => differentiableAt_innerNormRpowDeriv s e m j hx)
      (fun x hx => by
        have hx0 : x ≠ 0 := by intro h0; rw [h0, norm_zero] at hx; linarith
        exact ((hC₁ x hx0).trans (hbd C₁ j hC₁0 x hx)).trans (le_max_left _ _))
      (fun x hx => by
        have hx0 : x ≠ 0 := by intro h0; rw [h0, norm_zero] at hx; linarith
        exact ((hC₂ x hx0).trans (hbd C₂ (j + 1) hC₂0 x hx)).trans (le_max_right _ _)) χ hχ
    have hψ : ∀ x, fderiv ℝ (⇑χ) x e = (∂_{e} χ) x := fun x =>
      (SchwartzMap.lineDerivOp_apply_eq_fderiv e χ x).symm
    simp only [hψ] at hibp
    have hdef : innerNormRpowDeriv s e m (j + 1) = fun x => fderiv ℝ (innerNormRpowDeriv s e m j) x e :=
      rfl
    rw [hdef, hibp]
    ring

open LineDeriv Complex in
/-- **Theorem 4.4 off the origin** [DDG23, (3.1)–(3.3), Theorem 4.4, `ℓ = −k`], `k = j + 1 < d`: tested
against Schwartz `φ` vanishing near `0`, `F⁻¹[(2π|ξ|)^{d−2} (2πi⟨ξ, e⟩)^j K]` is the function
`λ ∂_e^j(⟨x, m⟩ |x|^{−d})`, `λ = 2^{d−2} Γ(d/2)²`; with `e` the real axis and `d = n + 1`, the coordinate
of `P^{(−k)}`, as the source has it. -/
theorem integral_fourierMultiplier_innerNormSqInvDeriv_of_eq_zero_near (e m : V) {j : ℕ}
    (hj : (j : ℝ) + 1 < Module.finrank ℝ V) {r : ℝ} (hr : 0 < r) (φ : 𝓢(V, ℂ))
    (hφ : ∀ x : V, ‖x‖ < r → φ x = 0) :
    ∫ ξ, ((2 * π * ‖ξ‖) ^ (Module.finrank ℝ V - 2 : ℝ) : ℝ) •
        ((-I * ((π ^ (1 - Module.finrank ℝ V / 2 : ℝ) * Real.Gamma (Module.finrank ℝ V / 2) : ℝ) : ℂ)) *
          (2 * π * I * ⟪ξ, e⟫_ℝ) ^ j * ((⟪ξ, m⟫_ℝ * ‖ξ‖ ^ (-(Module.finrank ℝ V : ℝ)) : ℝ) : ℂ) *
            𝓕⁻ (⇑φ) ξ) =
      ((2 ^ (Module.finrank ℝ V - 2 : ℝ) * Real.Gamma (Module.finrank ℝ V / 2) ^ 2 : ℝ) : ℂ) *
        ∫ x, innerNormRpowDeriv (Module.finrank ℝ V) e m j x * φ x := by
  rw [(integral_fourierMultiplier_innerNormSqInvDeriv e m hj φ).2]
  have hd1 : (1 : ℝ) ≤ Module.finrank ℝ V := by
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j; linarith
  have h := integral_innerNormRpowDeriv_mul_of_eq_zero_near hd1 e m j hr φ hφ
  have hw : ∀ x : V, (⟪x, m⟫_ℝ * ‖x‖ ^ (-(Module.finrank ℝ V : ℝ))) •
      ((fun ψ : 𝓢(V, ℂ) => ∂_{e} ψ)^[j] φ) x =
      innerNormRpowDeriv (Module.finrank ℝ V) e m 0 x * ((fun ψ : 𝓢(V, ℂ) => ∂_{e} ψ)^[j] φ) x :=
    fun x => by simp [innerNormRpowDeriv, Complex.real_smul]
  simp_rw [hw]
  rw [h]
  have hm1 : ((-1 : ℂ) ^ j) * ((-1) ^ j) = 1 := by rw [← mul_pow]; norm_num
  linear_combination (((2 ^ (Module.finrank ℝ V - 2 : ℝ) * Real.Gamma (Module.finrank ℝ V / 2) ^ 2 : ℝ) : ℂ) *
    ∫ x, innerNormRpowDeriv (Module.finrank ℝ V) e m j x * φ x) * hm1

end OffOrigin

end ClassicalAnalysis
