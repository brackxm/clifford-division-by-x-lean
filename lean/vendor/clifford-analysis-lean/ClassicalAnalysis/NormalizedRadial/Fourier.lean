/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Fourier.SignumFourier
public import ClassicalAnalysis.Fourier.UnitaryFourier
public import ClassicalAnalysis.SpecialFunctions.ComplexPochhammer
public import ClassicalAnalysis.DistributionTheory.BumpSchwartz
public import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-!
# The normalized distributions `T*_λ`, `U*_λ` and their Fourier transforms

[BDeS04b, §§3–6]. On a finite-dimensional real inner product space `V` of dimension `d ≥ 1`, with
mathlib's Fourier transform `𝓕φ(ξ) = ∫ e^{−2πi⟨x, ξ⟩} φ(x) dx` (the source's), the normalized
radial distributions

`T*_s = π^{(s+d)/2}/Γ((s+d)/2) Fp r^s`,  `U*_s = π^{(s+d+1)/2}/Γ((s+d+1)/2) Fp r^s ω`,

are built as tempered distributions for every complex `s`, entire in `s`. For `Re s > −d` they are the
locally integrable functions; for `Re s ≤ −d` they are defined through the Fourier transform,
`T*_s = T*_{−s−d} ∘ 𝓕⁻` and `U*_s = −i U*_{−s−d} ∘ 𝓕⁻`, the two branches agreeing on the strip
`−d < Re s < 0` by Riesz's formulas (`ClassicalAnalysis/Fourier/RieszFourier.lean`) and the identity theorem.
`U*_s` is taken in a direction `v`, `⟨U*_s, φ⟩_v` with the weight `⟨ω, v⟩`; its coordinates are
`v = eⱼ`. That these are the source's normalizations of the finite parts of [BDS04] is
`ClassicalAnalysis/NormalizedRadial/FinitePart.lean`.

* `weightCLM`, `radialPowerFunctional`, `radialDirFunctional` — `φ ↦ ∫ w φ` for `|w| ≤ C|x|^σ`,
  `σ > −d`, continuous on `𝓢`; `differentiableOn_integral_cpow_mul` — holomorphy in the exponent;
* `tStar`, `uStar`, `differentiable_tStar`, `differentiable_uStar` — **`λ ↦ T*_λ`, `U*_λ` are entire
  mappings into `S'`**;
* `tStar_neg_finrank_sub_two_mul`, `uStar_neg_finrank_sub_two_mul_sub_one` — the values
  `T*_{−d−2l} = π^{d/2−l}/(2^{2l}Γ(d/2+l)) (−Δ)ˡδ` and
  `U*_{−d−2l−1} = −π^{d/2−l}/(2^{2l+1}Γ(d/2+l+1)) ∂^{2l+1}δ`;
* `innerCoordMul_tStar`, `innerCoordMul_uStar_comm`, `sum_innerCoordMul_uStar` — **Lemma 3.3**;
  `lineDerivOp_tStar`, `lineDerivOp_uStar_comm`, `sum_lineDerivOp_uStar` — **Lemma 3.4**, through the
  Fourier transform; `sum_innerCoordMul_lineDerivOp_tStar`, `sum_innerCoordMul_lineDerivOp_uStar`,
  `angularMomentum_tStar`, `sum_angularMomentum_uStar`, `angularMomentum_uStar_trivector` —
  **Lemma 3.5**, algebraically from Lemmas 3.3–3.4 and the Leibniz rule `lineDerivOp_innerCoordMul`;
* `fourier_tStar`, `fourier_uStar` — **Proposition 4.1**, `F[T*_λ] = T*_{−λ−d}`,
  `F[U*_λ] = −i U*_{−λ−d}`; `integral_norm_pow_mul_fourier_eq`, `neg_lineDerivOp_fourier_apply_zero`,
  `neg_one_pow_mul_iterate_laplacian_fourier_apply_zero` — `F[T_{2l}]`, `F[∂δ]`, `F[∂^{2l}δ]`;
  `integral_inner_div_norm_mul_fourier` — **Example 1**;
* `temperedConvolve` (`(T ∗ f)(y) = ⟨T, f(y − ·)⟩`) and the four convolution kernels of §5:
  `temperedConvolve_uStar_neg_finrank_sub_one` (`∂`), `temperedConvolve_tStar_neg_finrank_sub_two`
  (`−Δ`), `temperedConvolve_uStar_neg_finrank` (`H`, symbol `iξ`),
  `temperedConvolve_tStar_neg_finrank_sub_one` (`H∂`, symbol `2πρ`), `fourier_neg_laplacian`;
* `eulerSchwartz`, `angularSchwartz` and their symbols — **Proposition 5.1**; `radialDerivFun`,
  `fourier_radialDerivFun`, `fourier_inner_div_norm_mul`, `fourier_inner_div_norm_mul_angularSchwartz` —
  **Proposition 5.2**;
* `rieszStar`, `fourier_rieszStar`, `rieszStar_neg_two_mul`, `neg_lineDerivOp_rieszStar`,
  `uStar_one_sub_finrank_apply`, `sum_lineDerivOp_uStar_one_sub_finrank`, `tStar_neg_finrank` —
  the kernels of Riesz and Horváth and the fundamental solution of §6;
* `rieszFourierSchwartz`, `rieszFourierSchwartz_eq_unitaryFourier` (`F′ = (2π)^{−d/2} F`),
  `rieszStar_rieszFourierSchwartz` — §6's `F[R_α] = (2π)^{−m} ρ^{−α}` with
  Riesz's transform `F′[f](ξ) = (2π)^{−d} ∫ f(x) e^{−i⟨x, ξ⟩} dx`, the one §6 uses;
* `not_forall_iterate_laplacian_fourier_printed`, `not_forall_fourier_neg_laplacian_printed` —
  two printed constants refuted, with the smooth bumps `bumpSchwartz` as witnesses.

Clifford-free: Clifford-valued identities are read through their scalar, vector, bivector and
trivector coordinates. See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter Topology Module
open scoped SchwartzMap FourierTransform InnerProductSpace LineDeriv Laplacian

namespace ClassicalAnalysis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-! ## Weights `|x|^σ` against Schwartz functions -/

/-- `‖(r : ℂ)^s‖ ≤ r^{Re s}` for `r ≥ 0`. -/
theorem norm_ofReal_cpow_le {r : ℝ} (hr : 0 ≤ r) (s : ℂ) : ‖(r : ℂ) ^ s‖ ≤ r ^ s.re := by
  have h := Complex.norm_cpow_le (r : ℂ) s
  rwa [Complex.arg_ofReal_of_nonneg hr, zero_mul, Real.exp_zero, div_one,
    Complex.norm_of_nonneg hr] at h

/-- `|x|^σ (1 + |x|)^{−k}` is integrable for `σ > −d` and `k > d + max σ 0`. -/
theorem integrable_norm_rpow_mul_one_add_rpow_neg {σ k : ℝ} (hσ : -(finrank ℝ V : ℝ) < σ)
    (hk : (finrank ℝ V : ℝ) + max σ 0 < k) :
    Integrable (fun x : V => ‖x‖ ^ σ * (1 + ‖x‖) ^ (-k)) := by
  rcases le_or_gt 0 σ with h0 | h0
  · have hi : Integrable (fun x : V => (1 + ‖x‖) ^ (-(k - σ))) :=
      integrable_one_add_norm (by rw [max_eq_left h0] at hk; linarith)
    refine hi.mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
    have h1 : 0 < 1 + ‖x‖ := by positivity
    rw [Real.norm_of_nonneg (by positivity), show -(k - σ) = σ + -k by ring, Real.rpow_add h1]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (norm_nonneg _) (by linarith [norm_nonneg x]) h0) (by positivity)
  · rw [max_eq_right h0.le] at hk
    have hg : Integrable (fun x : V => (((1 + ‖x‖) ^ (-k) : ℝ) : ℂ)) :=
      (integrable_one_add_norm (by linarith)).ofReal
    have h := integrable_norm_rpow_neg_mul (α := -σ) (by linarith) (by linarith) hg (C := 1)
      (fun x => by
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg x]) (by linarith))
    refine h.norm.congr (Eventually.of_forall fun x => ?_)
    simp only [neg_neg]
    rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- A Schwartz function is bounded by `2^k S (1 + |x|)^{−k}`, `S` a finite sup of seminorms. -/
theorem norm_le_one_add_rpow_neg_schwartz {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : 𝓢(V, F)) (k : ℕ) (x : V) :
    ‖φ x‖ ≤ 2 ^ k * (Finset.Iic (k, 0)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) φ *
      (1 + ‖x‖) ^ (-(k : ℝ)) := by
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k, 0)) le_rfl le_rfl φ x
  rw [norm_iteratedFDeriv_zero] at h
  have h1 : 0 < 1 + ‖x‖ := by positivity
  rw [Real.rpow_neg h1.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity),
    mul_comm]
  exact h

/-- `|x|^σ |φ|` is integrable for `σ > −d`, `φ` Schwartz. -/
theorem integrable_norm_rpow_mul_schwartz {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : 𝓢(V, F)) {σ : ℝ} (hσ : -(finrank ℝ V : ℝ) < σ) :
    Integrable (fun x : V => ‖x‖ ^ σ * ‖φ x‖) := by
  obtain ⟨k, hk⟩ := exists_nat_gt ((finrank ℝ V : ℝ) + max σ 0)
  have hi := (integrable_norm_rpow_mul_one_add_rpow_neg (V := V) hσ hk).mul_const
    (2 ^ k * (Finset.Iic (k, 0)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) φ)
  refine hi.mono' ((measurable_norm.pow_const σ).mul
    φ.continuous.norm.measurable).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity), mul_assoc, mul_comm ((1 + ‖x‖) ^ _)]
  exact mul_le_mul_of_nonneg_left (by
    have := norm_le_one_add_rpow_neg_schwartz φ k x
    linarith) (by positivity)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The same bound with the seminorms over `ℂ`. -/
theorem norm_le_one_add_rpow_neg_schwartz_complex (φ : 𝓢(V, ℂ)) (k : ℕ) (x : V) :
    ‖φ x‖ ≤ 2 ^ k * (Finset.Iic (k, 0)).sup (schwartzSeminormFamily ℂ V ℂ) φ *
      (1 + ‖x‖) ^ (-(k : ℝ)) := by
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (k, 0)) le_rfl le_rfl φ x
  rw [norm_iteratedFDeriv_zero] at h
  have h1 : 0 < 1 + ‖x‖ := by positivity
  rw [Real.rpow_neg h1.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity),
    mul_comm]
  exact h

/-- `w φ` is integrable for `|w(x)| ≤ C|x|^σ`, `σ > −d`, `w` a.e.-measurable, `φ` Schwartz. -/
theorem integrable_weight_mul_schwartz {w : V → ℂ} (hw : AEStronglyMeasurable w) {σ C : ℝ}
    (hσ : -(finrank ℝ V : ℝ) < σ) (hb : ∀ x, ‖w x‖ ≤ C * ‖x‖ ^ σ) (φ : 𝓢(V, ℂ)) :
    Integrable (fun x => w x * φ x) := by
  refine ((integrable_norm_rpow_mul_schwartz φ hσ).const_mul C).mono'
    (hw.mul φ.continuous.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
  rw [norm_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)

/-- **A function bounded by a sum of powers `∑ Cᵢ|x|^{σᵢ}`, `σᵢ > −d`, times a Schwartz function
is integrable.** -/
theorem integrable_mul_schwartz_of_norm_le_sum {f : V → ℂ} (hf : AEStronglyMeasurable f)
    (ψ : 𝓢(V, ℂ)) {ι : Type*} (s : Finset ι) (C σ : ι → ℝ)
    (hσ : ∀ i ∈ s, -(Module.finrank ℝ V : ℝ) < σ i)
    (hb : ∀ᵐ x, ‖f x‖ ≤ ∑ i ∈ s, C i * ‖x‖ ^ σ i) :
    Integrable fun x => f x * ψ x := by
  have hi : Integrable fun x => ∑ i ∈ s, C i * (‖x‖ ^ σ i * ‖ψ x‖) :=
    integrable_finsetSum _ fun i hi => (integrable_norm_rpow_mul_schwartz ψ (hσ i hi)).const_mul _
  refine hi.mono' (hf.mul ψ.continuous.aestronglyMeasurable) ?_
  filter_upwards [hb] with x hx
  rw [norm_mul]
  calc ‖f x‖ * ‖ψ x‖ ≤ (∑ i ∈ s, C i * ‖x‖ ^ σ i) * ‖ψ x‖ :=
        mul_le_mul_of_nonneg_right hx (norm_nonneg _)
    _ = _ := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring

/-- **Dominated convergence against Schwartz functions** with a bound by powers of `|x|`:
`|F_t(x)| ≤ ∑ Cᵢ|x|^{σᵢ}`, `σᵢ > −d`, for `0 < t ≤ 1`, `x ≠ 0`, and `F_t → f` off the origin. -/
theorem tendsto_integral_of_le_sum_rpow [Nontrivial V] {F : ℝ → V → ℝ} {f : V → ℝ}
    (ψ : 𝓢(V, ℂ)) (hF : ∀ t, Measurable (F t)) {ι : Type*} (s : Finset ι) (C σ : ι → ℝ)
    (hC : ∀ i ∈ s, 0 ≤ C i) (hσ : ∀ i ∈ s, -(Module.finrank ℝ V : ℝ) < σ i)
    (hb : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x : V, x ≠ 0 → |F t x| ≤ ∑ i ∈ s, C i * ‖x‖ ^ σ i)
    (hlim : ∀ x : V, x ≠ 0 → Tendsto (fun t => F t x) (𝓝[>] 0) (𝓝 (f x))) :
    Tendsto (fun t => ∫ x, (F t x : ℂ) * ψ x) (𝓝[>] 0) (𝓝 (∫ x, (f x : ℂ) * ψ x)) := by
  have hae : ∀ᵐ x : V, x ≠ 0 := Measure.ae_ne volume 0
  have hpos : ∀ x : V, 0 ≤ ∑ i ∈ s, C i * ‖x‖ ^ σ i := fun x =>
    Finset.sum_nonneg fun i hi => mul_nonneg (hC i hi) (by positivity)
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => ‖((∑ i ∈ s, C i * ‖x‖ ^ σ i : ℝ) : ℂ) * ψ x‖) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun t => (Complex.measurable_ofReal.comp
      (hF t)).aestronglyMeasurable.mul ψ.continuous.aestronglyMeasurable
  · filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    filter_upwards [hae] with x hx
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (hpos x)]
    gcongr
    exact hb t ht x hx
  · refine Integrable.norm (integrable_mul_schwartz_of_norm_le_sum ?_ ψ s C σ hσ
      (Eventually.of_forall fun x => ?_))
    · exact (Complex.measurable_ofReal.comp (Finset.measurable_sum _ fun i _ =>
        (measurable_norm.pow_const _).const_mul _)).aestronglyMeasurable
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hpos x)]
  · filter_upwards [hae] with x hx
    exact ((Complex.continuous_ofReal.tendsto _).comp (hlim x hx)).mul_const _

/-- **The weighted integral as a tempered functional**: `φ ↦ ∫ w φ` for `|w(x)| ≤ C|x|^σ`,
`σ > −d`, continuous on the Schwartz space. -/
def weightCLM {w : V → ℂ} (hw : AEStronglyMeasurable w) {σ C : ℝ}
    (hσ : -(finrank ℝ V : ℝ) < σ) (hb : ∀ x, ‖w x‖ ≤ C * ‖x‖ ^ σ) : 𝓢(V, ℂ) →L[ℂ] ℂ :=
  SchwartzMap.mkCLMtoNormedSpace (fun φ => ∫ x, w x * φ x)
    (fun φ ψ => by
      simp only [add_apply, mul_add]
      exact integral_add (integrable_weight_mul_schwartz hw hσ hb φ)
        (integrable_weight_mul_schwartz hw hσ hb ψ))
    (fun c φ => by
      simp only [smul_apply, smul_eq_mul, RingHom.id_apply]
      rw [← integral_const_mul]
      congr 1; funext x; ring)
    (by
      obtain ⟨k, hk⟩ := exists_nat_gt ((finrank ℝ V : ℝ) + max σ 0)
      have hi := integrable_norm_rpow_mul_one_add_rpow_neg (V := V) hσ hk
      refine ⟨Finset.Iic (k, 0), |C| * 2 ^ k * ∫ x : V, ‖x‖ ^ σ * (1 + ‖x‖) ^ (-(k : ℝ)),
        by positivity, fun φ => ?_⟩
      set S := (Finset.Iic (k, 0)).sup (schwartzSeminormFamily ℂ V ℂ) φ
      have hS : 0 ≤ S := apply_nonneg _ _
      refine (norm_integral_le_of_norm_le ((hi.const_mul (|C| * 2 ^ k * S))) (Eventually.of_forall
        fun x => ?_)).trans (le_of_eq ?_)
      · rw [norm_mul]
        have h1 := hb x
        have h2 := norm_le_one_add_rpow_neg_schwartz_complex φ k x
        have hC : C * ‖x‖ ^ σ ≤ |C| * ‖x‖ ^ σ :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
        calc ‖w x‖ * ‖φ x‖ ≤ (|C| * ‖x‖ ^ σ) * (2 ^ k * S * (1 + ‖x‖) ^ (-(k : ℝ))) :=
              mul_le_mul (h1.trans hC) h2 (norm_nonneg _) (by positivity)
          _ = |C| * 2 ^ k * S * (‖x‖ ^ σ * (1 + ‖x‖) ^ (-(k : ℝ))) := by ring
      · rw [integral_const_mul]; ring)

theorem weightCLM_apply {w : V → ℂ} (hw : AEStronglyMeasurable w) {σ C : ℝ}
    (hσ : -(finrank ℝ V : ℝ) < σ) (hb : ∀ x, ‖w x‖ ≤ C * ‖x‖ ^ σ) (φ : 𝓢(V, ℂ)) :
    weightCLM hw hσ hb φ = ∫ x, w x * φ x := rfl

/-! ## Holomorphy in the exponent -/

/-- `r^σ ≤ r^a + r^b` for `a ≤ σ ≤ b`, `r > 0`. -/
theorem rpow_le_rpow_add_rpow_of_le {r a b σ : ℝ} (hr : 0 < r) (ha : a ≤ σ) (hb : σ ≤ b) :
    r ^ σ ≤ r ^ a + r ^ b := by
  rcases le_total r 1 with h | h
  · have := Real.rpow_le_rpow_of_exponent_ge hr h ha
    linarith [Real.rpow_nonneg hr.le b]
  · have := Real.rpow_le_rpow_of_exponent_le h hb
    linarith [Real.rpow_nonneg hr.le a]

/-- `|log r| ≤ (r^δ + r^{−δ})/δ`, `r, δ > 0`. -/
theorem abs_log_le_rpow_add_rpow_neg {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) :
    |Real.log r| ≤ (r ^ δ + r ^ (-δ)) / δ := by
  have h1 : 0 ≤ r ^ (-δ) / δ := by positivity
  have h2 : 0 ≤ r ^ δ / δ := by positivity
  rw [add_div]
  rcases le_total 1 r with h | h
  · rw [abs_of_nonneg (Real.log_nonneg h)]
    linarith [Real.log_le_rpow_div hr.le hδ]
  · rw [abs_of_nonpos (Real.log_nonpos hr.le h), ← Real.log_inv]
    have := Real.log_le_rpow_div (inv_nonneg.2 hr.le) hδ
    rw [Real.inv_rpow hr.le, ← Real.rpow_neg hr.le] at this
    linarith

/-- **The derivative in the exponent**: for `g` with `|x|^σ |g|` integrable for every `σ > a`,
`d/ds ∫ |x|^s g(x) dx = ∫ |x|^s log|x| g(x) dx` at `Re s > a`; `dim V ≥ 1`. -/
theorem hasDerivAt_integral_cpow_mul (hV : 0 < finrank ℝ V) {g : V → ℂ}
    (hgm : AEStronglyMeasurable g) {a : ℝ}
    (hg : ∀ σ, a < σ → Integrable (fun x => ‖x‖ ^ σ * ‖g x‖)) {s0 : ℂ} (hs0 : a < s0.re) :
    HasDerivAt (fun s : ℂ => ∫ x, (‖x‖ : ℂ) ^ s * g x)
      (∫ x, (‖x‖ : ℂ) ^ s0 * Complex.log ‖x‖ * g x) s0 := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos hV
  have hae : ∀ᵐ x : V, x ≠ 0 := by rw [ae_iff]; simp
  set ε := (s0.re - a) / 4 with hε
  have hε0 : 0 < ε := by simp only [hε]; linarith
  have hmeas : ∀ s : ℂ, AEStronglyMeasurable (fun x : V => (‖x‖ : ℂ) ^ s * g x) := fun s =>
    ((Complex.continuous_ofReal.comp continuous_norm).measurable.pow_const s).aestronglyMeasurable.mul
      hgm
  have hint : ∀ s : ℂ, a < s.re → Integrable (fun x : V => (‖x‖ : ℂ) ^ s * g x) := fun s hs =>
    (hg s.re hs).mono' (hmeas s) (Eventually.of_forall fun x => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (norm_ofReal_cpow_le (norm_nonneg x) s) (norm_nonneg _))
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun s x => (‖x‖ : ℂ) ^ s * g x)
    (F' := fun s x => (‖x‖ : ℂ) ^ s * Complex.log ‖x‖ * g x) (x₀ := s0)
    (bound := fun x => (2 / ε) * ((‖x‖ ^ (s0.re - 2 * ε) + ‖x‖ ^ (s0.re + 2 * ε)) * ‖g x‖))
    (Metric.ball_mem_nhds s0 hε0) (Eventually.of_forall fun s => hmeas s) (hint s0 hs0)
    (((((Complex.continuous_ofReal.comp continuous_norm).measurable.pow_const s0).mul
      ((Complex.continuous_ofReal.comp continuous_norm).measurable.clog)).aestronglyMeasurable).mul hgm)
    ?bound ?bint ?diff
  · exact key.2
  case bound =>
    filter_upwards [hae] with x hx s hs
    have hxp : 0 < ‖x‖ := norm_pos_iff.2 hx
    rw [Metric.mem_ball, Complex.dist_eq] at hs
    have hre : |s.re - s0.re| < ε := by
      have := Complex.abs_re_le_norm (s - s0)
      rw [Complex.sub_re] at this
      linarith
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hxp, ← Complex.ofReal_log hxp.le,
      Complex.norm_real, Real.norm_eq_abs]
    have hlog := abs_log_le_rpow_add_rpow_neg hxp hε0
    have e1 : ‖x‖ ^ s.re * ((‖x‖ ^ ε + ‖x‖ ^ (-ε)) / ε) =
        (‖x‖ ^ (s.re + ε) + ‖x‖ ^ (s.re - ε)) / ε := by
      rw [Real.rpow_add hxp, Real.rpow_sub hxp, Real.rpow_neg hxp.le]
      field_simp
    have b1 := rpow_le_rpow_add_rpow_of_le hxp (a := s0.re - 2 * ε) (b := s0.re + 2 * ε)
      (σ := s.re + ε) (by linarith [abs_lt.1 hre]) (by linarith [abs_lt.1 hre])
    have b2 := rpow_le_rpow_add_rpow_of_le hxp (a := s0.re - 2 * ε) (b := s0.re + 2 * ε)
      (σ := s.re - ε) (by linarith [abs_lt.1 hre]) (by linarith [abs_lt.1 hre])
    calc ‖x‖ ^ s.re * |Real.log ‖x‖| * ‖g x‖
        ≤ ‖x‖ ^ s.re * ((‖x‖ ^ ε + ‖x‖ ^ (-ε)) / ε) * ‖g x‖ := by gcongr
      _ = (‖x‖ ^ (s.re + ε) + ‖x‖ ^ (s.re - ε)) / ε * ‖g x‖ := by rw [e1]
      _ ≤ (2 * (‖x‖ ^ (s0.re - 2 * ε) + ‖x‖ ^ (s0.re + 2 * ε))) / ε * ‖g x‖ := by gcongr; linarith
      _ = 2 / ε * ((‖x‖ ^ (s0.re - 2 * ε) + ‖x‖ ^ (s0.re + 2 * ε)) * ‖g x‖) := by ring
  case bint =>
    refine Integrable.const_mul ?_ _
    simp_rw [add_mul]
    exact (hg _ (by linarith)).add (hg _ (by linarith))
  case diff =>
    filter_upwards [hae] with x hx s _
    have hx0 : ((‖x‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hx)
    exact (Complex.hasStrictDerivAt_const_cpow (Or.inl hx0)).hasDerivAt.mul_const (g x)

/-- **Holomorphy in the exponent**: for `g` with `|x|^σ |g|` integrable for every `σ > a`,
`s ↦ ∫ |x|^s g(x) dx` is holomorphic on `Re s > a`; `dim V ≥ 1`. -/
theorem differentiableOn_integral_cpow_mul (hV : 0 < finrank ℝ V) {g : V → ℂ}
    (hgm : AEStronglyMeasurable g) {a : ℝ}
    (hg : ∀ σ, a < σ → Integrable (fun x => ‖x‖ ^ σ * ‖g x‖)) :
    DifferentiableOn ℂ (fun s : ℂ => ∫ x, (‖x‖ : ℂ) ^ s * g x) {s | a < s.re} := fun _ hs0 =>
  (hasDerivAt_integral_cpow_mul hV hgm hg hs0).differentiableAt.differentiableWithinAt

/-! ## The identity theorem from a real interval -/

/-- Two entire functions equal on a real interval are equal. -/
theorem eq_of_eqOn_real_Ioo {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    {a b : ℝ} (hab : a < b) (h : ∀ x : ℝ, a < x → x < b → f x = g x) (z : ℂ) : f z = g z := by
  have hU : AnalyticOnNhd ℂ f univ := fun z _ => hf.analyticAt z
  have hV : AnalyticOnNhd ℂ g univ := fun z _ => hg.analyticAt z
  set c : ℝ := (a + b) / 2 with hc
  have hev : ∀ᶠ x : ℝ in 𝓝[≠] c, f x = g x := by
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (show a < c by linarith)
      (show c < b by linarith))] with x hx using h x hx.1 hx.2
  have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] c) (𝓝[≠] (c : ℂ)) :=
    Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin fun x hx => by
      simpa using hx
  exact hU.eqOn_of_preconnected_of_frequently_eq hV isPreconnected_univ (mem_univ (c : ℂ))
    (ht.frequently hev.frequently) (mem_univ z)

/-- Two functions holomorphic on an open preconnected set containing a real interval, equal on
that interval, are equal on the set. -/
theorem eqOn_of_eqOn_real_Ioo {U : Set ℂ} (hU : IsOpen U) (hUc : IsPreconnected U) {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U) {a b : ℝ} (hab : a < b)
    (hsub : ∀ x : ℝ, a < x → x < b → (x : ℂ) ∈ U) (h : ∀ x : ℝ, a < x → x < b → f x = g x) :
    EqOn f g U := by
  set c : ℝ := (a + b) / 2 with hc
  have hev : ∀ᶠ x : ℝ in 𝓝[≠] c, f x = g x := by
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (show a < c by linarith)
      (show c < b by linarith))] with x hx using h x hx.1 hx.2
  have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] c) (𝓝[≠] (c : ℂ)) :=
    Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin fun x hx => by
      simpa using hx
  exact (hf.analyticOnNhd hU).eqOn_of_preconnected_of_frequently_eq (hg.analyticOnNhd hU) hUc
    (hsub c (by linarith) (by linarith)) (ht.frequently hev.frequently)

/-! ## The normalizing factor and the two weights -/

variable (V) in
/-- The normalizing factor `π^{(s+d)/2}/Γ((s+d)/2)` of `T*_s`, `d = dim V`; `U*_s` has
`radialNormalizer V (s + 1)`. Entire, `1/Γ` being entire. -/
def radialNormalizer (s : ℂ) : ℂ :=
  (π : ℂ) ^ ((s + finrank ℝ V) / 2) * (Complex.Gamma ((s + finrank ℝ V) / 2))⁻¹

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem differentiable_radialNormalizer : Differentiable ℂ (radialNormalizer V) := fun s => by
  have hz : DifferentiableAt ℂ (fun s : ℂ => (s + finrank ℝ V) / 2) s :=
    (differentiableAt_id.add_const _).div_const 2
  exact (hz.const_cpow (Or.inl (by exact_mod_cast pi_ne_zero))).mul
    ((Complex.differentiable_one_div_Gamma _).comp s hz)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- `π^{(s+d)/2}/Γ((s+d)/2) ≠ 0` for `Re(s + d) > 0`. -/
theorem radialNormalizer_ne_zero_of_re_pos {s : ℂ}
    (h : 0 < (s + finrank ℝ V).re) :
    radialNormalizer V s ≠ 0 := by
  rw [radialNormalizer]
  refine mul_ne_zero ?_ (inv_ne_zero (Complex.Gamma_ne_zero_of_re_pos ?_))
  · rw [Ne, Complex.cpow_eq_zero_iff]
    exact fun h => Real.pi_ne_zero (by exact_mod_cast h.1)
  · simp only [Complex.div_ofNat_re]; linarith

theorem aestronglyMeasurable_cpow_norm (s : ℂ) :
    AEStronglyMeasurable (fun x : V => (‖x‖ : ℂ) ^ s) :=
  ((Complex.continuous_ofReal.comp continuous_norm).measurable.pow_const s).aestronglyMeasurable

theorem aestronglyMeasurable_cpow_norm_mul_inner (s : ℂ) (v : V) :
    AEStronglyMeasurable (fun x : V => (‖x‖ : ℂ) ^ s * ((⟪x, v⟫_ℝ / ‖x‖ : ℝ) : ℂ)) :=
  (aestronglyMeasurable_cpow_norm s).mul (Complex.continuous_ofReal.measurable.comp
    ((continuous_id.inner continuous_const).measurable.div measurable_norm)).aestronglyMeasurable

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem norm_cpow_norm_le (s : ℂ) (x : V) : ‖(‖x‖ : ℂ) ^ s‖ ≤ 1 * ‖x‖ ^ s.re := by
  rw [one_mul]; exact norm_ofReal_cpow_le (norm_nonneg x) s

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- `|⟨x, v⟩/|x|| ≤ |v|`. -/
theorem abs_inner_div_norm_le (x v : V) : |⟪x, v⟫_ℝ / ‖x‖| ≤ ‖v‖ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [abs_div, abs_norm, div_le_iff₀ (norm_pos_iff.2 hx)]
    exact (abs_real_inner_le_norm x v).trans (le_of_eq (mul_comm _ _))

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem norm_cpow_norm_mul_inner_le (s : ℂ) (v x : V) :
    ‖(‖x‖ : ℂ) ^ s * ((⟪x, v⟫_ℝ / ‖x‖ : ℝ) : ℂ)‖ ≤ ‖v‖ * ‖x‖ ^ s.re := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul (abs_inner_div_norm_le x v) (norm_ofReal_cpow_le (norm_nonneg x) s)
    (norm_nonneg _) (norm_nonneg _)

open Classical in
/-- `φ ↦ ∫ |x|^s φ(x) dx`, a tempered functional for `Re s > −d` (and `0` otherwise). -/
def radialPowerFunctional (s : ℂ) : 𝓢(V, ℂ) →L[ℂ] ℂ :=
  if h : -(finrank ℝ V : ℝ) < s.re then
    weightCLM (aestronglyMeasurable_cpow_norm s) h (norm_cpow_norm_le s)
  else 0

open Classical in
/-- `φ ↦ ∫ |x|^s ⟨ω, v⟩ φ(x) dx`, `ω = x/|x|`, a tempered functional for `Re s > −d`. -/
def radialDirFunctional (v : V) (s : ℂ) : 𝓢(V, ℂ) →L[ℂ] ℂ :=
  if h : -(finrank ℝ V : ℝ) < s.re then
    weightCLM (aestronglyMeasurable_cpow_norm_mul_inner s v) h (norm_cpow_norm_mul_inner_le s v)
  else 0

theorem radialPowerFunctional_apply {s : ℂ} (h : -(finrank ℝ V : ℝ) < s.re) (φ : 𝓢(V, ℂ)) :
    radialPowerFunctional s φ = ∫ x, (‖x‖ : ℂ) ^ s * φ x := by
  simp only [radialPowerFunctional, h, ↓reduceDIte, weightCLM_apply]

theorem radialDirFunctional_apply (v : V) {s : ℂ} (h : -(finrank ℝ V : ℝ) < s.re)
    (φ : 𝓢(V, ℂ)) :
    radialDirFunctional v s φ = ∫ x, (‖x‖ : ℂ) ^ s * ((⟪x, v⟫_ℝ / ‖x‖ : ℝ) : ℂ) * φ x := by
  simp only [radialDirFunctional, h, ↓reduceDIte, weightCLM_apply]

/-- `∫ |x|^s 𝓕⁻φ = ∫ |x|^s 𝓕φ`: the weight is even and `𝓕⁻φ(x) = 𝓕φ(−x)`. -/
theorem radialPowerFunctional_fourierInv (s : ℂ) (φ : 𝓢(V, ℂ)) :
    radialPowerFunctional s (𝓕⁻ φ) = radialPowerFunctional s (𝓕 φ) := by
  by_cases h : -(finrank ℝ V : ℝ) < s.re
  · rw [radialPowerFunctional_apply h, radialPowerFunctional_apply h]
    have hinv : ∀ x, (𝓕⁻ φ : 𝓢(V, ℂ)) x = (𝓕 φ : 𝓢(V, ℂ)) (-x) := fun x => by
      rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg, SchwartzMap.fourier_coe]
    simp_rw [hinv]
    have := integral_neg_eq_self (fun x : V => (‖x‖ : ℂ) ^ s * (𝓕 φ : 𝓢(V, ℂ)) x) volume
    simpa only [norm_neg] using this
  · simp only [radialPowerFunctional, h, ↓reduceDIte, zero_apply]

/-- `∫ |x|^s ⟨ω, v⟩ 𝓕⁻φ = −∫ |x|^s ⟨ω, v⟩ 𝓕φ`: the weight is odd. -/
theorem radialDirFunctional_fourierInv (v : V) (s : ℂ) (φ : 𝓢(V, ℂ)) :
    radialDirFunctional v s (𝓕⁻ φ) = -radialDirFunctional v s (𝓕 φ) := by
  by_cases h : -(finrank ℝ V : ℝ) < s.re
  · rw [radialDirFunctional_apply v h, radialDirFunctional_apply v h]
    have hinv : ∀ x, (𝓕⁻ φ : 𝓢(V, ℂ)) x = (𝓕 φ : 𝓢(V, ℂ)) (-x) := fun x => by
      rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg, SchwartzMap.fourier_coe]
    simp_rw [hinv]
    have := integral_neg_eq_self
      (fun x : V => (‖x‖ : ℂ) ^ s * ((⟪x, v⟫_ℝ / ‖x‖ : ℝ) : ℂ) * (𝓕 φ : 𝓢(V, ℂ)) x) volume
    rw [← this, ← integral_neg]
    congr 1; funext x
    simp only [norm_neg, inner_neg_left, neg_div, Complex.ofReal_neg]
    ring
  · simp only [radialDirFunctional, h, ↓reduceDIte, zero_apply, neg_zero]

/-! ## The distributions `T*_s` and `U*_s` -/

variable (V) in
open Classical in
/-- **`T*_s`** [BDeS04b, §3] as a continuous functional on `𝓢(V, ℂ)`: for `Re s > −d` the function
`π^{(s+d)/2}/Γ((s+d)/2) |x|^s`, and otherwise `T*_{−s−d} ∘ 𝓕⁻`, the second branch being the
first through the Fourier transform. -/
def tStarCLM (s : ℂ) : 𝓢(V, ℂ) →L[ℂ] ℂ :=
  if -(finrank ℝ V : ℝ) < s.re then radialNormalizer V s • radialPowerFunctional s
  else radialNormalizer V (-s - finrank ℝ V) •
    (radialPowerFunctional (-s - finrank ℝ V)).comp (FourierTransform.fourierInvCLM ℂ 𝓢(V, ℂ))

variable (V) in
open Classical in
/-- **`U*_s` in the direction `v`**, `⟨U*_s, φ⟩_v`: for `Re s > −d` the function
`π^{(s+d+1)/2}/Γ((s+d+1)/2) |x|^s ⟨ω, v⟩`, and otherwise `−i U*_{−s−d} ∘ 𝓕⁻`. -/
def uStarCLM (v : V) (s : ℂ) : 𝓢(V, ℂ) →L[ℂ] ℂ :=
  if -(finrank ℝ V : ℝ) < s.re then radialNormalizer V (s + 1) • radialDirFunctional v s
  else (-Complex.I * radialNormalizer V (-s - finrank ℝ V + 1)) •
    (radialDirFunctional v (-s - finrank ℝ V)).comp (FourierTransform.fourierInvCLM ℂ 𝓢(V, ℂ))

variable (V) in
/-- **`T*_s` as a tempered distribution** [BDeS04b, §3]. -/
def tStar (s : ℂ) : 𝓢'(V, ℂ) :=
  ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) 𝓢(V, ℂ) ℂ (tStarCLM V s)

variable (V) in
/-- **`U*_s` in the direction `v` as a tempered distribution** [BDeS04b, §3]: the component
`⟨U*_s, φ⟩_v` of the vector-valued `U*_s`, linear in `v`. -/
def uStar (v : V) (s : ℂ) : 𝓢'(V, ℂ) :=
  ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) 𝓢(V, ℂ) ℂ (uStarCLM V v s)

theorem tStar_apply_of_lt {s : ℂ} (h : -(finrank ℝ V : ℝ) < s.re) (φ : 𝓢(V, ℂ)) :
    tStar V s φ = radialNormalizer V s * radialPowerFunctional s φ := by
  change tStarCLM V s φ = _
  simp only [tStarCLM, h, ↓reduceIte]; rfl

theorem tStar_apply_of_le {s : ℂ} (h : s.re ≤ -(finrank ℝ V : ℝ)) (φ : 𝓢(V, ℂ)) :
    tStar V s φ = radialNormalizer V (-s - finrank ℝ V) *
      radialPowerFunctional (-s - finrank ℝ V) (𝓕⁻ φ) := by
  change tStarCLM V s φ = _
  simp only [tStarCLM, not_lt.2 h, ↓reduceIte]; rfl

theorem uStar_apply_of_lt (v : V) {s : ℂ} (h : -(finrank ℝ V : ℝ) < s.re) (φ : 𝓢(V, ℂ)) :
    uStar V v s φ = radialNormalizer V (s + 1) * radialDirFunctional v s φ := by
  change uStarCLM V v s φ = _
  simp only [uStarCLM, h, ↓reduceIte]; rfl

theorem uStar_apply_of_le (v : V) {s : ℂ} (h : s.re ≤ -(finrank ℝ V : ℝ)) (φ : 𝓢(V, ℂ)) :
    uStar V v s φ = -Complex.I * (radialNormalizer V (-s - finrank ℝ V + 1) *
      radialDirFunctional v (-s - finrank ℝ V) (𝓕⁻ φ)) := by
  change uStarCLM V v s φ = _
  simp only [uStarCLM, not_lt.2 h, ↓reduceIte]
  exact mul_assoc _ _ _

variable [Nontrivial V]

/-- `s ↦ ∫ |x|^s φ` is holomorphic on `Re s > −d`. -/
theorem differentiableOn_radialPowerFunctional (φ : 𝓢(V, ℂ)) :
    DifferentiableOn ℂ (fun s => radialPowerFunctional s φ) {s | -(finrank ℝ V : ℝ) < s.re} := by
  refine (differentiableOn_integral_cpow_mul Module.finrank_pos φ.continuous.aestronglyMeasurable
    fun σ hσ => integrable_norm_rpow_mul_schwartz φ hσ).congr fun s hs => ?_
  exact radialPowerFunctional_apply hs φ

/-- `s ↦ ∫ |x|^s ⟨ω, v⟩ φ` is holomorphic on `Re s > −d`. -/
theorem differentiableOn_radialDirFunctional (v : V) (φ : 𝓢(V, ℂ)) :
    DifferentiableOn ℂ (fun s => radialDirFunctional v s φ) {s | -(finrank ℝ V : ℝ) < s.re} := by
  refine (differentiableOn_integral_cpow_mul Module.finrank_pos
    (g := fun x => ((⟪x, v⟫_ℝ / ‖x‖ : ℝ) : ℂ) * φ x)
    ((Complex.continuous_ofReal.measurable.comp ((continuous_id.inner continuous_const).measurable.div
      measurable_norm)).aestronglyMeasurable.mul φ.continuous.aestronglyMeasurable)
    fun σ hσ => ?_).congr fun s hs => ?_
  · refine ((integrable_norm_rpow_mul_schwartz φ hσ).const_mul ‖v‖).mono'
      ((measurable_norm.pow_const σ).mul ((Complex.continuous_ofReal.measurable.comp
        ((continuous_id.inner continuous_const).measurable.div measurable_norm)).mul
          φ.continuous.measurable).norm).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity), norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc ‖x‖ ^ σ * (|⟪x, v⟫_ℝ / ‖x‖| * ‖φ x‖) ≤ ‖x‖ ^ σ * (‖v‖ * ‖φ x‖) := by
          gcongr; exact abs_inner_div_norm_le x v
      _ = ‖v‖ * (‖x‖ ^ σ * ‖φ x‖) := by ring
  · rw [radialDirFunctional_apply v hs]
    simp only [mul_assoc]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
/-- At a real exponent the normalizing factor is real, `π^{(t+d)/2}/Γ((t+d)/2)`. -/
theorem radialNormalizer_ofReal (t : ℝ) :
    radialNormalizer V (t : ℂ) =
      ((π ^ ((t + finrank ℝ V) / 2) / Real.Gamma ((t + finrank ℝ V) / 2) : ℝ) : ℂ) := by
  rw [radialNormalizer, show ((t : ℂ) + finrank ℝ V) / 2 = (((t + finrank ℝ V) / 2 : ℝ) : ℂ) by
    push_cast; ring, ← Complex.ofReal_cpow pi_pos.le, Complex.Gamma_ofReal, div_eq_mul_inv]
  push_cast
  ring

omit [Nontrivial V] in
/-- **Riesz's formula, in this file's form**: for `0 < a < d`,
`∫ |x|^{−a} 𝓕ψ = π^{a−d/2} Γ((d − a)/2)/Γ(a/2) ∫ |ξ|^{a−d} ψ`
(`integral_norm_rpow_neg_smul_fourier`). -/
theorem radialPowerFunctional_fourier_ofReal {a : ℝ} (ha : 0 < a) (had : a < finrank ℝ V)
    (ψ : 𝓢(V, ℂ)) :
    radialPowerFunctional ((-a : ℝ) : ℂ) (𝓕 ψ) =
      ((π ^ (a - finrank ℝ V / 2) * Real.Gamma ((finrank ℝ V - a) / 2) / Real.Gamma (a / 2) : ℝ)
        : ℂ) * radialPowerFunctional ((a - finrank ℝ V : ℝ) : ℂ) ψ := by
  rw [radialPowerFunctional_apply (by simp only [Complex.ofReal_re]; linarith),
    radialPowerFunctional_apply (by simp only [Complex.ofReal_re]; linarith)]
  have h := integral_norm_rpow_neg_smul_fourier ha had ψ
  have e1 : ∀ x : V, (‖x‖ : ℂ) ^ ((-a : ℝ) : ℂ) * (𝓕 ψ) x = ‖x‖ ^ (-a) • 𝓕 (⇑ψ) x := fun x => by
    rw [← Complex.ofReal_cpow (norm_nonneg x), Complex.real_smul, SchwartzMap.fourier_coe]
  have e2 : ∀ ξ : V, (‖ξ‖ : ℂ) ^ ((a - finrank ℝ V : ℝ) : ℂ) * ψ ξ =
      ‖ξ‖ ^ (a - finrank ℝ V) • ψ ξ := fun ξ => by
    rw [← Complex.ofReal_cpow (norm_nonneg ξ), Complex.real_smul]
  simp_rw [e1, e2, h, Complex.real_smul]

/-- **The two branches of `T*_s` agree on the strip** `−d < Re s < 0`:
`N(s) ∫ |x|^s φ = N(−s − d) ∫ |ξ|^{−s−d} 𝓕⁻φ`, by Riesz's formula on the real segment and the
identity theorem. -/
theorem radialNormalizer_mul_radialPowerFunctional_eq {s : ℂ} (h1 : -(finrank ℝ V : ℝ) < s.re)
    (h2 : s.re < 0) (φ : 𝓢(V, ℂ)) :
    radialNormalizer V s * radialPowerFunctional s φ =
      radialNormalizer V (-s - finrank ℝ V) *
        radialPowerFunctional (-s - finrank ℝ V) (𝓕⁻ φ) := by
  set U : Set ℂ := {s | -(finrank ℝ V : ℝ) < s.re ∧ s.re < 0} with hUdef
  have hU : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)
  have hUc : IsPreconnected U :=
    ((convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _)).isPreconnected
  have hmaps : MapsTo (fun s : ℂ => -s - finrank ℝ V) U {s | -(finrank ℝ V : ℝ) < s.re} :=
    fun s hs => by
      simp only [mem_ofPred_eq, Complex.sub_re, Complex.neg_re, Complex.natCast_re]
      linarith [hs.2]
  refine eqOn_of_eqOn_real_Ioo hU hUc (f := fun s => radialNormalizer V s * radialPowerFunctional s φ)
    (g := fun s => radialNormalizer V (-s - finrank ℝ V) *
      radialPowerFunctional (-s - finrank ℝ V) (𝓕⁻ φ))
    ((differentiable_radialNormalizer.differentiableOn).mul
      ((differentiableOn_radialPowerFunctional φ).mono fun s hs => hs.1))
    (((differentiable_radialNormalizer.comp ((differentiable_id.neg).sub_const _)).differentiableOn).mul
      ((differentiableOn_radialPowerFunctional (𝓕⁻ φ)).comp
        ((differentiable_id.neg.sub_const _).differentiableOn) hmaps))
    (a := -(finrank ℝ V : ℝ)) (b := 0) (by linarith [finrank_pos_real (V := V)])
    (fun x hx1 hx2 => ⟨by simpa using hx1, by simpa using hx2⟩) (fun x hx1 hx2 => ?_) ⟨h1, h2⟩
  have hF : 𝓕 (𝓕⁻ φ) = φ := FourierTransform.fourier_fourierInv_eq φ
  have h := radialPowerFunctional_fourier_ofReal (a := -x) (by linarith) (by linarith) (𝓕⁻ φ)
  rw [hF, neg_neg] at h
  rw [h, show -(x : ℂ) - finrank ℝ V = ((-x - finrank ℝ V : ℝ) : ℂ) by push_cast; ring,
    show ((-x - finrank ℝ V : ℝ)) = (-x - finrank ℝ V : ℝ) from rfl,
    radialNormalizer_ofReal, radialNormalizer_ofReal]
  have hG : 0 < Real.Gamma ((x + finrank ℝ V) / 2) := Real.Gamma_pos_of_pos (by linarith)
  rw [← mul_assoc, ← Complex.ofReal_mul]
  congr 2
  rw [show (-x - finrank ℝ V + finrank ℝ V) / 2 = -x / 2 by ring,
    show (finrank ℝ V - -x) / 2 = (x + finrank ℝ V) / 2 by ring,
    show -x - finrank ℝ V / 2 = (-x / 2) - (x + finrank ℝ V) / 2 by ring,
    Real.rpow_sub pi_pos]
  field_simp

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
/-- `|x|^t ⟨x, v⟩/|x| = ⟨x, v⟩ |x|^{t−1}` off the origin, `t` real. -/
theorem cpow_norm_mul_inner_div_eq {x : V} (hx : x ≠ 0) (t : ℝ) (v : V) :
    (‖x‖ : ℂ) ^ (t : ℂ) * ((⟪x, v⟫_ℝ / ‖x‖ : ℝ) : ℂ) = ((⟪x, v⟫_ℝ * ‖x‖ ^ (t - 1) : ℝ) : ℂ) := by
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  rw [← Complex.ofReal_cpow hn.le, ← Complex.ofReal_mul, Real.rpow_sub_one hn.ne']
  congr 1
  field_simp

/-- **Riesz's formula with a linear weight, in this file's form**: for `−d < t < 0`,
`∫ |x|^t ⟨ω, v⟩ 𝓕ψ = −i π^{−t−d/2} Γ((d + 1 + t)/2)/Γ((1 − t)/2) ∫ |ξ|^{−t−d} ⟨ω, v⟩ ψ`
(`integral_inner_norm_rpow_neg_smul_fourier` with `a = 1 − t`). -/
theorem radialDirFunctional_fourier_ofReal {t : ℝ} (ht1 : -(finrank ℝ V : ℝ) < t) (ht2 : t < 0)
    (v : V) (ψ : 𝓢(V, ℂ)) :
    radialDirFunctional v (t : ℂ) (𝓕 ψ) =
      (-Complex.I * ((π ^ ((1 - t) - finrank ℝ V / 2 - 1) *
        Real.Gamma ((finrank ℝ V + 2 - (1 - t)) / 2) / Real.Gamma ((1 - t) / 2) : ℝ) : ℂ)) *
        radialDirFunctional v ((-t - finrank ℝ V : ℝ) : ℂ) ψ := by
  have hae : ∀ᵐ x : V, x ≠ 0 := by rw [ae_iff]; simp
  rw [radialDirFunctional_apply v (by simp only [Complex.ofReal_re]; linarith),
    radialDirFunctional_apply v (by simp only [Complex.ofReal_re]; linarith)]
  have h := integral_inner_norm_rpow_neg_smul_fourier (a := 1 - t) (by linarith) (by linarith) ψ v
  have e1 : (∫ x, (‖x‖ : ℂ) ^ (t : ℂ) * ((⟪x, v⟫_ℝ / ‖x‖ : ℝ) : ℂ) * (𝓕 ψ) x) =
      ∫ x, (⟪x, v⟫_ℝ * ‖x‖ ^ (-(1 - t))) • 𝓕 (⇑ψ) x := by
    refine integral_congr_ae (hae.mono fun x hx => ?_)
    simp only
    rw [cpow_norm_mul_inner_div_eq hx, Complex.real_smul, SchwartzMap.fourier_coe,
      show t - 1 = -(1 - t) by ring]
  have e2 : (∫ ξ, (‖ξ‖ : ℂ) ^ ((-t - finrank ℝ V : ℝ) : ℂ) * ((⟪ξ, v⟫_ℝ / ‖ξ‖ : ℝ) : ℂ) * ψ ξ) =
      ∫ ξ, (⟪ξ, v⟫_ℝ * ‖ξ‖ ^ ((1 - t) - finrank ℝ V - 2)) • ψ ξ := by
    refine integral_congr_ae (hae.mono fun x hx => ?_)
    simp only
    rw [cpow_norm_mul_inner_div_eq hx, Complex.real_smul,
      show -t - finrank ℝ V - 1 = (1 - t) - finrank ℝ V - 2 by ring]
  rw [e1, e2, h]

/-- **The two branches of `U*_s` agree on the strip** `−d < Re s < 0`:
`N(s + 1) ∫ |x|^s ⟨ω, v⟩ φ = −i N(−s − d + 1) ∫ |ξ|^{−s−d} ⟨ω, v⟩ 𝓕⁻φ`. -/
theorem radialNormalizer_mul_radialDirFunctional_eq (v : V) {s : ℂ}
    (h1 : -(finrank ℝ V : ℝ) < s.re) (h2 : s.re < 0) (φ : 𝓢(V, ℂ)) :
    radialNormalizer V (s + 1) * radialDirFunctional v s φ =
      -Complex.I * (radialNormalizer V (-s - finrank ℝ V + 1) *
        radialDirFunctional v (-s - finrank ℝ V) (𝓕⁻ φ)) := by
  set U : Set ℂ := {s | -(finrank ℝ V : ℝ) < s.re ∧ s.re < 0} with hUdef
  have hU : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)
  have hUc : IsPreconnected U :=
    ((convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _)).isPreconnected
  have hmaps : MapsTo (fun s : ℂ => -s - finrank ℝ V) U {s | -(finrank ℝ V : ℝ) < s.re} :=
    fun s hs => by
      simp only [mem_ofPred_eq, Complex.sub_re, Complex.neg_re, Complex.natCast_re]
      linarith [hs.2]
  refine eqOn_of_eqOn_real_Ioo hU hUc
    (f := fun s => radialNormalizer V (s + 1) * radialDirFunctional v s φ)
    (g := fun s => -Complex.I * (radialNormalizer V (-s - finrank ℝ V + 1) *
      radialDirFunctional v (-s - finrank ℝ V) (𝓕⁻ φ)))
    (((differentiable_radialNormalizer.comp (differentiable_id.add_const 1)).differentiableOn).mul
      ((differentiableOn_radialDirFunctional v φ).mono fun s hs => hs.1))
    ((((differentiable_radialNormalizer.comp
      (((differentiable_id.neg).sub_const _).add_const 1)).differentiableOn).mul
      ((differentiableOn_radialDirFunctional v (𝓕⁻ φ)).comp
        ((differentiable_id.neg.sub_const _).differentiableOn) hmaps)).const_mul _)
    (a := -(finrank ℝ V : ℝ)) (b := 0) (by linarith [finrank_pos_real (V := V)])
    (fun x hx1 hx2 => ⟨by simpa using hx1, by simpa using hx2⟩) (fun x hx1 hx2 => ?_) ⟨h1, h2⟩
  have hF : 𝓕 (𝓕⁻ φ) = φ := FourierTransform.fourier_fourierInv_eq φ
  have h := radialDirFunctional_fourier_ofReal hx1 hx2 v (𝓕⁻ φ)
  rw [hF] at h
  rw [h, show -(x : ℂ) - finrank ℝ V = ((-x - finrank ℝ V : ℝ) : ℂ) by push_cast; ring,
    show (x : ℂ) + 1 = ((x + 1 : ℝ) : ℂ) by push_cast; ring,
    show ((-x - finrank ℝ V : ℝ) : ℂ) + 1 = ((-x - finrank ℝ V + 1 : ℝ) : ℂ) by push_cast; ring,
    radialNormalizer_ofReal, radialNormalizer_ofReal]
  have hG : 0 < Real.Gamma ((x + 1 + finrank ℝ V) / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hc : π ^ ((x + 1 + finrank ℝ V) / 2) / Real.Gamma ((x + 1 + finrank ℝ V) / 2) *
      (π ^ ((1 - x) - finrank ℝ V / 2 - 1) * Real.Gamma ((finrank ℝ V + 2 - (1 - x)) / 2) /
        Real.Gamma ((1 - x) / 2)) =
      π ^ ((-x - finrank ℝ V + 1 + finrank ℝ V) / 2) /
        Real.Gamma ((-x - finrank ℝ V + 1 + finrank ℝ V) / 2) := by
    rw [show (-x - finrank ℝ V + 1 + finrank ℝ V) / 2 = (1 - x) / 2 by ring,
      show (finrank ℝ V + 2 - (1 - x)) / 2 = (x + 1 + finrank ℝ V) / 2 by ring,
      show 1 - x - finrank ℝ V / 2 - 1 = (1 - x) / 2 - (x + 1 + finrank ℝ V) / 2 by ring,
      Real.rpow_sub pi_pos]
    field_simp
  rw [← hc]
  push_cast
  ring

/-- For `Re s < 0`, `T*_s = T*_{−s−d} ∘ 𝓕⁻` (the second branch, by the first's agreement with
it on the strip). -/
theorem tStar_apply_of_neg {s : ℂ} (h : s.re < 0) (φ : 𝓢(V, ℂ)) :
    tStar V s φ = radialNormalizer V (-s - finrank ℝ V) *
      radialPowerFunctional (-s - finrank ℝ V) (𝓕⁻ φ) := by
  by_cases h1 : -(finrank ℝ V : ℝ) < s.re
  · rw [tStar_apply_of_lt h1, radialNormalizer_mul_radialPowerFunctional_eq h1 h]
  · exact tStar_apply_of_le (not_lt.1 h1) φ

theorem uStar_apply_of_neg (v : V) {s : ℂ} (h : s.re < 0) (φ : 𝓢(V, ℂ)) :
    uStar V v s φ = -Complex.I * (radialNormalizer V (-s - finrank ℝ V + 1) *
      radialDirFunctional v (-s - finrank ℝ V) (𝓕⁻ φ)) := by
  by_cases h1 : -(finrank ℝ V : ℝ) < s.re
  · rw [uStar_apply_of_lt v h1, radialNormalizer_mul_radialDirFunctional_eq v h1 h]
  · exact uStar_apply_of_le v (not_lt.1 h1) φ

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
variable (V) in
theorem re_neg_sub_finrank (s : ℂ) : (-s - finrank ℝ V).re = -s.re - finrank ℝ V := by
  simp

/-- **`s ↦ ⟨T*_s, φ⟩` is entire** [BDeS04b, §3]. -/
theorem differentiable_tStar (φ : 𝓢(V, ℂ)) : Differentiable ℂ (fun s => tStar V s φ) := by
  intro s0
  have hd := finrank_pos_real (V := V)
  by_cases h : -(finrank ℝ V : ℝ) < s0.re
  · have hU : IsOpen {s : ℂ | -(finrank ℝ V : ℝ) < s.re} := isOpen_lt continuous_const
      Complex.continuous_re
    refine (((differentiable_radialNormalizer (V := V)).differentiableOn.mul
      (differentiableOn_radialPowerFunctional φ)).differentiableAt (hU.mem_nhds h)).congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds h] with s hs using tStar_apply_of_lt hs φ
  · have h0 : s0.re < 0 := by linarith [not_lt.1 h]
    have hU : IsOpen {s : ℂ | s.re < 0} := isOpen_lt Complex.continuous_re continuous_const
    have hmaps : MapsTo (fun s : ℂ => -s - finrank ℝ V) {s | s.re < 0}
        {s | -(finrank ℝ V : ℝ) < s.re} := fun s hs => by
      simp only [mem_ofPred_eq, re_neg_sub_finrank V] at hs ⊢; linarith
    refine (((((differentiable_radialNormalizer (V := V)).comp
      ((differentiable_id.neg).sub_const (finrank ℝ V : ℂ))).differentiableOn).mul
      ((differentiableOn_radialPowerFunctional (𝓕⁻ φ)).comp
        ((differentiable_id.neg.sub_const _).differentiableOn) hmaps)).differentiableAt
          (hU.mem_nhds h0)).congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds h0] with s hs using tStar_apply_of_neg hs φ

/-- **`s ↦ ⟨U*_s, φ⟩_v` is entire** [BDeS04b, §3]. -/
theorem differentiable_uStar (v : V) (φ : 𝓢(V, ℂ)) :
    Differentiable ℂ (fun s => uStar V v s φ) := by
  intro s0
  have hd := finrank_pos_real (V := V)
  by_cases h : -(finrank ℝ V : ℝ) < s0.re
  · have hU : IsOpen {s : ℂ | -(finrank ℝ V : ℝ) < s.re} := isOpen_lt continuous_const
      Complex.continuous_re
    refine (((((differentiable_radialNormalizer (V := V)).comp
      (differentiable_id.add_const 1)).differentiableOn).mul
      (differentiableOn_radialDirFunctional v φ)).differentiableAt
        (hU.mem_nhds h)).congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds h] with s hs using uStar_apply_of_lt v hs φ
  · have h0 : s0.re < 0 := by linarith [not_lt.1 h]
    have hU : IsOpen {s : ℂ | s.re < 0} := isOpen_lt Complex.continuous_re continuous_const
    have hmaps : MapsTo (fun s : ℂ => -s - finrank ℝ V) {s | s.re < 0}
        {s | -(finrank ℝ V : ℝ) < s.re} := fun s hs => by
      simp only [mem_ofPred_eq, re_neg_sub_finrank V] at hs ⊢; linarith
    refine ((((((differentiable_radialNormalizer (V := V)).comp
      (((differentiable_id.neg).sub_const (finrank ℝ V : ℂ)).add_const 1)).differentiableOn).mul
      ((differentiableOn_radialDirFunctional v (𝓕⁻ φ)).comp
        ((differentiable_id.neg.sub_const _).differentiableOn) hmaps)).const_mul
          (-Complex.I)).differentiableAt (hU.mem_nhds h0)).congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds h0] with s hs using uStar_apply_of_neg v hs φ

/-- **[BDeS04b, Proposition 4.1 (i)]**: `F[T*_s] = T*_{−s−d}` for every complex `s`. -/
theorem fourier_tStar (s : ℂ) : 𝓕 (tStar V s) = tStar V (-s - finrank ℝ V) := by
  ext φ
  rw [TemperedDistribution.fourier_apply]
  have hd := finrank_pos_real (V := V)
  rcases lt_or_ge s.re 0 with h | h
  · rw [tStar_apply_of_neg h, tStar_apply_of_lt (by rw [re_neg_sub_finrank V]; linarith),
      FourierTransform.fourierInv_fourier_eq]
  · rw [tStar_apply_of_lt (by linarith), tStar_apply_of_le (by rw [re_neg_sub_finrank V]; linarith),
      radialPowerFunctional_fourierInv, show -(-s - (finrank ℝ V : ℂ)) - finrank ℝ V = s by ring]

/-- **[BDeS04b, Proposition 4.1 (ii)]**: `F[U*_s] = −i U*_{−s−d}` for every complex `s`, in each
direction `v`. -/
theorem fourier_uStar (v : V) (s : ℂ) :
    𝓕 (uStar V v s) = (-Complex.I) • uStar V v (-s - finrank ℝ V) := by
  ext φ
  rw [TemperedDistribution.fourier_apply]
  have hd := finrank_pos_real (V := V)
  change uStar V v s (𝓕 φ) = -Complex.I * uStar V v (-s - finrank ℝ V) φ
  rcases lt_or_ge s.re 0 with h | h
  · rw [uStar_apply_of_neg v h, uStar_apply_of_lt v (by rw [re_neg_sub_finrank V]; linarith),
      FourierTransform.fourierInv_fourier_eq]
  · rw [uStar_apply_of_lt v (by linarith),
      uStar_apply_of_le v (by rw [re_neg_sub_finrank V]; linarith),
      radialDirFunctional_fourierInv, show -(-s - (finrank ℝ V : ℂ)) - finrank ℝ V = s by ring]
    ring_nf
    rw [Complex.I_sq]
    ring

/-! ## The Fourier transforms of the derivatives of `δ`, and the exceptional values -/

omit [Nontrivial V] in
/-- `𝓕χ(0) = ∫ χ`. -/
theorem schwartz_fourier_apply_zero (χ : 𝓢(V, ℂ)) : 𝓕 χ 0 = ∫ x, χ x := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq]
  simp

omit [Nontrivial V] in
/-- `𝓕[Δˡφ] = (−4π²|y|²)ˡ 𝓕φ` (`fourier_laplacian`). -/
theorem fourier_iterate_laplacian (l : ℕ) (φ : 𝓢(V, ℂ)) (y : V) :
    𝓕 ((fun ψ : 𝓢(V, ℂ) => Δ ψ)^[l] φ) y = ((-(4 * π ^ 2 * ‖y‖ ^ 2) : ℝ) : ℂ) ^ l * 𝓕 φ y := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Function.iterate_succ_apply', SchwartzMap.fourier_coe, fourier_laplacian]
    beta_reduce
    rw [← SchwartzMap.fourier_coe, ih, pow_succ]
    ring

/-! ### `Δⁿ` and `(−Δ)ⁿ` on tempered distributions -/

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
theorem laplacian_smul_tempered [FiniteDimensional ℝ V] (c : ℂ) (T : 𝓢'(V, ℂ)) :
    Δ (c • T) = c • Δ T := by
  rw [← TemperedDistribution.laplacianCLM_apply, map_smul, TemperedDistribution.laplacianCLM_apply]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
theorem negLaplacian_smul [FiniteDimensional ℝ V] (c : ℂ) (T : 𝓢'(V, ℂ)) :
    -Δ (c • T) = c • -Δ T := by
  rw [laplacian_smul_tempered, smul_neg]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
/-- **`(−Δ)ⁿ = (−1)ⁿ Δⁿ`** on tempered distributions. -/
theorem negLaplacian_iterate_eq [FiniteDimensional ℝ V] (n : ℕ) (T : 𝓢'(V, ℂ)) :
    (fun S : 𝓢'(V, ℂ) => -Δ S)^[n] T = ((-1 : ℂ) ^ n) • (fun S : 𝓢'(V, ℂ) => Δ S)^[n] T :=
  iterate_neg_apply laplacian_smul_tempered n T

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
/-- `Δⁿ = (−1)ⁿ (−Δ)ⁿ` on tempered distributions. -/
theorem laplacian_iterate_eq [FiniteDimensional ℝ V] (n : ℕ) (T : 𝓢'(V, ℂ)) :
    (fun S : 𝓢'(V, ℂ) => Δ S)^[n] T = ((-1 : ℂ) ^ n) • (fun S : 𝓢'(V, ℂ) => -Δ S)^[n] T := by
  rw [negLaplacian_iterate_eq, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
theorem negLaplacian_iterate_smul [FiniteDimensional ℝ V] (n : ℕ) (c : ℂ) (T : 𝓢'(V, ℂ)) :
    (fun S : 𝓢'(V, ℂ) => -Δ S)^[n] (c • T) = c • (fun S : 𝓢'(V, ℂ) => -Δ S)^[n] T := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, negLaplacian_smul,
      Function.iterate_succ_apply']

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
/-- `(Δᵏ T)(φ) = T(Δᵏφ)` on tempered distributions. -/
theorem iterate_laplacian_tempered_apply [FiniteDimensional ℝ V] (k : ℕ) (T : 𝓢'(V, ℂ))
    (φ : 𝓢(V, ℂ)) :
    ((fun S : 𝓢'(V, ℂ) => Δ S)^[k] T) φ = T ((fun ψ : 𝓢(V, ℂ) => Δ ψ)^[k] φ) := by
  induction k generalizing φ with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', TemperedDistribution.laplacian_apply_apply, ih,
      Function.iterate_succ_apply]

omit [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
/-- `⟨(−Δ)ⁿT, φ⟩ = ⟨T, (−Δ)ⁿφ⟩`. -/
theorem negLaplacian_iterate_apply (n : ℕ) (T : 𝓢'(V, ℂ)) (φ : 𝓢(V, ℂ)) :
    (fun S : 𝓢'(V, ℂ) => -Δ S)^[n] T φ = T ((fun ψ : 𝓢(V, ℂ) => -Δ ψ)^[n] φ) := by
  rw [negLaplacian_iterate_eq, smul_apply, iterate_laplacian_tempered_apply,
    iterate_neg_apply (R := ℝ) (f := fun ψ : 𝓢(V, ℂ) => Δ ψ)
      (fun c ψ => (LineDeriv.laplacianCLM ℝ V 𝓢(V, ℂ)).map_smul c ψ),
    ← Complex.coe_smul, map_smul]
  push_cast; rfl

omit [Nontrivial V] in
/-- `(Δˡφ)(0) = ∫ (−4π²|ξ|²)ˡ 𝓕φ(ξ) dξ`. -/
theorem iterate_laplacian_apply_zero (l : ℕ) (φ : 𝓢(V, ℂ)) :
    ((fun ψ : 𝓢(V, ℂ) => Δ ψ)^[l] φ) 0 =
      ∫ ξ, ((-(4 * π ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) ^ l * 𝓕 φ ξ := by
  rw [schwartz_apply_zero_eq_integral_fourier]
  simp_rw [fourier_iterate_laplacian]

omit [Nontrivial V] in
/-- `∫ |ξ|^{2l} 𝓕φ = (−4π²)^{−l} (Δˡφ)(0)`, the form used below. -/
theorem integral_norm_pow_mul_fourier (l : ℕ) (φ : 𝓢(V, ℂ)) :
    ((-(4 * π ^ 2)) ^ l : ℂ) * ∫ ξ, (‖ξ‖ : ℂ) ^ (2 * l) * 𝓕 φ ξ =
      ((fun ψ : 𝓢(V, ℂ) => Δ ψ)^[l] φ) 0 := by
  rw [iterate_laplacian_apply_zero, ← integral_const_mul]
  congr 1; funext ξ
  push_cast
  ring

omit [Nontrivial V] in
/-- **[BDeS04b, §4], the classical `F[T_{2l}] = (−Δ/4π²)ˡ δ`**: `∫ |x|^{2l} 𝓕φ = (4π²)^{−l} ((−Δ)ˡφ)(0)`,
`(−Δ)ˡ = (−1)ˡ Δˡ`. -/
theorem integral_norm_pow_mul_fourier_eq (l : ℕ) (φ : 𝓢(V, ℂ)) :
    ∫ ξ, (‖ξ‖ : ℂ) ^ (2 * l) * 𝓕 φ ξ =
      ((4 * π ^ 2 : ℂ) ^ l)⁻¹ * ((-1) ^ l * ((fun ψ : 𝓢(V, ℂ) => Δ ψ)^[l] φ) 0) := by
  rw [← integral_norm_pow_mul_fourier]
  have h4 : (4 * π ^ 2 : ℂ) ≠ 0 := by
    have : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 this)
  rw [show (-(4 * π ^ 2)) ^ l = ((-1) ^ l * (4 * π ^ 2) ^ l : ℂ) by rw [← mul_pow]; ring]
  have hm : ((-1 : ℂ) ^ l) * (-1) ^ l = 1 := by rw [← mul_pow]; norm_num
  set I := ∫ ξ, (‖ξ‖ : ℂ) ^ (2 * l) * 𝓕 φ ξ
  calc I = ((4 * π ^ 2 : ℂ) ^ l)⁻¹ * ((4 * π ^ 2) ^ l) * (((-1) ^ l * (-1) ^ l) * I) := by
        rw [inv_mul_cancel₀ (pow_ne_zero _ h4), hm]; ring
    _ = _ := by ring

omit [Nontrivial V] in
/-- **[BDeS04b, §4], `F[∂δ] = 2πi y`**: `⟨F[∂_v δ], φ⟩ = ⟨∂_vδ, 𝓕φ⟩ = −∂_v(𝓕φ)(0) = ∫ 2πi ⟨y, v⟩ φ(y) dy`. -/
theorem neg_lineDerivOp_fourier_apply_zero (v : V) (φ : 𝓢(V, ℂ)) :
    -(∂_{v} (𝓕 φ)) 0 = ∫ y, (2 * π * Complex.I * ⟪y, v⟫_ℝ) * φ y := by
  have hv : (fun x : V => ⟪x, v⟫_ℝ).HasTemperateGrowth :=
    ((innerSL ℝ).flip v).hasTemperateGrowth
  rw [SchwartzMap.lineDerivOp_fourier_eq, schwartz_fourier_apply_zero, ← integral_neg]
  congr 1; funext y
  rw [smul_apply, SchwartzMap.smulLeftCLM_apply_apply hv, smul_eq_mul, Complex.real_smul]
  ring

omit [Nontrivial V] in
/-- `𝓕𝓕φ(ξ) = φ(−ξ)`. -/
theorem fourier_fourier_apply (φ : 𝓢(V, ℂ)) (ξ : V) : 𝓕 (𝓕 φ) ξ = φ (-ξ) := by
  have h : 𝓕⁻ (𝓕 φ) = φ := FourierTransform.fourierInv_fourier_eq φ
  have h0 := congrArg (fun χ : 𝓢(V, ℂ) => χ (-ξ)) h
  beta_reduce at h0
  rw [← h0, SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg, neg_neg,
    SchwartzMap.fourier_coe]

omit [Nontrivial V] in
/-- **[BDeS04b, §4], `F[∂^{2l}δ] = (2πi)^{2l} y^{2l} = (2π)^{2l} |y|^{2l}`**:
`⟨F[(−Δ)ˡδ], φ⟩ = ((−Δ)ˡ𝓕φ)(0) = ∫ (2π)^{2l} |y|^{2l} φ(y) dy`. -/
theorem neg_one_pow_mul_iterate_laplacian_fourier_apply_zero (l : ℕ) (φ : 𝓢(V, ℂ)) :
    (-1) ^ l * ((fun ψ : 𝓢(V, ℂ) => Δ ψ)^[l] (𝓕 φ)) 0 =
      ∫ y, ((2 * π) ^ (2 * l) * ‖y‖ ^ (2 * l) : ℂ) * φ y := by
  rw [iterate_laplacian_apply_zero, ← integral_const_mul]
  simp_rw [fourier_fourier_apply]
  have := integral_neg_eq_self
    (fun y : V => ((2 * π) ^ (2 * l) * ‖y‖ ^ (2 * l) : ℂ) * φ y) volume
  simp only [norm_neg] at this
  rw [← this]
  congr 1; funext y
  push_cast
  rw [mul_pow, pow_mul, pow_mul, ← mul_assoc, ← mul_pow]
  ring_nf

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
/-- `|ξ|^{2l+1} ⟨ξ, v⟩/|ξ| = |ξ|^{2l} ⟨ξ, v⟩`. -/
theorem cpow_norm_succ_mul_inner_div (l : ℕ) (v ξ : V) :
    (‖ξ‖ : ℂ) ^ (((2 * l + 1 : ℕ) : ℝ) : ℂ) * ((⟪ξ, v⟫_ℝ / ‖ξ‖ : ℝ) : ℂ) =
      (‖ξ‖ : ℂ) ^ (2 * l) * ⟪ξ, v⟫_ℝ := by
  rw [Complex.ofReal_natCast, Complex.cpow_natCast]
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp
  · have hn : (‖ξ‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hξ
    push_cast
    field_simp
    ring

/-- **[BDeS04b, §3]: `T*_{−d−2l} = π^{d/2−l}/(2^{2l} Γ(d/2 + l)) (−Δ)ˡδ`**:
`⟨T*_{−d−2l}, φ⟩ = π^{d/2−l}/(2^{2l} Γ(d/2 + l)) ((−Δ)ˡφ)(0)`, `(−Δ)ˡ = (−1)ˡΔˡ`. -/
theorem tStar_neg_finrank_sub_two_mul (l : ℕ) (φ : 𝓢(V, ℂ)) :
    tStar V (-(finrank ℝ V : ℂ) - 2 * l) φ =
      ((π ^ ((finrank ℝ V : ℝ) / 2 - l) / (2 ^ (2 * l) * Real.Gamma (finrank ℝ V / 2 + l)) : ℝ) :
        ℂ) * ((-1) ^ l * ((fun ψ : 𝓢(V, ℂ) => Δ ψ)^[l] φ) 0) := by
  have hd := finrank_pos_real (V := V)
  have hl : (0 : ℝ) ≤ l := l.cast_nonneg
  rw [tStar_apply_of_le (by simp), radialPowerFunctional_fourierInv,
    show -(-(finrank ℝ V : ℂ) - 2 * l) - finrank ℝ V = (((2 * l : ℕ) : ℝ) : ℂ) by push_cast; ring,
    radialPowerFunctional_apply (by simp only [Complex.ofReal_re]; push_cast; linarith),
    radialNormalizer_ofReal]
  simp_rw [Complex.ofReal_natCast, Complex.cpow_natCast]
  rw [integral_norm_pow_mul_fourier_eq, ← mul_assoc]
  congr 1
  have hπ : (0 : ℝ) < π := pi_pos
  have hG : 0 < Real.Gamma (finrank ℝ V / 2 + l) := Real.Gamma_pos_of_pos (by positivity)
  rw [show (4 * π ^ 2 : ℂ) ^ l = (((4 * π ^ 2) ^ l : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_inv, ← Complex.ofReal_mul]
  congr 1
  rw [show (((2 * l : ℕ) : ℝ) + finrank ℝ V) / 2 = finrank ℝ V / 2 + l by push_cast; ring,
    show (finrank ℝ V : ℝ) / 2 + l = ((finrank ℝ V : ℝ) / 2 - l) + ((2 * l : ℕ) : ℝ) by
      push_cast; ring, Real.rpow_add hπ, Real.rpow_natCast,
    show ((finrank ℝ V : ℝ) / 2 - l) + ((2 * l : ℕ) : ℝ) = finrank ℝ V / 2 + l by push_cast; ring]
  rw [mul_pow, ← pow_mul, show (4 : ℝ) ^ l = 2 ^ (2 * l) by rw [pow_mul]; norm_num]
  field_simp

/-- **[BDeS04b, §3]: `U*_{−d−2l−1} = −π^{d/2−l}/(2^{2l+1} Γ(d/2 + l + 1)) ∂^{2l+1}δ`**, in the
direction `v`: `⟨∂^{2l+1}δ, φ⟩_v = ⟨∂_v(−Δ)ˡδ, φ⟩ = −((−Δ)ˡ∂_vφ)(0)`, so
`⟨U*_{−d−2l−1}, φ⟩_v = π^{d/2−l}/(2^{2l+1} Γ(d/2 + l + 1)) ((−Δ)ˡ∂_vφ)(0)`. -/
theorem uStar_neg_finrank_sub_two_mul_sub_one (l : ℕ) (v : V) (φ : 𝓢(V, ℂ)) :
    uStar V v (-(finrank ℝ V : ℂ) - 2 * l - 1) φ =
      ((π ^ ((finrank ℝ V : ℝ) / 2 - l) /
        (2 ^ (2 * l + 1) * Real.Gamma (finrank ℝ V / 2 + l + 1)) : ℝ) : ℂ) *
        ((-1) ^ l * ((fun ψ : 𝓢(V, ℂ) => Δ ψ)^[l] (∂_{v} φ)) 0) := by
  have hd := finrank_pos_real (V := V)
  have hl : (0 : ℝ) ≤ l := l.cast_nonneg
  have hv : (fun x : V => ⟪x, v⟫_ℝ).HasTemperateGrowth :=
    ((innerSL ℝ).flip v).hasTemperateGrowth
  rw [uStar_apply_of_le v (by simp; linarith), radialDirFunctional_fourierInv,
    show -(-(finrank ℝ V : ℂ) - 2 * l - 1) - finrank ℝ V = (((2 * l + 1 : ℕ) : ℝ) : ℂ) by
      push_cast; ring,
    show (((2 * l + 1 : ℕ) : ℝ) : ℂ) + 1 = (((2 * l + 2 : ℕ) : ℝ) : ℂ) by push_cast; ring,
    radialDirFunctional_apply v (by simp only [Complex.ofReal_re]; push_cast; linarith),
    iterate_laplacian_apply_zero, radialNormalizer_ofReal]
  simp_rw [cpow_norm_succ_mul_inner_div]
  have hF : ∀ ξ, 𝓕 (∂_{v} φ) ξ = 2 * π * Complex.I * ⟪ξ, v⟫_ℝ * 𝓕 φ ξ := fun ξ => by
    rw [SchwartzMap.fourier_lineDerivOp_eq, smul_apply, SchwartzMap.smulLeftCLM_apply_apply hv,
      smul_eq_mul, Complex.real_smul]
    ring
  simp_rw [hF]
  set K := ∫ ξ, (‖ξ‖ : ℂ) ^ (2 * l) * ⟪ξ, v⟫_ℝ * 𝓕 φ ξ with hK
  have hK' : (∫ ξ, ((-(4 * π ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) ^ l *
      (2 * π * Complex.I * ⟪ξ, v⟫_ℝ * 𝓕 φ ξ)) = (-(4 * π ^ 2)) ^ l * (2 * π * Complex.I) * K := by
    rw [hK, ← integral_const_mul]
    congr 1; funext ξ
    push_cast
    rw [show (-(4 * (π : ℂ) ^ 2 * (‖ξ‖ : ℂ) ^ 2)) = (-(4 * π ^ 2)) * ((‖ξ‖ : ℂ) ^ 2) by ring,
      mul_pow, ← pow_mul]
    ring
  rw [hK']
  have hm : ((-1 : ℂ) ^ l) * (-1) ^ l = 1 := by rw [← mul_pow]; norm_num
  have hπ : (0 : ℝ) < π := pi_pos
  have hG : 0 < Real.Gamma (finrank ℝ V / 2 + l + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hc : π ^ ((((2 * l + 2 : ℕ) : ℝ) + finrank ℝ V) / 2) /
      Real.Gamma ((((2 * l + 2 : ℕ) : ℝ) + finrank ℝ V) / 2) =
      π ^ ((finrank ℝ V : ℝ) / 2 - l) / (2 ^ (2 * l + 1) * Real.Gamma (finrank ℝ V / 2 + l + 1)) *
        ((4 * π ^ 2) ^ l * (2 * π)) := by
    rw [show (((2 * l + 2 : ℕ) : ℝ) + finrank ℝ V) / 2 = finrank ℝ V / 2 + l + 1 by push_cast; ring,
      show (finrank ℝ V : ℝ) / 2 + l + 1 = ((finrank ℝ V : ℝ) / 2 - l) + ((2 * l + 1 : ℕ) : ℝ) by
        push_cast; ring, Real.rpow_add hπ, Real.rpow_natCast,
      show ((finrank ℝ V : ℝ) / 2 - l) + ((2 * l + 1 : ℕ) : ℝ) = finrank ℝ V / 2 + l + 1 by
        push_cast; ring]
    rw [mul_pow, ← pow_mul, show (4 : ℝ) ^ l = 2 ^ (2 * l) by rw [pow_mul]; norm_num]
    field_simp
    ring
  rw [hc]
  push_cast
  rw [show ((-(4 * (π : ℂ) ^ 2)) ^ l) = (-1) ^ l * (4 * π ^ 2) ^ l by rw [← mul_pow]; ring]
  linear_combination (-((π ^ ((finrank ℝ V : ℝ) / 2 - l) : ℝ) : ℂ) /
    (2 ^ (2 * l + 1) * (Real.Gamma (finrank ℝ V / 2 + l + 1) : ℂ)) * (4 * (π : ℂ) ^ 2) ^ l *
      (2 * π) * Complex.I * K) * hm

/-! ## Multiplication by `x` and the Dirac operator: [BDeS04b, Lemmas 3.3–3.4] -/

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
theorem hasTemperateGrowth_ofReal_inner (u : V) :
    (fun x : V => ((⟪x, u⟫_ℝ : ℝ) : ℂ)).HasTemperateGrowth :=
  (Complex.ofRealCLM.comp ((innerSL ℝ).flip u)).hasTemperateGrowth

variable (V) in
/-- Multiplication of a tempered distribution by the coordinate `⟨x, u⟩`. -/
abbrev innerCoordMul (u : V) : 𝓢'(V, ℂ) →L[ℂ] 𝓢'(V, ℂ) :=
  TemperedDistribution.smulLeftCLM ℂ (fun x : V => ((⟪x, u⟫_ℝ : ℝ) : ℂ))

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
theorem innerCoordMul_apply (u : V) (T : 𝓢'(V, ℂ)) (φ : 𝓢(V, ℂ)) :
    innerCoordMul V u T φ = T (SchwartzMap.smulLeftCLM ℂ (fun x : V => ((⟪x, u⟫_ℝ : ℝ) : ℂ)) φ) :=
  rfl

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
theorem smulLeftCLM_inner_apply (u : V) (φ : 𝓢(V, ℂ)) (x : V) :
    SchwartzMap.smulLeftCLM ℂ (fun x : V => ((⟪x, u⟫_ℝ : ℝ) : ℂ)) φ x = ⟪x, u⟫_ℝ * φ x := by
  rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_ofReal_inner u), smul_eq_mul]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
/-- `|y|^{s+1} ⟨y, v⟩/|y| = |y|^s ⟨y, v⟩` for every complex `s`. -/
theorem cpow_add_one_mul_inner_div (s : ℂ) (v y : V) :
    (‖y‖ : ℂ) ^ (s + 1) * ((⟪y, v⟫_ℝ / ‖y‖ : ℝ) : ℂ) = (‖y‖ : ℂ) ^ s * ⟪y, v⟫_ℝ := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  · have hn : (‖y‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hy
    rw [Complex.cpow_add _ _ hn, Complex.cpow_one]
    push_cast
    field_simp

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
/-- `N(s + 2) (s + d)/2 = π N(s)`. -/
theorem radialNormalizer_add_two_mul (s : ℂ) :
    radialNormalizer V (s + 2) * ((s + finrank ℝ V) / 2) = π * radialNormalizer V s := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  rw [radialNormalizer, radialNormalizer,
    show (s + 2 + finrank ℝ V) / 2 = (s + finrank ℝ V) / 2 + 1 by ring,
    Complex.cpow_add _ _ hπ, Complex.cpow_one, ← inv_Gamma_add_one_mul ((s + finrank ℝ V) / 2)]
  ring

/-- **[BDeS04b, Lemma 3.3 (i)]: `x T*_s = (s + d)/(2π) U*_{s+1}`**, in each direction `v`:
`⟨x, v⟩ T*_s = (s + d)/(2π) ⟨U*_{s+1}⟩_v`, for every complex `s`. -/
theorem innerCoordMul_tStar (v : V) (s : ℂ) :
    innerCoordMul V v (tStar V s) =
      ((s + finrank ℝ V) / (2 * π)) • uStar V v (s + 1) := by
  ext φ
  have hd := finrank_pos_real (V := V)
  rw [innerCoordMul_apply]
  change tStar V s _ = (s + finrank ℝ V) / (2 * π) * uStar V v (s + 1) φ
  refine eq_of_eqOn_real_Ioo (f := fun s => tStar V s (SchwartzMap.smulLeftCLM ℂ
    (fun x : V => ((⟪x, v⟫_ℝ : ℝ) : ℂ)) φ))
    (g := fun s => (s + finrank ℝ V) / (2 * π) * uStar V v (s + 1) φ)
    (differentiable_tStar _)
    ((((differentiable_id.add_const _).div_const _)).mul
      ((differentiable_uStar v φ).comp (differentiable_id.add_const 1)))
    (a := 0) (b := 1) one_pos (fun x hx1 _ => ?_) s
  rw [tStar_apply_of_lt (by simp only [Complex.ofReal_re]; linarith),
    uStar_apply_of_lt v (by simp only [Complex.add_re, Complex.ofReal_re, Complex.one_re]; linarith),
    radialPowerFunctional_apply (by simp only [Complex.ofReal_re]; linarith),
    radialDirFunctional_apply v (by simp; linarith)]
  simp_rw [cpow_add_one_mul_inner_div, smulLeftCLM_inner_apply, ← mul_assoc]
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  have h := radialNormalizer_add_two_mul (V := V) (x : ℂ)
  have h' : ((x : ℂ) + finrank ℝ V) / (2 * π) * radialNormalizer V (x + 2) =
      radialNormalizer V x := by
    rw [div_mul_eq_mul_div, div_eq_iff (mul_ne_zero two_ne_zero hπ)]
    linear_combination 2 * h
  rw [show (x : ℂ) + 1 + 1 = x + 2 by ring, h']

/-- **[BDeS04b, Lemma 3.3 (ii)], the bivector part: `x U*_s = U*_s x`**, i.e.
`⟨x, u⟩ ⟨U*_s⟩_v = ⟨x, v⟩ ⟨U*_s⟩_u` for every complex `s`. -/
theorem innerCoordMul_uStar_comm (u v : V) (s : ℂ) :
    innerCoordMul V u (uStar V v s) = innerCoordMul V v (uStar V u s) := by
  ext φ
  have hd := finrank_pos_real (V := V)
  rw [innerCoordMul_apply, innerCoordMul_apply]
  refine eq_of_eqOn_real_Ioo (differentiable_uStar v _) (differentiable_uStar u _)
    (a := 0) (b := 1) one_pos (fun x hx1 _ => ?_) s
  rw [uStar_apply_of_lt v (by simp only [Complex.ofReal_re]; linarith),
    uStar_apply_of_lt u (by simp only [Complex.ofReal_re]; linarith),
    radialDirFunctional_apply v (by simp only [Complex.ofReal_re]; linarith),
    radialDirFunctional_apply u (by simp only [Complex.ofReal_re]; linarith)]
  simp_rw [smulLeftCLM_inner_apply]
  congr 2; funext y
  push_cast
  ring

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
/-- `∑ᵢ (⟨y, bᵢ⟩/|y|) ⟨y, bᵢ⟩ = |y|`. -/
theorem sum_inner_div_mul_inner {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) (y : V) :
    ∑ i, ⟪y, b i⟫_ℝ / ‖y‖ * ⟪y, b i⟫_ℝ = ‖y‖ := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  · have hn : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
    rw [show ∑ i, ⟪y, b i⟫_ℝ / ‖y‖ * ⟪y, b i⟫_ℝ = (∑ i, ⟪y, b i⟫_ℝ ^ 2) / ‖y‖ by
      rw [Finset.sum_div]; congr 1; funext i; ring, b.sum_sq_inner_left]
    field_simp

/-- **[BDeS04b, Lemma 3.3 (ii)], the scalar part: `x U*_s = −T*_{s+1}`**, i.e.
`∑ᵢ ⟨x, bᵢ⟩ ⟨U*_s⟩_{bᵢ} = T*_{s+1}` for an orthonormal basis `b` (`xU = ∑ eᵢeⱼ xᵢUⱼ` has scalar
part `−∑ xᵢUᵢ`), for every complex `s`. -/
theorem sum_innerCoordMul_uStar {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) (s : ℂ) :
    ∑ i, innerCoordMul V (b i) (uStar V (b i) s) = tStar V (s + 1) := by
  ext φ
  have hd := finrank_pos_real (V := V)
  rw [sum_apply]
  simp only [innerCoordMul_apply]
  refine eq_of_eqOn_real_Ioo (Differentiable.fun_sum fun i _ => differentiable_uStar (b i) _)
    (differentiable_tStar φ |>.comp (differentiable_id.add_const 1))
    (a := 0) (b := 1) one_pos (fun x hx1 _ => ?_) s
  have hx : -(finrank ℝ V : ℝ) < (x : ℂ).re := by simp only [Complex.ofReal_re]; linarith
  simp only [Function.comp_apply, id]
  rw [tStar_apply_of_lt (by simp; linarith), radialPowerFunctional_apply (by simp; linarith)]
  simp_rw [uStar_apply_of_lt _ hx, radialDirFunctional_apply _ hx]
  rw [← Finset.mul_sum, ← integral_finsetSum]
  · congr 1
    simp_rw [smulLeftCLM_inner_apply]
    refine integral_congr_ae ?_
    have hae : ∀ᵐ y : V, y ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hae] with y hy
    have hn : (‖y‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hy
    have hsum := congrArg (fun r : ℝ => (r : ℂ)) (sum_inner_div_mul_inner b y)
    push_cast at hsum
    rw [Complex.cpow_add _ _ hn, Complex.cpow_one]
    calc ∑ i, (‖y‖ : ℂ) ^ (x : ℂ) * (((⟪y, b i⟫_ℝ / ‖y‖ : ℝ) : ℂ)) * (⟪y, b i⟫_ℝ * φ y)
        = (‖y‖ : ℂ) ^ (x : ℂ) * (∑ i, (⟪y, b i⟫_ℝ : ℂ) / ‖y‖ * ⟪y, b i⟫_ℝ) * φ y := by
          rw [Finset.mul_sum, Finset.sum_mul]; congr 1; funext i; push_cast; ring
      _ = _ := by rw [hsum]
  · intro i _
    exact integrable_weight_mul_schwartz (aestronglyMeasurable_cpow_norm_mul_inner _ _) hx
      (norm_cpow_norm_mul_inner_le _ _) (SchwartzMap.smulLeftCLM ℂ _ φ)

omit [Nontrivial V] in
/-- The Fourier transform is injective on tempered distributions. -/
theorem tempered_eq_of_fourier_eq {S T : 𝓢'(V, ℂ)} (h : 𝓕 S = 𝓕 T) : S = T := by
  have hS : 𝓕⁻ (𝓕 S) = S := FourierTransform.fourierInv_fourier_eq S
  have hT : 𝓕⁻ (𝓕 T) = T := FourierTransform.fourierInv_fourier_eq T
  rw [← hS, h, hT]

omit [Nontrivial V] in
theorem fourier_lineDerivOp_eq_innerCoordMul (v : V) (T : 𝓢'(V, ℂ)) :
    𝓕 (∂_{v} T) = (2 * π * Complex.I) • innerCoordMul V v (𝓕 T) :=
  TemperedDistribution.fourier_lineDerivOp_eq T v

/-- **[BDeS04b, Lemma 3.4 (i)]: `∂T*_s = s U*_{s−1}`**, in each direction `v`:
`∂_v T*_s = s ⟨U*_{s−1}⟩_v` for every complex `s`; through the Fourier transform from Lemma 3.3 (i)
and Proposition 4.1. -/
theorem lineDerivOp_tStar (v : V) (s : ℂ) : ∂_{v} (tStar V s) = s • uStar V v (s - 1) := by
  apply tempered_eq_of_fourier_eq
  rw [fourier_lineDerivOp_eq_innerCoordMul, fourier_tStar, innerCoordMul_tStar,
    FourierTransform.fourier_smul, fourier_uStar, smul_smul, smul_smul,
    show -s - (finrank ℝ V : ℂ) + 1 = -(s - 1) - finrank ℝ V by ring]
  congr 1
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  field_simp
  ring

/-- **[BDeS04b, Lemma 3.4 (ii)], the bivector part: `∂U*_s = U*_s ∂`**, i.e.
`∂_u ⟨U*_s⟩_v = ∂_v ⟨U*_s⟩_u` for every complex `s`. -/
theorem lineDerivOp_uStar_comm (u v : V) (s : ℂ) :
    ∂_{u} (uStar V v s) = ∂_{v} (uStar V u s) := by
  apply tempered_eq_of_fourier_eq
  rw [fourier_lineDerivOp_eq_innerCoordMul, fourier_lineDerivOp_eq_innerCoordMul, fourier_uStar,
    fourier_uStar, map_smul, map_smul, innerCoordMul_uStar_comm]

/-- **[BDeS04b, Lemma 3.4 (ii)], the scalar part: `∂U*_s = −2π T*_{s−1}`**, i.e.
`∑ᵢ ∂_{bᵢ} ⟨U*_s⟩_{bᵢ} = 2π T*_{s−1}` (`∂U = ∑ eᵢeⱼ ∂ᵢUⱼ` has scalar part `−∑ ∂ᵢUᵢ`), for every
complex `s`. -/
theorem sum_lineDerivOp_uStar {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) (s : ℂ) :
    ∑ i, ∂_{b i} (uStar V (b i) s) = (2 * π : ℂ) • tStar V (s - 1) := by
  apply tempered_eq_of_fourier_eq
  have hsum : 𝓕 (∑ i, ∂_{b i} (uStar V (b i) s)) = ∑ i, 𝓕 (∂_{b i} (uStar V (b i) s)) :=
    map_sum (FourierTransform.fourierCLM ℂ 𝓢'(V, ℂ)) _ Finset.univ
  rw [hsum]
  simp_rw [fourier_lineDerivOp_eq_innerCoordMul, fourier_uStar, map_smul, smul_smul]
  rw [← Finset.smul_sum, sum_innerCoordMul_uStar, FourierTransform.fourier_smul, fourier_tStar,
    show -s - (finrank ℝ V : ℂ) + 1 = -(s - 1) - finrank ℝ V by ring]
  congr 1
  ring_nf
  rw [Complex.I_sq]
  ring

/-! ## The Euler and the spherical Dirac operator: [BDeS04b, Lemma 3.5] -/

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
/-- **The Leibniz rule on tempered distributions**: `∂_v(⟨x, u⟩T) = ⟨x, u⟩∂_vT + ⟨u, v⟩T`. -/
theorem lineDerivOp_innerCoordMul (u v : V) (T : 𝓢'(V, ℂ)) :
    ∂_{v} (innerCoordMul V u T) = innerCoordMul V u (∂_{v} T) + (⟪u, v⟫_ℝ : ℂ) • T := by
  ext φ
  rw [TemperedDistribution.lineDerivOp_apply_apply, add_apply, smul_apply,
    innerCoordMul_apply, innerCoordMul_apply, TemperedDistribution.lineDerivOp_apply_apply,
    lineDerivOp_smulLeftCLM_inner]
  simp only [neg_add, map_add, map_neg, map_smul, smul_eq_mul]
  ring

/-- **`U*_s` is linear in the direction**: `∑ᵢ ⟨bᵢ, v⟩ ⟨U*_s⟩_{bᵢ} = ⟨U*_s⟩_v`. -/
theorem sum_inner_smul_uStar {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) (v : V)
    (s : ℂ) : ∑ i, (⟪b i, v⟫_ℝ : ℂ) • uStar V (b i) s = uStar V v s := by
  ext φ
  rw [sum_apply]
  simp only [smul_apply, smul_eq_mul]
  refine eq_of_eqOn_real_Ioo (Differentiable.fun_sum fun i _ =>
      (differentiable_uStar (b i) φ).const_mul _) (differentiable_uStar v φ)
    (a := 0) (b := 1) one_pos (fun x hx1 _ => ?_) s
  have hd := finrank_pos_real (V := V)
  have hx : -(finrank ℝ V : ℝ) < (x : ℂ).re := by simp only [Complex.ofReal_re]; linarith
  simp_rw [uStar_apply_of_lt _ hx, radialDirFunctional_apply _ hx]
  have hint : ∀ w : V, Integrable (fun y : V =>
      (‖y‖ : ℂ) ^ (x : ℂ) * ((⟪y, w⟫_ℝ / ‖y‖ : ℝ) : ℂ) * φ y) := fun w =>
    integrable_weight_mul_schwartz (aestronglyMeasurable_cpow_norm_mul_inner _ _) hx
      (norm_cpow_norm_mul_inner_le _ _) φ
  calc ∑ i, (⟪b i, v⟫_ℝ : ℂ) * (radialNormalizer V ((x : ℂ) + 1) *
        ∫ y, (‖y‖ : ℂ) ^ (x : ℂ) * ((⟪y, b i⟫_ℝ / ‖y‖ : ℝ) : ℂ) * φ y)
      = radialNormalizer V ((x : ℂ) + 1) * ∫ y, ∑ i, (⟪b i, v⟫_ℝ : ℂ) *
          ((‖y‖ : ℂ) ^ (x : ℂ) * ((⟪y, b i⟫_ℝ / ‖y‖ : ℝ) : ℂ) * φ y) := by
        rw [integral_finsetSum _ (fun i _ => (hint (b i)).const_mul _), Finset.mul_sum]
        congr 1; funext i
        rw [integral_const_mul]; ring
    _ = _ := by
        congr 1; congr 1; funext y
        have h := congrArg (fun r : ℝ => (r : ℂ)) (b.sum_inner_mul_inner y v)
        push_cast at h
        push_cast
        rw [← h, Finset.sum_div, Finset.mul_sum, Finset.sum_mul]
        congr 1; funext i
        ring

/-- **[BDeS04b, Lemma 3.5 (i)] for `T*`: `E[T*_s] = s T*_s`**, `E = ∑ᵢ xᵢ∂ᵢ`:
`∑ᵢ ⟨x, bᵢ⟩ ∂_{bᵢ} T*_s = s T*_s`. -/
theorem sum_innerCoordMul_lineDerivOp_tStar {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)
    (s : ℂ) : ∑ i, innerCoordMul V (b i) (∂_{b i} (tStar V s)) = s • tStar V s := by
  simp_rw [lineDerivOp_tStar, map_smul]
  rw [← Finset.smul_sum, sum_innerCoordMul_uStar, sub_add_cancel]

/-- **[BDeS04b, Lemma 3.5 (i)] for `U*`: `E[U*_s] = s U*_s`**, in each direction `v`. -/
theorem sum_innerCoordMul_lineDerivOp_uStar {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ V) (v : V) (s : ℂ) :
    ∑ i, innerCoordMul V (b i) (∂_{b i} (uStar V v s)) = s • uStar V v s := by
  have h1 : ∀ i, innerCoordMul V (b i) (∂_{b i} (uStar V v s)) =
      ∂_{v} (innerCoordMul V (b i) (uStar V (b i) s)) - (⟪b i, v⟫_ℝ : ℂ) • uStar V (b i) s := by
    intro i
    rw [lineDerivOp_innerCoordMul, lineDerivOp_uStar_comm (b i) v]
    abel
  simp_rw [h1]
  have hs : ∑ i, ∂_{v} (innerCoordMul V (b i) (uStar V (b i) s)) =
      ∂_{v} (∑ i, innerCoordMul V (b i) (uStar V (b i) s)) :=
    (map_sum (LineDeriv.lineDerivOpCLM ℂ 𝓢'(V, ℂ) v) _ _).symm
  rw [Finset.sum_sub_distrib, sum_inner_smul_uStar, hs, sum_innerCoordMul_uStar,
    lineDerivOp_tStar, add_sub_cancel_right]
  module

/-- **[BDeS04b, Lemma 3.5 (ii)] for `T*`: `Γ[T*_s] = 0`**: each angular momentum
`L_{uv} = ⟨x, u⟩∂_v − ⟨x, v⟩∂_u` annihilates `T*_s` (`Γ = −∑_{i<j} eᵢeⱼ L_{ij}`). -/
theorem angularMomentum_tStar (u v : V) (s : ℂ) :
    innerCoordMul V u (∂_{v} (tStar V s)) - innerCoordMul V v (∂_{u} (tStar V s)) = 0 := by
  rw [lineDerivOp_tStar, lineDerivOp_tStar, map_smul, map_smul, innerCoordMul_uStar_comm,
    sub_self]

/-- **[BDeS04b, Lemma 3.5 (ii)] for `U*`, the vector part: `Γ[U*_s] = (d − 1) U*_s`**: the
coefficient of `e_u` in `Γ[∑ eⱼUⱼ] = −∑_{i<j} eᵢeⱼ L_{ij} ∑ₖ eₖUₖ` is `∑ⱼ L_{uj}Uⱼ`. -/
theorem sum_angularMomentum_uStar {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) (u : V)
    (s : ℂ) :
    ∑ i, (innerCoordMul V u (∂_{b i} (uStar V (b i) s)) -
        innerCoordMul V (b i) (∂_{u} (uStar V (b i) s))) =
      ((finrank ℝ V : ℂ) - 1) • uStar V u s := by
  rw [Finset.sum_sub_distrib, ← map_sum, sum_lineDerivOp_uStar, map_smul, innerCoordMul_tStar,
    smul_smul]
  simp_rw [lineDerivOp_uStar_comm u]
  rw [sum_innerCoordMul_lineDerivOp_uStar, sub_add_cancel, ← sub_smul]
  congr 1
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  field_simp
  ring

/-- **[BDeS04b, Lemma 3.5 (ii)] for `U*`, the trivector part**: `Γ[U*_s]` has no trivector part,
`L_{ab}U_c − L_{ac}U_b + L_{bc}U_a = 0`. -/
theorem angularMomentum_uStar_trivector (a b c : V) (s : ℂ) :
    (innerCoordMul V a (∂_{b} (uStar V c s)) - innerCoordMul V b (∂_{a} (uStar V c s))) -
        (innerCoordMul V a (∂_{c} (uStar V b s)) - innerCoordMul V c (∂_{a} (uStar V b s))) +
        (innerCoordMul V b (∂_{c} (uStar V a s)) - innerCoordMul V c (∂_{b} (uStar V a s))) =
      0 := by
  rw [lineDerivOp_uStar_comm b c, lineDerivOp_uStar_comm a c, lineDerivOp_uStar_comm a b]
  abel

/-- **[BDeS04b, Lemma 3.5 (iii)] for `U*`: `(E + Γ)[U*_s] = (s + d − 1) U*_s`**, the vector part
`E⟨U*_s⟩_u + ∑ⱼ L_{uj}⟨U*_s⟩ⱼ = (s + d − 1)⟨U*_s⟩_u`. -/
theorem euler_add_angularMomentum_uStar {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)
    (u : V) (s : ℂ) :
    ∑ i, innerCoordMul V (b i) (∂_{b i} (uStar V u s)) +
        ∑ i, (innerCoordMul V u (∂_{b i} (uStar V (b i) s)) -
          innerCoordMul V (b i) (∂_{u} (uStar V (b i) s))) =
      (s + finrank ℝ V - 1) • uStar V u s := by
  rw [sum_innerCoordMul_lineDerivOp_uStar, sum_angularMomentum_uStar]
  module

/-! ## Convolution with `T*` and `U*`: the Fourier symbols of [BDeS04b, §5] -/

variable (V) in
/-- The reflected translate `z ↦ f(y − z)` of a Schwartz function. -/
def schwartzReflectTranslate (y : V) : 𝓢(V, ℂ) →L[ℂ] 𝓢(V, ℂ) :=
  (SchwartzMap.compSubConstCLM ℂ y).comp
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ))

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
theorem schwartzReflectTranslate_apply (y : V) (f : 𝓢(V, ℂ)) (z : V) :
    schwartzReflectTranslate V y f z = f (y - z) := by
  simp [schwartzReflectTranslate, neg_sub]

/-- **The convolution `T ∗ f` of a tempered distribution with a Schwartz function**,
`(T ∗ f)(y) = ⟨T, f(y − ·)⟩`. -/
def temperedConvolve (T : 𝓢'(V, ℂ)) (f : 𝓢(V, ℂ)) (y : V) : ℂ :=
  T (schwartzReflectTranslate V y f)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
theorem temperedConvolve_smul (c : ℂ) (T : 𝓢'(V, ℂ)) (f : 𝓢(V, ℂ)) (y : V) :
    temperedConvolve (c • T) f y = c * temperedConvolve T f y := rfl

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
theorem temperedConvolve_sum {ι : Type*} (t : Finset ι) (c : ι → ℂ) (T : ι → 𝓢'(V, ℂ))
    (f : 𝓢(V, ℂ)) (y : V) :
    temperedConvolve (∑ i ∈ t, c i • T i) f y = ∑ i ∈ t, c i * temperedConvolve (T i) f y := by
  simp [temperedConvolve]

omit [Nontrivial V] in
/-- `𝓕⁻[f(y − ·)](ξ) = e^{2πi⟨y, ξ⟩} 𝓕f(ξ)`. -/
theorem fourierInv_schwartzReflectTranslate (y : V) (f : 𝓢(V, ℂ)) (ξ : V) :
    𝓕⁻ (schwartzReflectTranslate V y f) ξ =
      Complex.exp (↑(2 * π * ⟪y, ξ⟫_ℝ) * Complex.I) * 𝓕 f ξ := by
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq', SchwartzMap.fourier_coe, Real.fourier_eq',
    ← integral_const_mul]
  simp_rw [schwartzReflectTranslate_apply]
  have h := integral_sub_left_eq_self (fun w : V =>
    Complex.exp (↑(2 * π * ⟪y - w, ξ⟫_ℝ) * Complex.I) • f w) volume y
  simp only [sub_sub_cancel] at h
  rw [h]
  congr 1; funext w
  rw [smul_eq_mul, smul_eq_mul, ← mul_assoc, ← Complex.exp_add, inner_sub_left]
  congr 2
  push_cast
  ring

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
/-- `∂_v[f(y − ·)] = −(∂_v f)(y − ·)`. -/
theorem lineDerivOp_schwartzReflectTranslate (y v : V) (f : 𝓢(V, ℂ)) :
    ∂_{v} (schwartzReflectTranslate V y f) = -schwartzReflectTranslate V y (∂_{v} f) := by
  ext z
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, neg_apply, schwartzReflectTranslate_apply,
    SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have hfun : ⇑(schwartzReflectTranslate V y f) = fun w => f (y - w) :=
    funext (schwartzReflectTranslate_apply y f)
  have hd : HasFDerivAt (fun w => f (y - w)) ((fderiv ℝ f (y - z)).comp (-ContinuousLinearMap.id ℝ V))
      z :=
    (f.differentiableAt.hasFDerivAt).comp z ((hasFDerivAt_id z).const_sub y)
  rw [hfun, hd.fderiv]
  simp

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
/-- `Δ[f(y − ·)] = (Δf)(y − ·)`. -/
theorem laplacian_schwartzReflectTranslate [FiniteDimensional ℝ V] (y : V) (f : 𝓢(V, ℂ)) :
    Δ (schwartzReflectTranslate V y f) = schwartzReflectTranslate V y (Δ f) := by
  rw [SchwartzMap.laplacian_eq_sum (stdOrthonormalBasis ℝ V),
    SchwartzMap.laplacian_eq_sum (stdOrthonormalBasis ℝ V), map_sum]
  simp_rw [lineDerivOp_schwartzReflectTranslate, LineDeriv.lineDerivOp_neg,
    lineDerivOp_schwartzReflectTranslate, neg_neg]

/-- **[BDeS04b, §5], the Dirac operator as a convolution**: `∂f = −2π Γ(d/2 + 1)/π^{d/2+1} U*_{−d−1} ∗ f`,
in each direction `v`: `∂_v f(y) = −2π Γ(d/2 + 1)/π^{d/2+1} ⟨U*_{−d−1} ∗ f⟩_v(y)`. -/
theorem temperedConvolve_uStar_neg_finrank_sub_one (v : V) (f : 𝓢(V, ℂ)) (y : V) :
    temperedConvolve (((-(2 * π * Real.Gamma (finrank ℝ V / 2 + 1) /
      π ^ ((finrank ℝ V : ℝ) / 2 + 1)) : ℝ) : ℂ) • uStar V v (-(finrank ℝ V : ℂ) - 1)) f y =
      ∂_{v} f y := by
  have h := uStar_neg_finrank_sub_two_mul_sub_one (V := V) 0 v (schwartzReflectTranslate V y f)
  simp only [Nat.cast_zero, mul_zero, sub_zero, pow_zero, one_mul, Function.iterate_zero, id,
    zero_add, pow_one, add_zero] at h
  rw [temperedConvolve, smul_apply, h, lineDerivOp_schwartzReflectTranslate, neg_apply,
    schwartzReflectTranslate_apply, sub_zero, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul]
  have hπ : (0 : ℝ) < π := pi_pos
  have hG : 0 < Real.Gamma (finrank ℝ V / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hc : -(2 * π * Real.Gamma (finrank ℝ V / 2 + 1) / π ^ ((finrank ℝ V : ℝ) / 2 + 1)) *
      (π ^ ((finrank ℝ V : ℝ) / 2) / (2 * Real.Gamma (finrank ℝ V / 2 + 1))) = -1 := by
    rw [Real.rpow_add hπ, Real.rpow_one]
    field_simp
  rw [hc]
  push_cast
  ring

/-- **[BDeS04b, §5], the Laplace operator as a convolution**:
`−Δf = 4 Γ(d/2 + 1)/π^{d/2−1} T*_{−d−2} ∗ f`. -/
theorem temperedConvolve_tStar_neg_finrank_sub_two (f : 𝓢(V, ℂ)) (y : V) :
    temperedConvolve ((((4 * Real.Gamma (finrank ℝ V / 2 + 1) /
      π ^ ((finrank ℝ V : ℝ) / 2 - 1)) : ℝ) : ℂ) • tStar V (-(finrank ℝ V : ℂ) - 2)) f y =
      -(Δ f) y := by
  have h := tStar_neg_finrank_sub_two_mul (V := V) 1 (schwartzReflectTranslate V y f)
  simp only [Nat.cast_one, mul_one, pow_one, Function.iterate_one] at h
  rw [temperedConvolve, smul_apply, h, laplacian_schwartzReflectTranslate,
    schwartzReflectTranslate_apply, sub_zero, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul]
  have hπ : (0 : ℝ) < π := pi_pos
  have hG : 0 < Real.Gamma (finrank ℝ V / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hp : 0 < π ^ ((finrank ℝ V : ℝ) / 2 - 1) := Real.rpow_pos_of_pos hπ _
  have hc : 4 * Real.Gamma (finrank ℝ V / 2 + 1) / π ^ ((finrank ℝ V : ℝ) / 2 - 1) *
      (π ^ ((finrank ℝ V : ℝ) / 2 - 1) / (2 ^ 2 * Real.Gamma (finrank ℝ V / 2 + 1))) = 1 := by
    field_simp; norm_num
  rw [hc]
  push_cast
  ring

/-- **[BDeS04b, §5], the Hilbert transform as a convolution and its symbol `iξ`**: with
`H f = −Γ((d+1)/2)/π^{(d+1)/2} U*_{−d} ∗ f`, in each direction `v`,
`⟨H f⟩_v = 𝓕⁻[i ⟨ξ, v⟩/|ξ| 𝓕f]`. -/
theorem temperedConvolve_uStar_neg_finrank (v : V) (f : 𝓢(V, ℂ)) (y : V) :
    temperedConvolve ((((-(Real.Gamma ((finrank ℝ V + 1) / 2) /
      π ^ (((finrank ℝ V : ℝ) + 1) / 2))) : ℝ) : ℂ) • uStar V v (-(finrank ℝ V : ℂ))) f y =
      𝓕⁻ (fun ξ => Complex.I * ((⟪ξ, v⟫_ℝ / ‖ξ‖ : ℝ) : ℂ) * 𝓕 f ξ) y := by
  have hd := finrank_pos_real (V := V)
  rw [temperedConvolve, smul_apply, uStar_apply_of_le v (by simp),
    show -(-(finrank ℝ V : ℂ)) - finrank ℝ V = ((0 : ℝ) : ℂ) by push_cast; ring,
    show ((0 : ℝ) : ℂ) + 1 = ((1 : ℝ) : ℂ) by push_cast; ring, radialNormalizer_ofReal,
    show ((1 : ℝ) + finrank ℝ V) / 2 = ((finrank ℝ V : ℝ) + 1) / 2 by ring,
    radialDirFunctional_apply v (by simp only [Complex.ofReal_re]; linarith), Real.fourierInv_eq']
  simp_rw [fourierInv_schwartzReflectTranslate, Complex.ofReal_zero, Complex.cpow_zero, one_mul]
  rw [smul_eq_mul, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  congr 1; funext ξ
  have hπ : (0 : ℝ) < π := pi_pos
  have hG : 0 < Real.Gamma (((finrank ℝ V : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hc : -(Real.Gamma (((finrank ℝ V : ℝ) + 1) / 2) / π ^ (((finrank ℝ V : ℝ) + 1) / 2)) *
      (π ^ (((finrank ℝ V : ℝ) + 1) / 2) / Real.Gamma (((finrank ℝ V : ℝ) + 1) / 2)) = -1 := by
    field_simp
  have hc' : ((-(Real.Gamma (((finrank ℝ V : ℝ) + 1) / 2) /
      π ^ (((finrank ℝ V : ℝ) + 1) / 2)) : ℝ) : ℂ) *
      ((π ^ (((finrank ℝ V : ℝ) + 1) / 2) / Real.Gamma (((finrank ℝ V : ℝ) + 1) / 2) : ℝ) : ℂ) =
        -1 := by
    rw [← Complex.ofReal_mul, hc]; push_cast; ring
  rw [smul_eq_mul, real_inner_comm ξ y]
  linear_combination (-Complex.I * ((⟪ξ, v⟫_ℝ / ‖ξ‖ : ℝ) : ℂ) *
    Complex.exp (↑(2 * π * ⟪ξ, y⟫_ℝ) * Complex.I) * 𝓕 f ξ) * hc'

/-- **[BDeS04b, §5], the Hilbert–Dirac operator as a convolution and its symbol `2πρ`**: with
`H∂ f = 2π Γ((d+1)/2)/π^{(d+1)/2} T*_{−d−1} ∗ f`, `H∂ f = 𝓕⁻[2π|ξ| 𝓕f]`. -/
theorem temperedConvolve_tStar_neg_finrank_sub_one (f : 𝓢(V, ℂ)) (y : V) :
    temperedConvolve ((((2 * π * Real.Gamma ((finrank ℝ V + 1) / 2) /
      π ^ (((finrank ℝ V : ℝ) + 1) / 2)) : ℝ) : ℂ) • tStar V (-(finrank ℝ V : ℂ) - 1)) f y =
      𝓕⁻ (fun ξ => ((2 * π * ‖ξ‖ : ℝ) : ℂ) * 𝓕 f ξ) y := by
  have hd := finrank_pos_real (V := V)
  rw [temperedConvolve, smul_apply, tStar_apply_of_le (by simp),
    show -(-(finrank ℝ V : ℂ) - 1) - finrank ℝ V = ((1 : ℝ) : ℂ) by push_cast; ring,
    radialNormalizer_ofReal, show ((1 : ℝ) + finrank ℝ V) / 2 = ((finrank ℝ V : ℝ) + 1) / 2 by ring,
    radialPowerFunctional_apply (by simp only [Complex.ofReal_re]; linarith), Real.fourierInv_eq']
  simp_rw [fourierInv_schwartzReflectTranslate, Complex.ofReal_one, Complex.cpow_one]
  rw [smul_eq_mul, ← integral_const_mul, ← integral_const_mul]
  congr 1; funext ξ
  have hπ : (0 : ℝ) < π := pi_pos
  have hG : 0 < Real.Gamma (((finrank ℝ V : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hc : 2 * π * Real.Gamma (((finrank ℝ V : ℝ) + 1) / 2) / π ^ (((finrank ℝ V : ℝ) + 1) / 2) *
      (π ^ (((finrank ℝ V : ℝ) + 1) / 2) / Real.Gamma (((finrank ℝ V : ℝ) + 1) / 2)) = 2 * π := by
    field_simp
  have hc' : ((2 * π * Real.Gamma (((finrank ℝ V : ℝ) + 1) / 2) /
      π ^ (((finrank ℝ V : ℝ) + 1) / 2) : ℝ) : ℂ) *
      ((π ^ (((finrank ℝ V : ℝ) + 1) / 2) / Real.Gamma (((finrank ℝ V : ℝ) + 1) / 2) : ℝ) : ℂ) =
        2 * π := by
    rw [← Complex.ofReal_mul, hc]; push_cast; ring
  rw [smul_eq_mul, real_inner_comm ξ y]
  push_cast at hc' ⊢
  linear_combination ((‖ξ‖ : ℂ) * Complex.exp (2 * π * (⟪ξ, y⟫_ℝ : ℂ) * Complex.I) * 𝓕 f ξ) * hc'

/-- **[BDeS04b, Example 1]: `F[ω] = −i Γ((d+1)/2)/π^{(d+1)/2} U*_{−d}`**, in each direction `v`:
`∫ ⟨x, v⟩/|x| 𝓕φ = −i Γ((d+1)/2)/π^{(d+1)/2} ⟨U*_{−d}, φ⟩_v`, from Proposition 4.1 (ii) at `s = 0`,
`ω = Γ((d+1)/2)/π^{(d+1)/2} U*_0`. -/
theorem integral_inner_div_norm_mul_fourier (v : V) (φ : 𝓢(V, ℂ)) :
    ∫ x, ((⟪x, v⟫_ℝ / ‖x‖ : ℝ) : ℂ) * 𝓕 φ x =
      -Complex.I * ((Real.Gamma ((finrank ℝ V + 1) / 2) / π ^ (((finrank ℝ V : ℝ) + 1) / 2) : ℝ)
        : ℂ) * uStar V v (-(finrank ℝ V : ℂ)) φ := by
  have hd := finrank_pos_real (V := V)
  have h := congrArg (fun T : 𝓢'(V, ℂ) => T φ) (fourier_uStar (V := V) v 0)
  simp only [TemperedDistribution.fourier_apply, smul_apply, smul_eq_mul, neg_zero,
    zero_sub] at h
  rw [show (0 : ℂ) = ((0 : ℝ) : ℂ) by simp,
    uStar_apply_of_lt v (by simp only [Complex.ofReal_re]; linarith),
    radialDirFunctional_apply v (by simp only [Complex.ofReal_re]; linarith),
    show ((0 : ℝ) : ℂ) + 1 = ((1 : ℝ) : ℂ) by push_cast; ring, radialNormalizer_ofReal,
    show ((1 : ℝ) + finrank ℝ V) / 2 = (finrank ℝ V + 1) / 2 by ring] at h
  simp_rw [Complex.ofReal_zero, Complex.cpow_zero, one_mul] at h
  have hπ : (0 : ℝ) < π := pi_pos
  have hG : 0 < Real.Gamma ((finrank ℝ V + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hN : ((Real.Gamma ((finrank ℝ V + 1) / 2) / π ^ (((finrank ℝ V : ℝ) + 1) / 2) : ℝ) : ℂ) *
      ((π ^ (((finrank ℝ V : ℝ) + 1) / 2) / Real.Gamma ((finrank ℝ V + 1) / 2) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul]
    have : Real.Gamma ((finrank ℝ V + 1) / 2) / π ^ (((finrank ℝ V : ℝ) + 1) / 2) *
        (π ^ (((finrank ℝ V : ℝ) + 1) / 2) / Real.Gamma ((finrank ℝ V + 1) / 2)) = 1 := by
      field_simp
    rw [this, Complex.ofReal_one]
  calc ∫ x, ((⟪x, v⟫_ℝ / ‖x‖ : ℝ) : ℂ) * 𝓕 φ x
      = ((Real.Gamma ((finrank ℝ V + 1) / 2) / π ^ (((finrank ℝ V : ℝ) + 1) / 2) : ℝ) : ℂ) *
          (((π ^ (((finrank ℝ V : ℝ) + 1) / 2) / Real.Gamma ((finrank ℝ V + 1) / 2) : ℝ) : ℂ) *
            ∫ x, ((⟪x, v⟫_ℝ / ‖x‖ : ℝ) : ℂ) * 𝓕 φ x) := by
        rw [← mul_assoc, hN, one_mul]
    _ = _ := by rw [h]; ring

/-! ## The symbols of the operators `E`, `Γ`, `∂_r` and `∂_ω`: [BDeS04b, Propositions 5.1–5.2] -/

variable (V) in
/-- The Euler operator `E f(x) = ∑ᵢ xᵢ ∂ᵢ f(x) = ∂f(x)[x]` on Schwartz functions. -/
def eulerSchwartz (f : 𝓢(V, ℂ)) : 𝓢(V, ℂ) :=
  ∑ i, SchwartzMap.smulLeftCLM ℂ (fun x : V => ⟪x, stdOrthonormalBasis ℝ V i⟫_ℝ)
    (∂_{stdOrthonormalBasis ℝ V i} f)

omit [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
theorem eulerSchwartz_apply (f : 𝓢(V, ℂ)) (x : V) : eulerSchwartz V f x = fderiv ℝ f x x := by
  set b := stdOrthonormalBasis ℝ V
  have hg : ∀ i, (fun x : V => ⟪x, b i⟫_ℝ).HasTemperateGrowth := fun i =>
    ((innerSL ℝ).flip (b i)).hasTemperateGrowth
  have hx : fderiv ℝ (f : V → ℂ) x x = fderiv ℝ (f : V → ℂ) x (∑ i, ⟪b i, x⟫_ℝ • b i) := by
    rw [b.sum_repr']
  rw [hx]
  simp only [eulerSchwartz, sum_apply, map_sum, map_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [SchwartzMap.smulLeftCLM_apply_apply (hg i), SchwartzMap.lineDerivOp_apply_eq_fderiv,
    real_inner_comm x]

omit [Nontrivial V] in
/-- **[BDeS04b, Proposition 5.1], `F{E} = −(d + E)`** (`fourier_fderiv_self`, [Bra24b, §2 (i)]):
`F[Ef] = −(d F[f] + E F[f])`. -/
theorem fourier_eulerSchwartz (f : 𝓢(V, ℂ)) :
    𝓕 (eulerSchwartz V f) = -((finrank ℝ V : ℂ) • 𝓕 f + eulerSchwartz V (𝓕 f)) := by
  ext y
  have h := congrFun (fourier_fderiv_self f) y
  have hfun : (fun x => fderiv ℝ (f : V → ℂ) x x) = ⇑(eulerSchwartz V f) :=
    funext fun x => (eulerSchwartz_apply f x).symm
  rw [hfun] at h
  rw [SchwartzMap.fourier_coe, h, neg_apply, add_apply, smul_apply, eulerSchwartz_apply,
    smul_eq_mul, ← SchwartzMap.fourier_coe]

omit [Nontrivial V] in
/-- **[BDeS04b, Proposition 5.1], `F{−∂x} = F{m + E − Γ} = −(E + Γ)`, scalar part**:
`F[(d + E)f] = −E F[f]`. -/
theorem fourier_finrank_smul_add_eulerSchwartz (f : 𝓢(V, ℂ)) :
    𝓕 ((finrank ℝ V : ℂ) • f + eulerSchwartz V f) = -eulerSchwartz V (𝓕 f) := by
  rw [FourierTransform.fourier_add, FourierTransform.fourier_smul, fourier_eulerSchwartz]
  abel

omit [Nontrivial V] in
/-- **[BDeS04b, Proposition 5.1], `F{x∂ + ∂x} = F{−(m + 2E)} = m + 2E`, scalar part**. -/
theorem fourier_neg_finrank_smul_add_two_smul_eulerSchwartz (f : 𝓢(V, ℂ)) :
    𝓕 (-((finrank ℝ V : ℂ) • f + (2 : ℂ) • eulerSchwartz V f)) =
      (finrank ℝ V : ℂ) • 𝓕 f + (2 : ℂ) • eulerSchwartz V (𝓕 f) := by
  rw [FourierTransform.fourier_neg, FourierTransform.fourier_add, FourierTransform.fourier_smul,
    FourierTransform.fourier_smul, fourier_eulerSchwartz]
  match_scalars <;> ring_nf

omit [Nontrivial V] in
/-- **[BDeS04b, §5], the anti-invariance of `E + d/2`**: `F[(E + d/2) f] = −(E + d/2) F[f]`. -/
theorem fourier_eulerSchwartz_add_half_finrank (f : 𝓢(V, ℂ)) :
    𝓕 (eulerSchwartz V f + ((finrank ℝ V : ℂ) / 2) • f) =
      -(eulerSchwartz V (𝓕 f) + ((finrank ℝ V : ℂ) / 2) • 𝓕 f) := by
  rw [FourierTransform.fourier_add, FourierTransform.fourier_smul, fourier_eulerSchwartz]
  match_scalars <;> ring_nf

variable (V) in
/-- The angular momentum `L_{uv} f = ⟨x, u⟩∂_v f − ⟨x, v⟩∂_u f` on Schwartz functions; the
spherical Dirac operator is `Γ = −∑_{i<j} eᵢeⱼ L_{ij}`. -/
def angularSchwartz (u v : V) (f : 𝓢(V, ℂ)) : 𝓢(V, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun x : V => ⟪x, u⟫_ℝ) (∂_{v} f) -
    SchwartzMap.smulLeftCLM ℂ (fun x : V => ⟪x, v⟫_ℝ) (∂_{u} f)

omit [Nontrivial V] in
/-- **[BDeS04b, Proposition 5.1], `F{Γ} = Γ`**, componentwise `F[L_{uv} f] = L_{uv} F[f]`
(`fourier_smulLeftCLM_inner_lineDerivOp_apply`; [Bra24b, §2 (ii)]). -/
theorem fourier_angularSchwartz (u v : V) (f : 𝓢(V, ℂ)) :
    𝓕 (angularSchwartz V u v f) = angularSchwartz V u v (𝓕 f) := by
  have hu : (fun x : V => ⟪x, u⟫_ℝ).HasTemperateGrowth := ((innerSL ℝ).flip u).hasTemperateGrowth
  have hv : (fun x : V => ⟪x, v⟫_ℝ).HasTemperateGrowth := ((innerSL ℝ).flip v).hasTemperateGrowth
  ext y
  have hsub : ∀ A B : 𝓢(V, ℂ), 𝓕 (A - B) = 𝓕 A - 𝓕 B := fun A B =>
    map_sub (FourierTransform.fourierCLM ℂ 𝓢(V, ℂ)) A B
  rw [angularSchwartz, angularSchwartz, hsub, sub_apply, sub_apply,
    fourier_smulLeftCLM_inner_lineDerivOp_apply, fourier_smulLeftCLM_inner_lineDerivOp_apply,
    SchwartzMap.smulLeftCLM_apply_apply hu, SchwartzMap.smulLeftCLM_apply_apply hv]
  simp only [Complex.real_smul, real_inner_comm u v]
  ring

/-- `∂_r f(x) = ∂f(x)[x/|x|]`, the radial derivative (`0` at the origin). -/
def radialDerivFun (f : 𝓢(V, ℂ)) (x : V) : ℂ := fderiv ℝ f x (‖x‖⁻¹ • x)

/-- **[BDeS04b, Proposition 5.2], `F{∂_r} = −2π (−Δ)^{−1/2}[m + E]`**, `d ≥ 2`: with
`(−Δ)^{−1/2}[g] = ½ Γ((d−1)/2)/π^{(d+1)/2} T*_{1−d} ∗ g`,
`F[∂_r f](y) = −2π (−Δ)^{−1/2}[(d + E) F[f]](y)`. -/
theorem fourier_radialDerivFun (hd : 2 ≤ finrank ℝ V) (f : 𝓢(V, ℂ)) (y : V) :
    𝓕 (radialDerivFun f) y =
      -2 * π * ((Real.Gamma (((finrank ℝ V : ℝ) - 1) / 2) /
        (2 * π ^ (((finrank ℝ V : ℝ) + 1) / 2)) : ℝ) : ℂ) *
        temperedConvolve (tStar V (1 - finrank ℝ V))
          ((finrank ℝ V : ℂ) • 𝓕 f + eulerSchwartz V (𝓕 f)) y := by
  have hd2 : (2 : ℝ) ≤ finrank ℝ V := by exact_mod_cast hd
  set g : 𝓢(V, ℂ) := (finrank ℝ V : ℂ) • 𝓕 f + eulerSchwartz V (𝓕 f) with hgdef
  have hg : g = -𝓕 (eulerSchwartz V f) := by rw [fourier_eulerSchwartz, neg_neg]
  have hFg : ∀ ξ, 𝓕 g ξ = -(eulerSchwartz V f) (-ξ) := fun ξ => by
    rw [hg, FourierTransform.fourier_neg, neg_apply, fourier_fourier_apply]
  rw [temperedConvolve, tStar_apply_of_neg (by simp; linarith),
    show -(1 - (finrank ℝ V : ℂ)) - finrank ℝ V = ((-1 : ℝ) : ℂ) by push_cast; ring,
    radialNormalizer_ofReal, radialPowerFunctional_apply (by simp; linarith)]
  simp_rw [fourierInv_schwartzReflectTranslate, hFg]
  -- the integral over `ξ` becomes `−F[∂_r f](y)` after `ξ ↦ −ξ`
  have hint : (∫ ξ, (‖ξ‖ : ℂ) ^ ((-1 : ℝ) : ℂ) *
      (Complex.exp (↑(2 * π * ⟪y, ξ⟫_ℝ) * Complex.I) * -(eulerSchwartz V f) (-ξ))) =
      -𝓕 (radialDerivFun f) y := by
    rw [Real.fourier_eq', ← integral_neg]
    have h := integral_neg_eq_self (fun ξ : V => (‖ξ‖ : ℂ) ^ ((-1 : ℝ) : ℂ) *
      (Complex.exp (↑(2 * π * ⟪y, ξ⟫_ℝ) * Complex.I) * -(eulerSchwartz V f) (-ξ))) volume
    rw [← h]
    congr 1; funext x
    simp only [norm_neg, neg_neg, inner_neg_right, eulerSchwartz_apply, radialDerivFun]
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · have hn : (‖x‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hx
      rw [map_smul, Complex.ofReal_neg, Complex.ofReal_one, Complex.cpow_neg_one, real_inner_comm,
        Complex.real_smul, smul_eq_mul]
      push_cast
      ring_nf
  rw [hint]
  have hπ : (0 : ℝ) < π := pi_pos
  have hG : 0 < Real.Gamma (((finrank ℝ V : ℝ) - 1) / 2) :=
    Real.Gamma_pos_of_pos (by linarith)
  have hc : 2 * π * (Real.Gamma (((finrank ℝ V : ℝ) - 1) / 2) /
      (2 * π ^ (((finrank ℝ V : ℝ) + 1) / 2))) *
      (π ^ (((-1 : ℝ) + finrank ℝ V) / 2) / Real.Gamma (((-1 : ℝ) + finrank ℝ V) / 2)) = 1 := by
    rw [show ((-1 : ℝ) + finrank ℝ V) / 2 = ((finrank ℝ V : ℝ) - 1) / 2 by ring,
      show ((finrank ℝ V : ℝ) + 1) / 2 = ((finrank ℝ V : ℝ) - 1) / 2 + 1 by ring,
      Real.rpow_add hπ, Real.rpow_one]
    field_simp
  have hc' : (2 * π : ℂ) * ((Real.Gamma (((finrank ℝ V : ℝ) - 1) / 2) /
      (2 * π ^ (((finrank ℝ V : ℝ) + 1) / 2)) : ℝ) : ℂ) *
      ((π ^ (((-1 : ℝ) + finrank ℝ V) / 2) / Real.Gamma (((-1 : ℝ) + finrank ℝ V) / 2) : ℝ) : ℂ) =
        1 := by
    have h1 := congrArg (fun r : ℝ => (r : ℂ)) hc
    push_cast at h1 ⊢
    linear_combination h1
  linear_combination (-(𝓕 (radialDerivFun f) y)) * hc'

/-- **[BDeS04b, Proposition 5.2], the core of `F{∂_ω} = iH[Γ]`**: for a Schwartz function `h`, with
`H g = −Γ((d+1)/2)/π^{(d+1)/2} U*_{−d} ∗ g` in the direction `u`,
`F[⟨ω, u⟩ h] = i ⟨H F[h]⟩_u`. -/
theorem fourier_inner_div_norm_mul (u : V) (h : 𝓢(V, ℂ)) (y : V) :
    𝓕 (fun x => ((⟪x, u⟫_ℝ / ‖x‖ : ℝ) : ℂ) * h x) y =
      Complex.I * temperedConvolve ((((-(Real.Gamma ((finrank ℝ V + 1) / 2) /
        π ^ (((finrank ℝ V : ℝ) + 1) / 2))) : ℝ) : ℂ) • uStar V u (-(finrank ℝ V : ℂ))) (𝓕 h) y := by
  rw [temperedConvolve_uStar_neg_finrank, Real.fourierInv_eq', Real.fourier_eq',
    ← integral_const_mul]
  conv_lhs => rw [← integral_neg_eq_self]
  congr 1; funext x
  simp only [fourier_fourier_apply, norm_neg, inner_neg_left, smul_eq_mul]
  push_cast
  have he : Complex.exp (-2 * (π : ℂ) * -(⟪x, y⟫_ℝ : ℂ) * Complex.I) =
      Complex.exp (2 * π * (⟪x, y⟫_ℝ : ℂ) * Complex.I) := by ring_nf
  rw [he]
  linear_combination (-(Complex.exp (2 * π * (⟪x, y⟫_ℝ : ℂ) * Complex.I) *
    ((⟪x, u⟫_ℝ : ℂ) / (‖x‖ : ℂ)) * h (-x))) * Complex.I_sq

/-- **[BDeS04b, Proposition 5.2], `F{∂_ω} = iH[Γ]`**, componentwise: `∂_ω f = ωΓf` has the components
`⟨ω, u⟩ L_{vw} f`, and `F[⟨ω, u⟩ L_{vw} f] = i ⟨H[L_{vw} F[f]]⟩_u`. -/
theorem fourier_inner_div_norm_mul_angularSchwartz (u v w : V) (f : 𝓢(V, ℂ)) (y : V) :
    𝓕 (fun x => ((⟪x, u⟫_ℝ / ‖x‖ : ℝ) : ℂ) * angularSchwartz V v w f x) y =
      Complex.I * temperedConvolve ((((-(Real.Gamma ((finrank ℝ V + 1) / 2) /
        π ^ (((finrank ℝ V : ℝ) + 1) / 2))) : ℝ) : ℂ) • uStar V u (-(finrank ℝ V : ℂ)))
        (angularSchwartz V v w (𝓕 f)) y := by
  rw [fourier_inner_div_norm_mul, fourier_angularSchwartz]

/-! ## Riesz's and Horváth's kernels: [BDeS04b, §6] -/

/-- `T*_{−d} = π^{d/2}/Γ(d/2) δ`. -/
theorem tStar_neg_finrank : tStar V (-(finrank ℝ V : ℂ)) =
    ((π ^ ((finrank ℝ V : ℝ) / 2) / Real.Gamma (finrank ℝ V / 2) : ℝ) : ℂ) •
      TemperedDistribution.delta (0 : V) := by
  ext φ
  have h := tStar_neg_finrank_sub_two_mul (V := V) 0 φ
  simp only [Nat.cast_zero, mul_zero, sub_zero, pow_zero, one_mul, Function.iterate_zero, id,
    add_zero] at h
  rw [h, smul_apply, TemperedDistribution.delta_apply, smul_eq_mul]

/-- **[BDeS04b, §6], the fundamental solution of the Dirac operator**:
`∂(−Γ(d/2)/(2π^{d/2+1}) U*_{1−d}) = δ`, its scalar part
`Γ(d/2)/(2π^{d/2+1}) ∑ᵢ ∂_{bᵢ} ⟨U*_{1−d}⟩_{bᵢ} = δ` (Lemma 3.4 (ii)); the bivector part vanishes by
`lineDerivOp_uStar_comm`. -/
theorem sum_lineDerivOp_uStar_one_sub_finrank {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) :
    ((Real.Gamma (finrank ℝ V / 2) / (2 * π ^ ((finrank ℝ V : ℝ) / 2 + 1)) : ℝ) : ℂ) •
      ∑ i, ∂_{b i} (uStar V (b i) (1 - finrank ℝ V)) = TemperedDistribution.delta (0 : V) := by
  rw [sum_lineDerivOp_uStar, show (1 : ℂ) - finrank ℝ V - 1 = -(finrank ℝ V : ℂ) by ring,
    tStar_neg_finrank, smul_smul, smul_smul]
  have hπ : (0 : ℝ) < π := pi_pos
  have hd := finrank_pos_real (V := V)
  have hG : 0 < Real.Gamma (finrank ℝ V / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hc : Real.Gamma (finrank ℝ V / 2) / (2 * π ^ ((finrank ℝ V : ℝ) / 2 + 1)) * (2 * π) *
      (π ^ ((finrank ℝ V : ℝ) / 2) / Real.Gamma (finrank ℝ V / 2)) = 1 := by
    rw [Real.rpow_add hπ, Real.rpow_one]
    field_simp
  have hc' : ((Real.Gamma (finrank ℝ V / 2) / (2 * π ^ ((finrank ℝ V : ℝ) / 2 + 1)) : ℝ) : ℂ) *
      (2 * π) * ((π ^ ((finrank ℝ V : ℝ) / 2) / Real.Gamma (finrank ℝ V / 2) : ℝ) : ℂ) = 1 := by
    have h1 := congrArg (fun r : ℝ => (r : ℂ)) hc
    push_cast at h1 ⊢
    linear_combination h1
  rw [hc', one_smul]

/-- **[BDeS04b, §6], Horváth's Newtonian kernel `N₁`**: `Γ(d/2)/(2π^{d/2+1}) U*_{1−d}` is the
function `(1/a_d) ω/r^{d−1} = Γ(d/2)/(2π^{d/2}) ⟨x, v⟩/|x|^d`, in each direction `v`. -/
theorem uStar_one_sub_finrank_apply (v : V) (φ : 𝓢(V, ℂ)) :
    ((Real.Gamma (finrank ℝ V / 2) / (2 * π ^ ((finrank ℝ V : ℝ) / 2 + 1)) : ℝ) : ℂ) *
      uStar V v (1 - finrank ℝ V) φ =
      ∫ x, ((Real.Gamma (finrank ℝ V / 2) / (2 * π ^ ((finrank ℝ V : ℝ) / 2)) *
        (⟪x, v⟫_ℝ / ‖x‖ ^ finrank ℝ V) : ℝ) : ℂ) * φ x := by
  have hd := finrank_pos_real (V := V)
  have hae : ∀ᵐ x : V, x ≠ 0 := by rw [ae_iff]; simp
  rw [show (1 : ℂ) - finrank ℝ V = ((1 - finrank ℝ V : ℝ) : ℂ) by push_cast; ring,
    uStar_apply_of_lt v (by simp only [Complex.ofReal_re]; linarith),
    radialDirFunctional_apply v (by simp only [Complex.ofReal_re]; linarith),
    show ((1 - finrank ℝ V : ℝ) : ℂ) + 1 = ((2 - finrank ℝ V : ℝ) : ℂ) by push_cast; ring,
    radialNormalizer_ofReal, show (2 - (finrank ℝ V : ℝ) + finrank ℝ V) / 2 = 1 by ring,
    Real.rpow_one, Real.Gamma_one, div_one, ← mul_assoc, ← Complex.ofReal_mul,
    ← integral_const_mul]
  refine integral_congr_ae (hae.mono fun x hx => ?_)
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  simp only
  rw [← mul_assoc, cpow_norm_mul_inner_div_eq hx, ← Complex.ofReal_mul]
  congr 2
  have hπ : (0 : ℝ) < π := pi_pos
  rw [show (1 - (finrank ℝ V : ℝ) - 1) = -(finrank ℝ V : ℝ) by ring, Real.rpow_neg hn.le,
    Real.rpow_natCast, Real.rpow_add hπ, Real.rpow_one]
  field_simp

/-- **Riesz's kernels in the normalization of [BDeS04b, §6]**:
`R_α = Γ((d − α)/2)/(2^α π^{(α+d)/2}) T*_{α−d}`. -/
def rieszStar (α : ℝ) : 𝓢'(V, ℂ) :=
  ((Real.Gamma ((finrank ℝ V - α) / 2) / (2 ^ α * π ^ ((α + finrank ℝ V) / 2)) : ℝ) : ℂ) •
    tStar V ((α : ℂ) - finrank ℝ V)

/-- **[BDeS04b, §6], `F[R_α] = (2πρ)^{−α}`** for `α < d`: `⟨F[R_α], φ⟩ = ∫ (2π|ξ|)^{−α} φ(ξ) dξ`. -/
theorem fourier_rieszStar {α : ℝ} (hα : α < finrank ℝ V) (φ : 𝓢(V, ℂ)) :
    𝓕 (rieszStar (V := V) α) φ = ∫ ξ, (((2 * π * ‖ξ‖) ^ (-α) : ℝ) : ℂ) * φ ξ := by
  rw [rieszStar, FourierTransform.fourier_smul, fourier_tStar, smul_apply,
    show -((α : ℂ) - finrank ℝ V) - finrank ℝ V = ((-α : ℝ) : ℂ) by push_cast; ring,
    tStar_apply_of_lt (by simp only [Complex.ofReal_re]; linarith),
    radialPowerFunctional_apply (by simp only [Complex.ofReal_re]; linarith),
    radialNormalizer_ofReal, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul,
    ← integral_const_mul]
  congr 1; funext ξ
  have hπ : (0 : ℝ) < π := pi_pos
  have hG : 0 < Real.Gamma ((finrank ℝ V - α) / 2) := Real.Gamma_pos_of_pos (by linarith)
  rw [← mul_assoc, ← Complex.ofReal_cpow (norm_nonneg ξ), ← Complex.ofReal_mul,
    Real.mul_rpow (by positivity) (norm_nonneg ξ), Real.mul_rpow (by norm_num) hπ.le]
  congr 2
  rw [show (-α + finrank ℝ V) / 2 = (finrank ℝ V - α) / 2 by ring,
    show (α + (finrank ℝ V : ℝ)) / 2 = (finrank ℝ V - α) / 2 + α by ring, Real.rpow_add hπ,
    Real.rpow_neg (by norm_num), Real.rpow_neg hπ.le]
  have h2 : (2 : ℝ) ^ α * 2 ^ (-α) = 1 := by rw [← Real.rpow_add (by norm_num)]; simp
  field_simp
  rw [h2]

/-- **[BDeS04b, §6], `R_{−2l} = (−Δ)ˡδ = 2^{2l}Γ(d/2 + l)/π^{d/2−l} T*_{−d−2l}`**:
`⟨R_{−2l}, φ⟩ = ((−Δ)ˡφ)(0)`. -/
theorem rieszStar_neg_two_mul (l : ℕ) (φ : 𝓢(V, ℂ)) :
    rieszStar (V := V) (-(2 * l : ℝ)) φ =
      (-1) ^ l * ((fun ψ : 𝓢(V, ℂ) => Δ ψ)^[l] φ) 0 := by
  rw [rieszStar, smul_apply, show ((-(2 * l : ℝ) : ℝ) : ℂ) - finrank ℝ V =
    -(finrank ℝ V : ℂ) - 2 * l by push_cast; ring, tStar_neg_finrank_sub_two_mul, smul_eq_mul,
    ← mul_assoc, ← Complex.ofReal_mul]
  have hπ : (0 : ℝ) < π := pi_pos
  have hl : (0 : ℝ) ≤ l := l.cast_nonneg
  have hd := finrank_pos_real (V := V)
  have hG : 0 < Real.Gamma (finrank ℝ V / 2 + l) := Real.Gamma_pos_of_pos (by positivity)
  have hc : Real.Gamma ((finrank ℝ V - -(2 * l : ℝ)) / 2) /
      (2 ^ (-(2 * l : ℝ)) * π ^ ((-(2 * l : ℝ) + finrank ℝ V) / 2)) *
      (π ^ ((finrank ℝ V : ℝ) / 2 - l) / (2 ^ (2 * l) * Real.Gamma (finrank ℝ V / 2 + l))) = 1 := by
    rw [show (finrank ℝ V - -(2 * l : ℝ)) / 2 = finrank ℝ V / 2 + l by ring,
      show (-(2 * l : ℝ) + finrank ℝ V) / 2 = (finrank ℝ V : ℝ) / 2 - l by ring,
      Real.rpow_neg (by norm_num), show (2 : ℝ) ^ (2 * (l : ℝ)) = 2 ^ (2 * l) by
        rw [← Real.rpow_natCast]; push_cast; ring_nf]
    field_simp
  rw [hc, Complex.ofReal_one, one_mul]

/-- **[BDeS04b, §6], Horváth's kernels `N_α = −∇R_{α+1} = Γ((d−α+1)/2)/(2^α π^{(α+d+1)/2}) U*_{α−d}`**,
in each direction `v`, for `α ≠ d − 1` (where `R_{α+1}` is Riesz's logarithmic kernel). -/
theorem neg_lineDerivOp_rieszStar {α : ℝ} (hα : α ≠ finrank ℝ V - 1) (v : V) :
    -∂_{v} (rieszStar (V := V) (α + 1)) =
      ((Real.Gamma ((finrank ℝ V - α + 1) / 2) / (2 ^ α * π ^ ((α + finrank ℝ V + 1) / 2)) : ℝ)
        : ℂ) • uStar V v ((α : ℂ) - finrank ℝ V) := by
  rw [rieszStar, LineDeriv.lineDerivOp_smul, lineDerivOp_tStar, smul_smul, ← neg_smul,
    show ((α + 1 : ℝ) : ℂ) - finrank ℝ V - 1 = (α : ℂ) - finrank ℝ V by push_cast; ring]
  congr 1
  have hπ : (0 : ℝ) < π := pi_pos
  have hz : ((finrank ℝ V : ℝ) - α - 1) / 2 ≠ 0 := by
    intro h; apply hα; linarith
  have hΓ := Real.Gamma_add_one hz
  rw [show ((finrank ℝ V : ℝ) - α - 1) / 2 + 1 = (finrank ℝ V - α + 1) / 2 by ring] at hΓ
  rw [show (finrank ℝ V - (α + 1)) / 2 = ((finrank ℝ V : ℝ) - α - 1) / 2 by ring,
    show (α + 1 + (finrank ℝ V : ℝ)) / 2 = (α + finrank ℝ V + 1) / 2 by ring, hΓ,
    Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
  push_cast
  field_simp
  ring


/-! ## Riesz's normalization of the Fourier transform: [BDeS04b, §6] -/

variable (V) in
/-- **Riesz's Fourier transform** `F′[φ](x) = (2π)^{−d} ∫ φ(ξ) e^{−i⟨x, ξ⟩} dξ = (2π)^{−d} 𝓕φ(x/2π)`,
the normalization of [BDeS04b, §6] (after M. Riesz). -/
def rieszFourierSchwartz (φ : 𝓢(V, ℂ)) : 𝓢(V, ℂ) :=
  (((2 * π) ^ (-(finrank ℝ V : ℝ)) : ℝ) : ℂ) •
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (dilationCLE V (2 * π)⁻¹
      (inv_ne_zero Real.two_pi_pos.ne')) (𝓕 φ)

omit [Nontrivial V] in
/-- `F′[φ](x) = (2π)^{−d} ∫ e^{−i⟨ξ, x⟩} φ(ξ) dξ`. -/
theorem rieszFourierSchwartz_apply (φ : 𝓢(V, ℂ)) (x : V) :
    rieszFourierSchwartz V φ x = (((2 * π) ^ (-(finrank ℝ V : ℝ)) : ℝ) : ℂ) *
      ∫ ξ, Complex.exp (-(⟪ξ, x⟫_ℝ : ℂ) * Complex.I) * φ ξ := by
  rw [rieszFourierSchwartz, smul_apply, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
    Function.comp_apply, dilationCLE_apply, SchwartzMap.fourier_coe, Real.fourier_eq', smul_eq_mul]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only [smul_eq_mul, real_inner_smul_right]
  congr 2
  push_cast
  field_simp

omit [Nontrivial V] in
/-- **`F′ = (2π)^{−d/2} F`**, `F` the unitary Fourier transform. -/
theorem rieszFourierSchwartz_eq_unitaryFourier (φ : 𝓢(V, ℂ)) :
    rieszFourierSchwartz V φ =
      (((2 * π) ^ (-(finrank ℝ V : ℝ) / 2) : ℝ) : ℂ) • unitaryFourier V ℂ φ := by
  ext x
  rw [rieszFourierSchwartz_apply, smul_apply, unitaryFourier_apply, Complex.real_smul, smul_eq_mul,
    ← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add (by positivity)]
  congr 1
  · congr 2; ring
  · congr 1; funext ξ
    rw [smul_eq_mul, mul_comm Complex.I, neg_mul]

omit [Nontrivial V] in
/-- `F′[φ] = 𝓕[χ]` for `χ(η) = (2π)^d φ(2πη)`. -/
theorem rieszFourierSchwartz_eq_fourier (φ : 𝓢(V, ℂ)) :
    rieszFourierSchwartz V φ = (((2 * π) ^ (-(finrank ℝ V : ℝ)) : ℝ) : ℂ) •
      𝓕 ((((2 * π) ^ (finrank ℝ V : ℝ) : ℝ) : ℂ) •
        SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (dilationCLE V (2 * π) Real.two_pi_pos.ne') φ) := by
  have hπ : (0 : ℝ) < 2 * π := by positivity
  ext x
  rw [rieszFourierSchwartz, smul_apply, smul_apply, FourierTransform.fourier_smul, smul_apply]
  congr 1
  rw [SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply, dilationCLE_apply,
    SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq, smul_eq_mul]
  have h := Measure.integral_comp_smul (μ := (volume : Measure V))
    (fun y : V => 𝐞 (-⟪(2 * π)⁻¹ • y, x⟫_ℝ) • φ y) (2 * π)
  have hc : ((2 * π : ℝ) ^ (finrank ℝ V : ℝ) : ℝ) * |((2 * π) ^ finrank ℝ V)⁻¹| = 1 := by
    rw [abs_of_pos (inv_pos.2 (pow_pos hπ _)), Real.rpow_natCast, mul_inv_cancel₀ (pow_ne_zero _
      hπ.ne')]
  have hfun : (fun v : V => 𝐞 (-⟪v, x⟫_ℝ) •
      ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (dilationCLE V (2 * π) Real.two_pi_pos.ne') φ) v)) =
      fun v => 𝐞 (-⟪(2 * π)⁻¹ • ((2 * π) • v), x⟫_ℝ) • φ ((2 * π) • v) := by
    funext v
    rw [SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply, dilationCLE_apply,
      smul_smul, inv_mul_cancel₀ Real.two_pi_pos.ne', one_smul]
  rw [hfun, h, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, hc, Complex.ofReal_one, one_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [real_inner_smul_left, real_inner_smul_right]

/-- **[BDeS04b, §6], p. 9, `F′[R_α] = (2π)^{−m} ρ^{−α}`** with Riesz's transform `F′`, for `α < d`:
`⟨R_α, F′φ⟩ = (2π)^{−d} ∫ |ξ|^{−α} φ(ξ) dξ`. -/
theorem rieszStar_rieszFourierSchwartz {α : ℝ} (hα : α < finrank ℝ V) (φ : 𝓢(V, ℂ)) :
    rieszStar (V := V) α (rieszFourierSchwartz V φ) =
      (((2 * π) ^ (-(finrank ℝ V : ℝ)) : ℝ) : ℂ) * ∫ ξ, ((‖ξ‖ ^ (-α) : ℝ) : ℂ) * φ ξ := by
  have hπ : (0 : ℝ) < 2 * π := by positivity
  rw [rieszFourierSchwartz_eq_fourier, map_smul, smul_eq_mul]
  congr 1
  rw [← TemperedDistribution.fourier_apply, fourier_rieszStar hα]
  have h := Measure.integral_comp_smul (μ := (volume : Measure V))
    (fun ξ : V => ((‖ξ‖ ^ (-α) : ℝ) : ℂ) * φ ξ) (2 * π)
  rw [abs_of_pos (inv_pos.2 (pow_pos hπ _))] at h
  have hfun : (fun ξ : V => (((2 * π * ‖ξ‖) ^ (-α) : ℝ) : ℂ) *
      ((((2 * π) ^ (finrank ℝ V : ℝ) : ℝ) : ℂ) •
        SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (dilationCLE V (2 * π) Real.two_pi_pos.ne') φ) ξ) =
      fun ξ => (((2 * π) ^ (finrank ℝ V : ℝ) : ℝ) : ℂ) *
        (((‖(2 * π) • ξ‖ ^ (-α) : ℝ) : ℂ) * φ ((2 * π) • ξ)) := by
    funext ξ
    rw [smul_apply, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
      dilationCLE_apply, norm_smul, Real.norm_of_nonneg hπ.le, smul_eq_mul]
    ring
  rw [hfun, integral_const_mul, h, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
    Real.rpow_natCast, mul_inv_cancel₀ (pow_ne_zero _ hπ.ne'), Complex.ofReal_one, one_mul]

/-! ## Witnesses for the errata -/

/-- A smooth bump of radii `1/2` and `1` about `c`. -/
def halfUnitBump (c : V) : ContDiffBump c := ⟨1 / 2, 1, by norm_num, by norm_num⟩

variable (V) in
/-- The bump `halfUnitBump c` as a complex Schwartz function. -/
def bumpSchwartz (c : V) : 𝓢(V, ℂ) := contDiffBumpSchwartz (halfUnitBump c)

omit [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
theorem bumpSchwartz_apply (c x : V) : bumpSchwartz V c x = ((halfUnitBump c x : ℝ) : ℂ) := rfl

omit [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
theorem bumpSchwartz_self (c : V) : bumpSchwartz V c c = 1 := by
  rw [bumpSchwartz_apply, (halfUnitBump c).one_of_mem_closedBall (Metric.mem_closedBall_self
    (by norm_num [halfUnitBump])), Complex.ofReal_one]

omit [Nontrivial V] in
/-- `∫ |x|^t β_c > 0` for the bump `β_c` about `c`, `‖c‖ = 2`, real `t > −d`. -/
theorem integral_rpow_norm_mul_bump_pos {t : ℝ} (ht : -(finrank ℝ V : ℝ) < t) {c : V}
    (hc : ‖c‖ = 2) : 0 < ∫ x, ‖x‖ ^ t * halfUnitBump c x := by
  set κ : ℝ := min 1 (3 ^ t)
  have hκ : 0 < κ := lt_min one_pos (by positivity)
  have hβi : Integrable (fun x => (halfUnitBump c) x) :=
    (halfUnitBump c).continuous.integrable_of_hasCompactSupport (halfUnitBump c).hasCompactSupport
  have hi : Integrable (fun x => ‖x‖ ^ t * (halfUnitBump c) x) := by
    have := integrable_norm_rpow_mul_schwartz (bumpSchwartz V c) ht
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp only
    rw [bumpSchwartz_apply, Complex.norm_real, Real.norm_of_nonneg (halfUnitBump c).nonneg]
  refine (mul_pos hκ ((halfUnitBump c).integral_pos (μ := volume))).trans_le ?_
  rw [← integral_const_mul]
  refine integral_mono (hβi.const_mul κ) hi fun x => ?_
  by_cases hx : x ∈ Metric.ball c 1
  · have hd : ‖x - c‖ < 1 := by rwa [Metric.mem_ball, dist_eq_norm] at hx
    have h1 : 1 ≤ ‖x‖ := by
      have := norm_sub_norm_le c x; rw [norm_sub_rev] at this; linarith
    have h3 : ‖x‖ ≤ 3 := by have := norm_sub_norm_le x c; linarith
    have hk : κ ≤ ‖x‖ ^ t := by
      rcases le_total 0 t with h0 | h0
      · exact (min_le_left _ _).trans (Real.one_le_rpow h1 h0)
      · exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos (by linarith) h3 h0)
    exact mul_le_mul_of_nonneg_right hk (halfUnitBump c).nonneg
  · have h0 : (halfUnitBump c) x = 0 := by
      rw [← Function.notMem_support, (halfUnitBump c).support_eq]
      simpa [halfUnitBump] using hx
    simp [h0]

omit [Nontrivial V] in
/-- The bump about a point at distance `2` from the origin has `∫ |y|² β > 0`. -/
theorem integral_norm_sq_mul_bump_pos {c : V} (hc : ‖c‖ = 2) :
    0 < ∫ x, ‖x‖ ^ 2 * halfUnitBump c x := by
  simpa only [Real.rpow_two] using integral_rpow_norm_mul_bump_pos (t := 2)
    (by linarith [(Nat.cast_nonneg (finrank ℝ V) : (0 : ℝ) ≤ finrank ℝ V)]) hc

/-- **Erratum to [BDeS04b, §4], p. 6**: the printed `F[∂^{2l}δ] = (2π)ˡ |y|^{2l}` fails at `l = 1`;
`neg_one_pow_mul_iterate_laplacian_fourier_apply_zero` has `(2π)^{2l}`. -/
theorem not_forall_iterate_laplacian_fourier_printed :
    ¬ ∀ (l : ℕ) (φ : 𝓢(V, ℂ)), (-1) ^ l * ((fun ψ : 𝓢(V, ℂ) => Δ ψ)^[l] (𝓕 φ)) 0 =
      ∫ y, ((2 * π) ^ l * ‖y‖ ^ (2 * l) : ℂ) * φ y := by
  intro h
  obtain ⟨c, hc⟩ := exists_norm_eq V (by norm_num : (0 : ℝ) ≤ 2)
  have h1 := h 1 (bumpSchwartz V c)
  rw [neg_one_pow_mul_iterate_laplacian_fourier_apply_zero] at h1
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = ∫ x, ‖x‖ ^ 2 * halfUnitBump c x := ⟨_, rfl⟩
  have hK : ∫ y, (‖y‖ : ℂ) ^ 2 * bumpSchwartz V c y = (K : ℂ) := by
    simp_rw [bumpSchwartz_apply]
    rw [hKdef, ← integral_complex_ofReal]
    congr 1; funext y
    push_cast; ring
  have e1 : ∫ y, ((2 * π) ^ (2 * 1) * ‖y‖ ^ (2 * 1) : ℂ) * bumpSchwartz V c y =
      (2 * π) ^ 2 * (K : ℂ) := by
    rw [← hK, ← integral_const_mul]; congr 1; funext y; ring
  have e2 : ∫ y, ((2 * π) ^ 1 * ‖y‖ ^ (2 * 1) : ℂ) * bumpSchwartz V c y =
      (2 * π) * (K : ℂ) := by
    rw [← hK, ← integral_const_mul]; congr 1; funext y; ring
  rw [e1, e2] at h1
  have hKp : (K : ℂ) ≠ 0 := by rw [hKdef]; exact_mod_cast (integral_norm_sq_mul_bump_pos hc).ne'
  have hπ : (2 * π : ℂ) ≠ 0 := by
    have : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
    exact mul_ne_zero two_ne_zero this
  have h4 : (2 * π : ℂ) ^ 2 = 2 * π := mul_right_cancel₀ hKp h1
  have h3 : (2 * π : ℂ) = 1 := by
    have : (2 * π : ℂ) * (2 * π) = 2 * π * 1 := by rw [← sq, h4, mul_one]
    exact mul_left_cancel₀ hπ this
  have : (2 * π : ℝ) = 1 := by exact_mod_cast h3
  linarith [Real.two_le_pi]

omit [Nontrivial V] in
/-- **[BDeS04b, §5], `F{−Δ} = 4π²ρ²`**: `F[−Δf] = 4π²|y|² F[f]` (`fourier_laplacian`). -/
theorem fourier_neg_laplacian (f : 𝓢(V, ℂ)) (y : V) :
    𝓕 (-(Δ f)) y = ((4 * π ^ 2 * ‖y‖ ^ 2 : ℝ) : ℂ) * 𝓕 f y := by
  rw [FourierTransform.fourier_neg, neg_apply, SchwartzMap.fourier_coe, fourier_laplacian,
    ← SchwartzMap.fourier_coe]
  push_cast
  ring

/-- **Erratum to [BDeS04b, §5], p. 8**: the printed `F[−Δ[f]] = 4πρ² F[f]` fails;
`fourier_neg_laplacian` has `4π²ρ²`. -/
theorem not_forall_fourier_neg_laplacian_printed :
    ¬ ∀ (f : 𝓢(V, ℂ)) (y : V), 𝓕 (-(Δ f)) y = ((4 * π * ‖y‖ ^ 2 : ℝ) : ℂ) * 𝓕 f y := by
  intro h
  obtain ⟨c, hc⟩ := exists_norm_eq V (by norm_num : (0 : ℝ) ≤ 1)
  have hF : 𝓕 (𝓕⁻ (bumpSchwartz V c)) = bumpSchwartz V c :=
    FourierTransform.fourier_fourierInv_eq _
  have h1 := h (𝓕⁻ (bumpSchwartz V c)) c
  rw [fourier_neg_laplacian, hF, bumpSchwartz_self, hc, mul_one, mul_one] at h1
  have h2 : (4 * π ^ 2 * 1 ^ 2 : ℝ) = 4 * π * 1 ^ 2 := by exact_mod_cast h1
  nlinarith [Real.two_le_pi]

/-- `π^{z+1}/Γ(z + 1) · 2z = 2π · π^z/Γ(z)`, `z ≠ 0`. -/
theorem rpow_div_Gamma_add_one_mul (z : ℝ) (hz : z ≠ 0) :
    π ^ (z + 1) / Gamma (z + 1) * (2 * z) = 2 * π * (π ^ z / Gamma z) := by
  rw [Real.Gamma_add_one hz, Real.rpow_add pi_pos, Real.rpow_one]
  by_cases hG : Gamma z = 0
  · simp [hG]
  · field_simp

theorem sqrt_pi_pow (n : ℕ) : Real.sqrt π ^ n = π ^ ((n : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul pi_pos.le]
  ring_nf

end ClassicalAnalysis
