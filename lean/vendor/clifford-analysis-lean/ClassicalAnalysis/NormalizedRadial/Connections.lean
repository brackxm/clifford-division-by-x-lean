/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.NormalizedRadial.Convolution
public import ClassicalAnalysis.Fourier.HilbertDiracPowerFourier
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Riesz potentials and the operators linking `T*_λ` and `U*_λ`

[BDKDE04, §§3–4] and [BDKDE04b, §§3, 4, 6, 8], on an `m`-dimensional Euclidean space `V`: the
Riesz potentials of the first and second kind `𝒫_T^γ[f] = T*_{γ−m} ∗ f`, `𝒫_U^γ[f] = U*_{γ−m} ∗ f`
and their relation to Riesz's kernels; the compositions `I^λ ∘ I^μ`, `J^λ ∘ I^μ`, `J^λ ∘ J^μ`; the
four convolution operators `∂δ ∗`, `𝓗 ∗`, `Δδ ∗`, `𝓗∂ ∗` on the families `T*`, `U*` and their
four multiplication counterparts `ix`, `iω`, `r²`, `r`; with the printed forms that fail.

* `rieszKernel`, `rieszKernelJ` — Riesz's `R_γ = Γ((m − γ)/2)/(2^γπ^{(γ+m)/2}) T*_{γ−m}` and
  `−Γ((m − γ + 1)/2)/(2^γπ^{(γ+m+1)/2}) U*_{γ−m}` (the kernels of `I^γ` and `J^γ`), complex `γ`;
* `temperedConvolve_tStar_sub_finrank`, `temperedConvolve_tStar_neg_sub_two_mul`,
  `temperedConvolve_uStar_sub_finrank`, `temperedConvolve_uStar_neg_sub_two_mul_sub_one` — the
  Riesz potentials as integrals for `Re γ > 0` and as derivatives at `γ = −2l`, `−2l − 1`;
* `isTemperedConvolution_rieszKernel`, `isTemperedConvolution_rieszKernelJ_rieszKernel`,
  `isTemperedConvolutionSum_rieszKernelJ` — `R_λ ∗ R_μ = R_{λ+μ}`, `J_λ ∗ R_μ = J_{λ+μ}`,
  `−∑ᵢ J_{λ,i} ∗ J_{μ,i} = R_{λ+μ}` (Horváth's `N⃗_λ ∗ N⃗_μ = −R_{λ+μ}`), genuine;
* the Hilbert and Hilbert–Dirac transforms of `T*_λ`, `U*_λ` and the multiplications by `iω`, `r`;
* `not_forall_isTemperedProduct_iomega_tStar_printed` and the other `_printed` theorems — the
  printed forms of [BDKDE04b, §6] that fail.
* `rieszKernelJ_zero`, `uStar_eq_smul_rieszKernelJ`, `isFunctionDist_rieszKernel`,
  `isFunctionDist_neg_rieszKernelJ` — [BDKDE06, §§3–4, 6, 8]: `𝓗 = J⁰`, `R_α` and Horváth's `N⃗` as
  functions; `neg_hilbertConst_smul_utConv`, `hilbertDirac_smul_ttConv` and their twins — the
  Hilbert and Hilbert–Dirac transforms of `T*`, `U*` continued through the convolutions;
  `lineDerivOp_hilbertKernelStar_comm` — `𝓗∂ = ∂𝓗`.

Clifford-free.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter Topology Module
open scoped SchwartzMap FourierTransform InnerProductSpace LineDeriv Laplacian

namespace ClassicalAnalysis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [Nontrivial V]

/-! ## Test functions on which `T*` and `U*` do not vanish -/

/-- `T*_t` does not vanish on the bump about `c`, `‖c‖ = 2`, real `t > −d`. -/
theorem tStar_bump_ne_zero {t : ℝ} (ht : -(finrank ℝ V : ℝ) < t) {c : V} (hc : ‖c‖ = 2) :
    tStar V t (bumpSchwartz V c) ≠ 0 := by
  have hd := finrank_pos_real (V := V)
  rw [(isFunctionDist_tStar (by simpa using ht)).apply, radialNormalizer_ofReal]
  have he : ∀ x : V, ((π ^ ((t + finrank ℝ V) / 2) / Real.Gamma ((t + finrank ℝ V) / 2) : ℝ) : ℂ) *
      (‖x‖ : ℂ) ^ (t : ℂ) * bumpSchwartz V c x = (((π ^ ((t + finrank ℝ V) / 2) /
        Real.Gamma ((t + finrank ℝ V) / 2)) * (‖x‖ ^ t * halfUnitBump c x) : ℝ) : ℂ) := fun x => by
    rw [bumpSchwartz_apply, ← Complex.ofReal_cpow (norm_nonneg x)]; push_cast; ring
  simp_rw [he]
  rw [integral_complex_ofReal, integral_const_mul, Complex.ofReal_ne_zero]
  exact (mul_pos (div_pos (Real.rpow_pos_of_pos pi_pos _) (Real.Gamma_pos_of_pos (by linarith)))
    (integral_rpow_norm_mul_bump_pos ht hc)).ne'

/-- `U*_t` does not vanish on the bump about `2v/‖v‖`, real `t > −d`, `v ≠ 0`. -/
theorem uStar_bump_ne_zero {v : V} (hv : v ≠ 0) {t : ℝ} (ht : -(finrank ℝ V : ℝ) < t) :
    uStar V v t (bumpSchwartz V ((2 / ‖v‖) • v)) ≠ 0 := by
  have hd := finrank_pos_real (V := V)
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
  set c : V := (2 / ‖v‖) • v
  have hc : ‖c‖ = 2 := by rw [norm_smul, Real.norm_of_nonneg (by positivity)]; field_simp
  rw [(isFunctionDist_uStar v (by simpa using ht)).apply, show (t : ℂ) + 1 = ((t + 1 : ℝ) : ℂ) by
    push_cast; ring, radialNormalizer_ofReal]
  have he : ∀ x : V, ((π ^ ((t + 1 + finrank ℝ V) / 2) / Real.Gamma ((t + 1 + finrank ℝ V) / 2) :
      ℝ) : ℂ) * ((‖x‖ : ℂ) ^ (t : ℂ) * ((⟪x, v⟫_ℝ / ‖x‖ : ℝ) : ℂ)) * bumpSchwartz V c x =
        (((π ^ ((t + 1 + finrank ℝ V) / 2) / Real.Gamma ((t + 1 + finrank ℝ V) / 2)) *
          (‖x‖ ^ t * (⟪x, v⟫_ℝ / ‖x‖) * (halfUnitBump c) x) : ℝ) : ℂ) := fun x => by
    rw [bumpSchwartz_apply, ← Complex.ofReal_cpow (norm_nonneg x)]; push_cast; ring
  simp_rw [he]
  rw [integral_complex_ofReal, integral_const_mul, Complex.ofReal_ne_zero]
  refine (mul_pos (div_pos (Real.rpow_pos_of_pos pi_pos _) (Real.Gamma_pos_of_pos (by linarith)))
    ?_).ne'
  -- on the ball, `⟨x, v⟩/‖x‖ ≥ ‖v‖/3`
  have hi : Integrable (fun x => ‖x‖ ^ t * (⟪x, v⟫_ℝ / ‖x‖) * (halfUnitBump c) x) := by
    have := (integrable_norm_rpow_mul_schwartz (bumpSchwartz V c) ht).const_mul ‖v‖
    refine this.mono' (((measurable_norm.pow_const t).mul ((continuous_id.inner
      continuous_const).measurable.div measurable_norm)).mul (halfUnitBump c).continuous.measurable).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [bumpSchwartz_apply, Complex.norm_real, Real.norm_of_nonneg (halfUnitBump c).nonneg,
      norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_of_nonneg (halfUnitBump c).nonneg,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) t)]
    have := abs_inner_div_norm_le x v
    have hr := Real.rpow_nonneg (norm_nonneg x) t
    have hb := (halfUnitBump c).nonneg (x := x)
    nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg hr hb)]
  have hpos := integral_rpow_norm_mul_bump_pos ht hc
  have hβ : Integrable (fun x => ‖x‖ ^ t * (halfUnitBump c) x) := by
    have := integrable_norm_rpow_mul_schwartz (bumpSchwartz V c) ht
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp only
    rw [bumpSchwartz_apply, Complex.norm_real, Real.norm_of_nonneg (halfUnitBump c).nonneg]
  refine (mul_pos (by positivity : (0 : ℝ) < ‖v‖ / 3) hpos).trans_le ?_
  rw [← integral_const_mul]
  refine integral_mono (hβ.const_mul _) hi fun x => ?_
  by_cases hx : x ∈ Metric.ball c 1
  · have hd : ‖x - c‖ < 1 := by rwa [Metric.mem_ball, dist_eq_norm] at hx
    have h1 : 1 ≤ ‖x‖ := by
      have := norm_sub_norm_le c x; rw [norm_sub_rev] at this; linarith
    have h3 : ‖x‖ ≤ 3 := by have := norm_sub_norm_le x c; linarith
    have hcv : ⟪c, v⟫_ℝ = 2 * ‖v‖ := by
      simp only [c, inner_smul_left, real_inner_self_eq_norm_sq, conj_trivial]
      field_simp
    have hxv : ‖v‖ ≤ ⟪x, v⟫_ℝ := by
      have h := abs_real_inner_le_norm (x - c) v
      rw [inner_sub_left, hcv] at h
      nlinarith [abs_le.1 h, norm_nonneg v]
    have hq : ‖v‖ / 3 ≤ ⟪x, v⟫_ℝ / ‖x‖ := by
      rw [le_div_iff₀ (by linarith)]; nlinarith
    have hr := Real.rpow_nonneg (norm_nonneg x) t
    calc ‖v‖ / 3 * (‖x‖ ^ t * (halfUnitBump c) x) = ‖x‖ ^ t * (‖v‖ / 3) * (halfUnitBump c) x := by ring
      _ ≤ ‖x‖ ^ t * (⟪x, v⟫_ℝ / ‖x‖) * (halfUnitBump c) x := by gcongr; exact (halfUnitBump c).nonneg
  · have h0 : (halfUnitBump c) x = 0 := by
      rw [← Function.notMem_support, (halfUnitBump c).support_eq]
      simpa [halfUnitBump] using hx
    simp [h0]

/-! ## The Riesz potentials of the first and the second kind -/

omit [Nontrivial V] in
/-- **[BDKDE04, (4.1)], the Riesz potential of the first kind**: for `Re γ > 0`,
`𝒫_T^γ[f](y) = T*_{γ−m} ∗ f (y) = π^{γ/2}/Γ(γ/2) ∫ |y − u|^{γ−m} f(u) du`. -/
theorem temperedConvolve_tStar_sub_finrank {γ : ℂ} (hγ : 0 < γ.re) (f : 𝓢(V, ℂ)) (y : V) :
    temperedConvolve (tStar V (γ - finrank ℝ V)) f y =
      (π : ℂ) ^ (γ / 2) * (Complex.Gamma (γ / 2))⁻¹ *
        ∫ u, (‖y - u‖ : ℂ) ^ (γ - finrank ℝ V) * f u := by
  rw [temperedConvolve_eq_integral_of_isFunctionDist (isFunctionDist_tStar (by simp; linarith)),
    ← integral_const_mul, radialNormalizer, show (γ - (finrank ℝ V : ℂ) + finrank ℝ V) / 2 = γ / 2
      by ring]
  simp only [mul_assoc]

omit [Nontrivial V] in
/-- **[BDKDE04b, §3], the Riesz potential of the second kind**: for `Re γ > 0`,
`𝒫_U^γ[f](y) = U*_{γ−m} ∗ f (y) = π^{(γ+1)/2}/Γ((γ+1)/2) ∫ |y − u|^{γ−m} ⟨(y − u)/|y − u|, v⟩ f(u) du`,
in the direction `v`. -/
theorem temperedConvolve_uStar_sub_finrank (v : V) {γ : ℂ} (hγ : 0 < γ.re) (f : 𝓢(V, ℂ))
    (y : V) :
    temperedConvolve (uStar V v (γ - finrank ℝ V)) f y =
      (π : ℂ) ^ ((γ + 1) / 2) * (Complex.Gamma ((γ + 1) / 2))⁻¹ *
        ∫ u, (‖y - u‖ : ℂ) ^ (γ - finrank ℝ V) * ((⟪y - u, v⟫_ℝ / ‖y - u‖ : ℝ) : ℂ) * f u := by
  rw [temperedConvolve_eq_integral_of_isFunctionDist (isFunctionDist_uStar v (by simp; linarith)),
    ← integral_const_mul, radialNormalizer, show (γ - (finrank ℝ V : ℂ) + 1 + finrank ℝ V) / 2 =
      (γ + 1) / 2 by ring]
  simp only [mul_assoc]

omit [Nontrivial V] [MeasurableSpace V] [BorelSpace V] in
theorem iterate_laplacian_schwartzReflectTranslate (l : ℕ) (y : V) (f : 𝓢(V, ℂ)) :
    (fun ψ : 𝓢(V, ℂ) => Δ ψ)^[l] (schwartzReflectTranslate V y f) =
      schwartzReflectTranslate V y ((fun ψ : 𝓢(V, ℂ) => Δ ψ)^[l] f) := by
  induction l with
  | zero => rfl
  | succ l ih => rw [Function.iterate_succ_apply', ih, laplacian_schwartzReflectTranslate,
      Function.iterate_succ_apply']

/-- **[BDKDE04, §4], `𝒫_T^{−2l}[f] = π^{m/2−l}/(2^{2l}Γ(m/2 + l)) (−Δ)ˡ f`**. -/
theorem temperedConvolve_tStar_neg_sub_two_mul (l : ℕ) (f : 𝓢(V, ℂ)) (y : V) :
    temperedConvolve (tStar V (-(finrank ℝ V : ℂ) - 2 * l)) f y =
      ((π ^ ((finrank ℝ V : ℝ) / 2 - l) / (2 ^ (2 * l) * Real.Gamma (finrank ℝ V / 2 + l)) : ℝ) :
        ℂ) * ((-1) ^ l * ((fun ψ : 𝓢(V, ℂ) => Δ ψ)^[l] f) y) := by
  rw [temperedConvolve, tStar_neg_finrank_sub_two_mul, iterate_laplacian_schwartzReflectTranslate,
    schwartzReflectTranslate_apply, sub_zero]

/-- **[BDKDE04b, §3], `𝒫_U^{−2l−1}[f] = −π^{m/2−l}/(2^{2l+1}Γ(m/2 + l + 1)) ∂^{2l+1} f`**, in the
direction `v`: `(∂^{2l+1}f)_v = ∂_v(−Δ)ˡ f`. -/
theorem temperedConvolve_uStar_neg_sub_two_mul_sub_one (l : ℕ) (v : V) (f : 𝓢(V, ℂ)) (y : V) :
    temperedConvolve (uStar V v (-(finrank ℝ V : ℂ) - 2 * l - 1)) f y =
      -(((π ^ ((finrank ℝ V : ℝ) / 2 - l) /
        (2 ^ (2 * l + 1) * Real.Gamma (finrank ℝ V / 2 + l + 1)) : ℝ) : ℂ) *
        ((-1) ^ l * ((fun ψ : 𝓢(V, ℂ) => Δ ψ)^[l] (∂_{v} f)) y)) := by
  have hneg : ∀ (k : ℕ) (X : 𝓢(V, ℂ)), (fun ψ : 𝓢(V, ℂ) => Δ ψ)^[k] (-X) =
      -((fun ψ : 𝓢(V, ℂ) => Δ ψ)^[k] X) := fun k X => by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply',
        ← SchwartzMap.laplacianCLM_eq', map_neg, SchwartzMap.laplacianCLM_eq']
  rw [temperedConvolve, uStar_neg_finrank_sub_two_mul_sub_one, lineDerivOp_schwartzReflectTranslate,
    hneg, iterate_laplacian_schwartzReflectTranslate, neg_apply,
    schwartzReflectTranslate_apply, sub_zero]
  ring

/-- **[BDKDE04b, §3]: `γ ↦ 𝒫_T^γ[f](y)` is entire.** -/
theorem differentiable_temperedConvolve_tStar (f : 𝓢(V, ℂ)) (y : V) :
    Differentiable ℂ (fun γ : ℂ => temperedConvolve (tStar V (γ - finrank ℝ V)) f y) :=
  (differentiable_tStar _).comp (differentiable_id.sub_const _)

/-- **[BDKDE04b, §3]: `γ ↦ 𝒫_U^γ[f](y)` is entire**, in the direction `v`. -/
theorem differentiable_temperedConvolve_uStar (v : V) (f : 𝓢(V, ℂ)) (y : V) :
    Differentiable ℂ (fun γ : ℂ => temperedConvolve (uStar V v (γ - finrank ℝ V)) f y) :=
  (differentiable_uStar v _).comp (differentiable_id.sub_const _)

variable (V) in
/-- **Riesz's kernel `R_γ = Γ((m − γ)/2)/(2^γπ^{(γ+m)/2}) T*_{γ−m}`**, the kernel of the Riesz
potential `I^γ`, complex `γ` (`rieszStar` for real `γ`). -/
def rieszKernel (γ : ℂ) : 𝓢'(V, ℂ) :=
  (Complex.Gamma ((finrank ℝ V - γ) / 2) * ((2 : ℂ) ^ γ * (π : ℂ) ^ ((γ + finrank ℝ V) / 2))⁻¹) •
    tStar V (γ - finrank ℝ V)

variable (V) in
/-- **The kernel of `J^γ`**, `−Γ((m − γ + 1)/2)/(2^γπ^{(γ+m+1)/2}) U*_{γ−m}` [BDKDE04b, §3], in the
direction `v`; up to the sign, Horváth's `N⃗_γ` [BDKDE04b, §8]. -/
def rieszKernelJ (v : V) (γ : ℂ) : 𝓢'(V, ℂ) :=
  (-(Complex.Gamma ((finrank ℝ V - γ + 1) / 2) *
    ((2 : ℂ) ^ γ * (π : ℂ) ^ ((γ + finrank ℝ V + 1) / 2))⁻¹)) • uStar V v (γ - finrank ℝ V)

omit [Nontrivial V] in
/-- **[BDKDE04, (4.1)]: `𝒫_T^γ = 2^γπ^{(γ+m)/2}/Γ((m − γ)/2) I^γ`** for `γ ≠ m + 2k`: `T*_{γ−m}` is
`2^γπ^{(γ+m)/2}/Γ((m − γ)/2)` times Riesz's kernel. -/
theorem tStar_eq_smul_rieszKernel {γ : ℂ} (h : Complex.Gamma ((finrank ℝ V - γ) / 2) ≠ 0) :
    tStar V (γ - finrank ℝ V) =
      ((2 : ℂ) ^ γ * (π : ℂ) ^ ((γ + finrank ℝ V) / 2) * (Complex.Gamma ((finrank ℝ V - γ) / 2))⁻¹) •
        rieszKernel V γ := by
  rw [rieszKernel, smul_smul]
  have h2 := two_cpow_ne_zero γ
  have hp := pi_cpow_ne_zero ((γ + finrank ℝ V) / 2)
  rw [show (2 : ℂ) ^ γ * (π : ℂ) ^ ((γ + finrank ℝ V) / 2) *
      (Complex.Gamma ((finrank ℝ V - γ) / 2))⁻¹ * (Complex.Gamma ((finrank ℝ V - γ) / 2) *
        ((2 : ℂ) ^ γ * (π : ℂ) ^ ((γ + finrank ℝ V) / 2))⁻¹) = 1 by field_simp, one_smul]

omit [Nontrivial V] in
/-- The kernel `rieszKernel` at real `γ` is `rieszStar` of [BDeS04b]. -/
theorem rieszKernel_ofReal (γ : ℝ) : rieszKernel V γ = rieszStar (V := V) γ := by
  rw [rieszKernel, rieszStar]
  congr 1
  rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2),
    Complex.ofReal_cpow pi_pos.le, ← Complex.Gamma_ofReal, div_eq_mul_inv]
  push_cast
  ring_nf

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
/-- The constants of `R_λ ∗ R_μ = R_{λ+μ}`. -/
theorem rieszConst_mul_convConst {a b : ℂ} (ha : Complex.Gamma ((finrank ℝ V - a) / 2) ≠ 0)
    (hb : Complex.Gamma ((finrank ℝ V - b) / 2) ≠ 0) :
    Complex.Gamma ((finrank ℝ V - a) / 2) * ((2 : ℂ) ^ a * (π : ℂ) ^ ((a + finrank ℝ V) / 2))⁻¹ *
      (Complex.Gamma ((finrank ℝ V - b) / 2) * ((2 : ℂ) ^ b * (π : ℂ) ^ ((b + finrank ℝ V) / 2))⁻¹) *
        convConst V (a - finrank ℝ V) (b - finrank ℝ V) =
      Complex.Gamma ((finrank ℝ V - (a + b)) / 2) *
        ((2 : ℂ) ^ (a + b) * (π : ℂ) ^ ((a + b + finrank ℝ V) / 2))⁻¹ := by
  have h2 : (2 : ℂ) ^ (a + b) = 2 ^ a * 2 ^ b := Complex.cpow_add _ _ two_ne_zero
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  have hp : (π : ℂ) ^ ((a + finrank ℝ V) / 2) * (π : ℂ) ^ ((b + finrank ℝ V) / 2) =
      (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2) * (π : ℂ) ^ ((a + b + finrank ℝ V) / 2) := by
    rw [← Complex.cpow_add _ _ hπ, ← Complex.cpow_add _ _ hπ]; congr 1; ring
  rw [convConst, show -(a - finrank ℝ V + (b - finrank ℝ V) + finrank ℝ V) / 2 =
      (finrank ℝ V - (a + b)) / 2 by ring, show -(a - (finrank ℝ V : ℂ)) / 2 =
      (finrank ℝ V - a) / 2 by ring, show -(b - (finrank ℝ V : ℂ)) / 2 = (finrank ℝ V - b) / 2 by
      ring, h2]
  have hd : (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2) ≠ 0 := pi_cpow_ne_zero _
  have hAB : (2 ^ a * (π : ℂ) ^ ((a + finrank ℝ V) / 2)) * (2 ^ b * (π : ℂ) ^ ((b + finrank ℝ V) / 2))
      = 2 ^ a * 2 ^ b * (π : ℂ) ^ ((a + b + finrank ℝ V) / 2) * (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2) := by
    linear_combination (2 : ℂ) ^ a * 2 ^ b * hp
  calc _ = Complex.Gamma ((finrank ℝ V - (a + b)) / 2) * (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2) *
        ((2 ^ a * (π : ℂ) ^ ((a + finrank ℝ V) / 2)) * (2 ^ b * (π : ℂ) ^ ((b + finrank ℝ V) / 2)))⁻¹ *
        (Complex.Gamma ((finrank ℝ V - a) / 2) * (Complex.Gamma ((finrank ℝ V - a) / 2))⁻¹) *
        (Complex.Gamma ((finrank ℝ V - b) / 2) * (Complex.Gamma ((finrank ℝ V - b) / 2))⁻¹) := by
          rw [mul_inv]; ring
    _ = _ := by
      rw [hAB, mul_inv_cancel₀ ha, mul_inv_cancel₀ hb]
      field_simp

/-- **[BDKDE04b, Remark 4.4 (i)] and Riesz's `R_a ∗ R_b = R_{a+b}` [BDKDE04b, §4]: `I^a ∘ I^b =
I^{a+b}`**, a genuine convolution for `Re a < m`, `Re b < m`, `Re (a + b) < m`. -/
theorem isTemperedConvolution_rieszKernel {a b : ℂ} (ha : a.re < finrank ℝ V)
    (hb : b.re < finrank ℝ V) (hab : (a + b).re < finrank ℝ V) :
    IsTemperedConvolution (rieszKernel V a) (rieszKernel V b) (rieszKernel V (a + b)) := by
  have H := ((isTemperedConvolution_tStar_tStar (V := V) (α := a - finrank ℝ V)
    (β := b - finrank ℝ V) (by simp; linarith) (by simp; linarith)
    (by simp only [Complex.add_re, Complex.sub_re, Complex.natCast_re] at hab ⊢; linarith)).smul_left
      (Complex.Gamma ((finrank ℝ V - a) / 2) * ((2 : ℂ) ^ a * (π : ℂ) ^ ((a + finrank ℝ V) / 2))⁻¹)).smul_right
      (Complex.Gamma ((finrank ℝ V - b) / 2) * ((2 : ℂ) ^ b * (π : ℂ) ^ ((b + finrank ℝ V) / 2))⁻¹)
  rw [smul_smul, smul_smul] at H
  unfold rieszKernel
  convert H using 2
  · rw [← rieszConst_mul_convConst (Complex.Gamma_ne_zero_of_re_pos (by simp; linarith))
      (Complex.Gamma_ne_zero_of_re_pos (by simp; linarith))]
    ring
  · ring_nf

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
/-- The constants of `J_a ∗ R_b = J_{a+b}`. -/
theorem rieszConstJ_mul_convConst {a b : ℂ} (ha : Complex.Gamma ((finrank ℝ V - a + 1) / 2) ≠ 0)
    (hb : Complex.Gamma ((finrank ℝ V - b) / 2) ≠ 0) :
    -(Complex.Gamma ((finrank ℝ V - a + 1) / 2) *
        ((2 : ℂ) ^ a * (π : ℂ) ^ ((a + finrank ℝ V + 1) / 2))⁻¹) *
      (Complex.Gamma ((finrank ℝ V - b) / 2) * ((2 : ℂ) ^ b * (π : ℂ) ^ ((b + finrank ℝ V) / 2))⁻¹) *
        convConst V (a - finrank ℝ V - 1) (b - finrank ℝ V) =
      -(Complex.Gamma ((finrank ℝ V - (a + b) + 1) / 2) *
        ((2 : ℂ) ^ (a + b) * (π : ℂ) ^ ((a + b + finrank ℝ V + 1) / 2))⁻¹) := by
  have h2 : (2 : ℂ) ^ (a + b) = 2 ^ a * 2 ^ b := Complex.cpow_add _ _ two_ne_zero
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  have hp : (π : ℂ) ^ ((a + finrank ℝ V + 1) / 2) * (π : ℂ) ^ ((b + finrank ℝ V) / 2) =
      (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2) * (π : ℂ) ^ ((a + b + finrank ℝ V + 1) / 2) := by
    rw [← Complex.cpow_add _ _ hπ, ← Complex.cpow_add _ _ hπ]; congr 1; ring
  rw [convConst, show -(a - finrank ℝ V - 1 + (b - finrank ℝ V) + finrank ℝ V) / 2 =
      (finrank ℝ V - (a + b) + 1) / 2 by ring, show -(a - (finrank ℝ V : ℂ) - 1) / 2 =
      (finrank ℝ V - a + 1) / 2 by ring, show -(b - (finrank ℝ V : ℂ)) / 2 = (finrank ℝ V - b) / 2 by
      ring, h2]
  have hd : (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2) ≠ 0 := pi_cpow_ne_zero _
  have hAB : (2 ^ a * (π : ℂ) ^ ((a + finrank ℝ V + 1) / 2)) *
      (2 ^ b * (π : ℂ) ^ ((b + finrank ℝ V) / 2)) = 2 ^ a * 2 ^ b *
        (π : ℂ) ^ ((a + b + finrank ℝ V + 1) / 2) * (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2) := by
    linear_combination (2 : ℂ) ^ a * 2 ^ b * hp
  calc _ = -(Complex.Gamma ((finrank ℝ V - (a + b) + 1) / 2) * (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2) *
        ((2 ^ a * (π : ℂ) ^ ((a + finrank ℝ V + 1) / 2)) *
          (2 ^ b * (π : ℂ) ^ ((b + finrank ℝ V) / 2)))⁻¹ *
        (Complex.Gamma ((finrank ℝ V - a + 1) / 2) *
          (Complex.Gamma ((finrank ℝ V - a + 1) / 2))⁻¹) *
        (Complex.Gamma ((finrank ℝ V - b) / 2) * (Complex.Gamma ((finrank ℝ V - b) / 2))⁻¹)) := by
          rw [mul_inv]; ring
    _ = _ := by
      rw [hAB, mul_inv_cancel₀ ha, mul_inv_cancel₀ hb]
      field_simp

/-- **[BDKDE04b, Remark 4.4 (ii)]: `J^a ∘ I^b = I^b ∘ J^a = J^{a+b}`**, in the direction `v`, a
genuine convolution for `Re a < m`, `Re b < m`, `Re (a + b) < m` (printed `I^{a+b}`,
`not_forall_isTemperedConvolution_rieszKernelJ_printed`). -/
theorem isTemperedConvolution_rieszKernelJ_rieszKernel (v : V) {a b : ℂ}
    (ha : a.re < finrank ℝ V) (hb : b.re < finrank ℝ V) (hab : (a + b).re < finrank ℝ V) :
    IsTemperedConvolution (rieszKernelJ V v a) (rieszKernel V b) (rieszKernelJ V v (a + b)) := by
  have H := ((isTemperedConvolution_uStar_tStar (V := V) v (α := a - finrank ℝ V)
    (β := b - finrank ℝ V) (by simp; linarith) (by simp; linarith)
    (by simp only [Complex.add_re, Complex.sub_re, Complex.natCast_re] at hab ⊢; linarith)).smul_left
      (-(Complex.Gamma ((finrank ℝ V - a + 1) / 2) *
        ((2 : ℂ) ^ a * (π : ℂ) ^ ((a + finrank ℝ V + 1) / 2))⁻¹))).smul_right
      (Complex.Gamma ((finrank ℝ V - b) / 2) * ((2 : ℂ) ^ b * (π : ℂ) ^ ((b + finrank ℝ V) / 2))⁻¹)
  rw [smul_smul, smul_smul] at H
  unfold rieszKernelJ rieszKernel
  convert H using 2
  · rw [← rieszConstJ_mul_convConst (Complex.Gamma_ne_zero_of_re_pos (by simp; linarith))
      (Complex.Gamma_ne_zero_of_re_pos (by simp; linarith))]
    ring
  · ring_nf

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
/-- The constants of `−∑ᵢ J_{a,i} ∗ J_{b,i} = R_{a+b}`. -/
theorem rieszConstJ_mul_convConstUU {a b : ℂ} (ha : Complex.Gamma ((finrank ℝ V - a + 1) / 2) ≠ 0)
    (hb : Complex.Gamma ((finrank ℝ V - b + 1) / 2) ≠ 0) :
    -(Complex.Gamma ((finrank ℝ V - a + 1) / 2) *
        ((2 : ℂ) ^ a * (π : ℂ) ^ ((a + finrank ℝ V + 1) / 2))⁻¹) *
      -(Complex.Gamma ((finrank ℝ V - b + 1) / 2) *
        ((2 : ℂ) ^ b * (π : ℂ) ^ ((b + finrank ℝ V + 1) / 2))⁻¹) *
        convConstUU V (a - finrank ℝ V) (b - finrank ℝ V) =
      Complex.Gamma ((finrank ℝ V - (a + b)) / 2) *
        ((2 : ℂ) ^ (a + b) * (π : ℂ) ^ ((a + b + finrank ℝ V) / 2))⁻¹ := by
  have h2 : (2 : ℂ) ^ (a + b) = 2 ^ a * 2 ^ b := Complex.cpow_add _ _ two_ne_zero
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  have hp : (π : ℂ) ^ ((a + finrank ℝ V + 1) / 2) * (π : ℂ) ^ ((b + finrank ℝ V + 1) / 2) =
      (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2 + 1) * (π : ℂ) ^ ((a + b + finrank ℝ V) / 2) := by
    rw [← Complex.cpow_add _ _ hπ, ← Complex.cpow_add _ _ hπ]; congr 1; ring
  rw [convConstUU, show -(a - finrank ℝ V + (b - finrank ℝ V) + finrank ℝ V) / 2 =
      (finrank ℝ V - (a + b)) / 2 by ring, show (1 - (a - (finrank ℝ V : ℂ))) / 2 =
      (finrank ℝ V - a + 1) / 2 by ring, show (1 - (b - (finrank ℝ V : ℂ))) / 2 =
      (finrank ℝ V - b + 1) / 2 by ring, h2]
  have hd : (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2 + 1) ≠ 0 := pi_cpow_ne_zero _
  have hAB : (2 ^ a * (π : ℂ) ^ ((a + finrank ℝ V + 1) / 2)) *
      (2 ^ b * (π : ℂ) ^ ((b + finrank ℝ V + 1) / 2)) = 2 ^ a * 2 ^ b *
        (π : ℂ) ^ ((a + b + finrank ℝ V) / 2) * (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2 + 1) := by
    linear_combination (2 : ℂ) ^ a * 2 ^ b * hp
  calc _ = Complex.Gamma ((finrank ℝ V - (a + b)) / 2) * (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2 + 1) *
        ((2 ^ a * (π : ℂ) ^ ((a + finrank ℝ V + 1) / 2)) *
          (2 ^ b * (π : ℂ) ^ ((b + finrank ℝ V + 1) / 2)))⁻¹ *
        (Complex.Gamma ((finrank ℝ V - a + 1) / 2) *
          (Complex.Gamma ((finrank ℝ V - a + 1) / 2))⁻¹) *
        (Complex.Gamma ((finrank ℝ V - b + 1) / 2) *
          (Complex.Gamma ((finrank ℝ V - b + 1) / 2))⁻¹) := by
          rw [mul_inv]; ring
    _ = _ := by
      rw [hAB, mul_inv_cancel₀ ha, mul_inv_cancel₀ hb]
      field_simp

/-- **[BDKDE04b, Remark 4.4 (iii)]: `J^a ∘ J^b = I^{a+b}`**, the scalar part
`−∑ᵢ J_{a,bᵢ} ∗ J_{b,bᵢ} = R_{a+b}` of the Clifford convolution, a genuine convolution for
`Re a < m`, `Re b < m`, `Re (a + b) < m`; with `N⃗_γ = −J_γ`, Horváth's `N⃗_a ∗ N⃗_b = −R_{a+b}`
[BDKDE04b, §8]. -/
theorem isTemperedConvolutionSum_rieszKernelJ {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℝ V) {a b : ℂ} (ha : a.re < finrank ℝ V) (hb : b.re < finrank ℝ V)
    (hab : (a + b).re < finrank ℝ V) :
    IsTemperedConvolutionSum (fun i => rieszKernelJ V (e i) a) (fun i => rieszKernelJ V (e i) b)
      (-rieszKernel V (a + b)) := by
  have H := ((isTemperedConvolutionSum_uStar_uStar (V := V) e (α := a - finrank ℝ V)
    (β := b - finrank ℝ V) (by simp; linarith) (by simp; linarith)
    (by simp only [Complex.add_re, Complex.sub_re, Complex.natCast_re] at hab ⊢; linarith)).smul_left
      (-(Complex.Gamma ((finrank ℝ V - a + 1) / 2) *
        ((2 : ℂ) ^ a * (π : ℂ) ^ ((a + finrank ℝ V + 1) / 2))⁻¹))).smul_right
      (-(Complex.Gamma ((finrank ℝ V - b + 1) / 2) *
        ((2 : ℂ) ^ b * (π : ℂ) ^ ((b + finrank ℝ V + 1) / 2))⁻¹))
  rw [smul_smul, smul_smul] at H
  unfold rieszKernelJ rieszKernel
  rw [show ∀ (c : ℂ) (T : 𝓢'(V, ℂ)), -(c • T) = (-c) • T from fun c T => (neg_smul c T).symm]
  convert H using 2
  · rw [← rieszConstJ_mul_convConstUU (Complex.Gamma_ne_zero_of_re_pos (by simp; linarith))
      (Complex.Gamma_ne_zero_of_re_pos (by simp; linarith))]
    ring
  · ring_nf

/-! ## The Hilbert and Hilbert–Dirac transforms of `T*_λ`, `U*_λ`: [BDKDE04b, §6] -/

variable (V) in
/-- `Γ((m + 1)/2)/π^{(m+1)/2}`, the constant of `ω`, `r` and the Hilbert kernel. -/
def hilbertConst : ℂ :=
  Complex.Gamma ((finrank ℝ V + 1) / 2) * ((π : ℂ) ^ (((finrank ℝ V : ℂ) + 1) / 2))⁻¹

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
theorem hilbertConst_ne_zero : hilbertConst V ≠ 0 :=
  mul_ne_zero (Complex.Gamma_ne_zero_of_re_pos (by simp; positivity))
    (inv_ne_zero (pi_cpow_ne_zero _))

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
/-- `π^{(m+1)/2} = π^{m/2} π^{1/2}`. -/
theorem pi_cpow_add_half :
    (π : ℂ) ^ (((finrank ℝ V : ℂ) + 1) / 2) =
      (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2) * (π : ℂ) ^ (1 / 2 : ℂ) := by
  rw [← Complex.cpow_add _ _ (by exact_mod_cast pi_ne_zero)]; congr 1; ring

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
theorem hilbertConst_mul_convConst (s : ℂ) :
    hilbertConst V * convConst V (-1 - finrank ℝ V) s =
      ((π : ℂ) ^ (1 / 2 : ℂ))⁻¹ * Complex.Gamma ((1 - s) / 2) * (Complex.Gamma (-s / 2))⁻¹ := by
  have hG : Complex.Gamma ((finrank ℝ V + 1) / 2) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; positivity)
  have hd := pi_cpow_ne_zero ((finrank ℝ V : ℂ) / 2)
  have hh := pi_cpow_ne_zero (1 / 2)
  rw [hilbertConst, convConst, pi_cpow_add_half, show -(-1 - (finrank ℝ V : ℂ) + s +
      finrank ℝ V) / 2 = (1 - s) / 2 by ring, show -(-1 - (finrank ℝ V : ℂ)) / 2 =
      (finrank ℝ V + 1) / 2 by ring]
  field_simp

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
theorem hilbertConst_mul_convConstUU (s : ℂ) :
    hilbertConst V * convConstUU V (-finrank ℝ V) s =
      (π : ℂ) ^ (1 / 2 : ℂ) * Complex.Gamma (-s / 2) * (Complex.Gamma ((1 - s) / 2))⁻¹ := by
  have hG : Complex.Gamma ((finrank ℝ V + 1) / 2) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; positivity)
  have hd := pi_cpow_ne_zero ((finrank ℝ V : ℂ) / 2)
  have hh := pi_cpow_ne_zero (1 / 2)
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  have e1 : (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2 + 1) =
      (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2) * (π : ℂ) ^ (1 / 2 : ℂ) * (π : ℂ) ^ (1 / 2 : ℂ) := by
    rw [mul_assoc, ← Complex.cpow_add _ _ hπ, ← Complex.cpow_add _ _ hπ]; congr 1; ring
  rw [hilbertConst, convConstUU, pi_cpow_add_half, e1, show -(-(finrank ℝ V : ℂ) + s +
      finrank ℝ V) / 2 = -s / 2 by ring, show (1 - -(finrank ℝ V : ℂ)) / 2 =
      (finrank ℝ V + 1) / 2 by ring]
  field_simp

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
theorem hilbertConst_mul_convConst_sub_one (s : ℂ) :
    hilbertConst V * convConst V (-1 - finrank ℝ V) (s - 1) =
      ((π : ℂ) ^ (1 / 2 : ℂ))⁻¹ * Complex.Gamma (1 - s / 2) * (Complex.Gamma ((1 - s) / 2))⁻¹ := by
  rw [hilbertConst_mul_convConst, show (1 - (s - 1)) / 2 = 1 - s / 2 by ring,
    show -(s - 1) / 2 = (1 - s) / 2 by ring]

variable (V) in
/-- The Hilbert kernel `𝓗 = −Γ((m + 1)/2)/π^{(m+1)/2} U*_{−m}`, in the direction `v`. -/
def hilbertKernelStar (v : V) : 𝓢'(V, ℂ) := (-hilbertConst V) • uStar V v (-finrank ℝ V)

/-- **[BDKDE04b, §6]: `𝓗[T*_λ] = −(1/√π) Γ((1 − λ)/2)/Γ(−λ/2) U*_λ`**, in the direction `v`, a
genuine convolution for `Re λ < 0`. -/
theorem isTemperedConvolution_hilbertKernelStar_tStar (v : V) {s : ℂ} (hs : s.re < 0) :
    IsTemperedConvolution (hilbertKernelStar V v) (tStar V s)
      ((-(((π : ℂ) ^ (1 / 2 : ℂ))⁻¹ * Complex.Gamma ((1 - s) / 2) * (Complex.Gamma (-s / 2))⁻¹)) •
        uStar V v s) := by
  have hd := finrank_pos_real (V := V)
  have H := (isTemperedConvolution_uStar_tStar (V := V) v (α := -finrank ℝ V) (β := s)
    (by simp only [Complex.neg_re, Complex.natCast_re]; linarith) hs (by simp only [Complex.add_re, Complex.neg_re, Complex.natCast_re]; linarith)).smul_left
      (-hilbertConst V)
  rw [smul_smul, show -(finrank ℝ V : ℂ) - 1 = -1 - finrank ℝ V by ring, neg_mul,
    hilbertConst_mul_convConst, show -(finrank ℝ V : ℂ) + s + finrank ℝ V = s by ring] at H
  exact H

/-- **[BDKDE04b, §6]: `𝓗[U*_λ] = −√π Γ(−λ/2)/Γ((1 − λ)/2) T*_λ`**: the scalar part
`−∑ᵢ 𝓗_{bᵢ} ∗ U*_{λ,bᵢ}` of the Clifford convolution, a genuine convolution for `Re λ < 0`. -/
theorem isTemperedConvolutionSum_hilbertKernelStar_uStar {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ V) {s : ℂ} (hs : s.re < 0) :
    IsTemperedConvolutionSum (fun i => hilbertKernelStar V (b i)) (fun i => uStar V (b i) s)
      (((π : ℂ) ^ (1 / 2 : ℂ) * Complex.Gamma (-s / 2) * (Complex.Gamma ((1 - s) / 2))⁻¹) •
        tStar V s) := by
  have hd := finrank_pos_real (V := V)
  have H := (isTemperedConvolutionSum_uStar_uStar (V := V) b (α := -finrank ℝ V) (β := s)
    (by simp only [Complex.neg_re, Complex.natCast_re]; linarith) hs (by simp only [Complex.add_re, Complex.neg_re, Complex.natCast_re]; linarith)).smul_left
      (-hilbertConst V)
  rw [smul_smul, neg_mul_neg, hilbertConst_mul_convConstUU,
    show -(finrank ℝ V : ℂ) + s + finrank ℝ V = s by ring] at H
  exact H

variable (V) in
/-- The Hilbert–Dirac kernel `𝓗∂ = 2πΓ((m + 1)/2)/π^{(m+1)/2} T*_{−m−1}`. -/
def hilbertDiracKernelStar : 𝓢'(V, ℂ) :=
  (2 * π * hilbertConst V) • tStar V (-1 - finrank ℝ V)

/-- `2π/√π = 2√π`. -/
theorem two_pi_mul_inv_sqrt : (2 * π : ℂ) * ((π : ℂ) ^ (1 / 2 : ℂ))⁻¹ = 2 * (π : ℂ) ^ (1 / 2 : ℂ) := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  have hh := pi_cpow_ne_zero (1 / 2)
  have e : (π : ℂ) = (π : ℂ) ^ (1 / 2 : ℂ) * (π : ℂ) ^ (1 / 2 : ℂ) := by
    rw [← Complex.cpow_add _ _ hπ]; norm_num
  calc (2 * π : ℂ) * ((π : ℂ) ^ (1 / 2 : ℂ))⁻¹
      = 2 * ((π : ℂ) ^ (1 / 2 : ℂ) * (π : ℂ) ^ (1 / 2 : ℂ)) * ((π : ℂ) ^ (1 / 2 : ℂ))⁻¹ := by
        rw [← e]
    _ = 2 * (π : ℂ) ^ (1 / 2 : ℂ) * ((π : ℂ) ^ (1 / 2 : ℂ) * ((π : ℂ) ^ (1 / 2 : ℂ))⁻¹) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hh, mul_one]

/-- **[BDKDE04b, §6 (iv)]: `𝓗∂[T*_λ] = 2√π Γ((1 − λ)/2)/Γ(−λ/2) T*_{λ−1}`**, a genuine
convolution for `Re λ < 0`. -/
theorem isTemperedConvolution_hilbertDiracKernelStar_tStar {s : ℂ} (hs : s.re < 0) :
    IsTemperedConvolution (hilbertDiracKernelStar V) (tStar V s)
      ((2 * (π : ℂ) ^ (1 / 2 : ℂ) * Complex.Gamma ((1 - s) / 2) * (Complex.Gamma (-s / 2))⁻¹) •
        tStar V (s - 1)) := by
  have hd := finrank_pos_real (V := V)
  have H := (isTemperedConvolution_tStar_tStar (V := V) (α := -1 - finrank ℝ V) (β := s)
    (by simp; linarith) hs (by simp only [Complex.add_re, Complex.sub_re, Complex.neg_re,
      Complex.natCast_re, Complex.one_re]; linarith)).smul_left (2 * π * hilbertConst V)
  rw [smul_smul] at H
  unfold hilbertDiracKernelStar
  convert H using 2
  · rw [show (2 * π * hilbertConst V * convConst V (-1 - finrank ℝ V) s : ℂ) =
      2 * π * (hilbertConst V * convConst V (-1 - finrank ℝ V) s) by ring,
      hilbertConst_mul_convConst, ← two_pi_mul_inv_sqrt]; ring
  · congr 1; ring

/-- **[BDKDE04b, §6 (iv)]: `𝓗∂[U*_λ] = 2√π Γ(1 − λ/2)/Γ((1 − λ)/2) U*_{λ−1}`**, in the direction
`v`, a genuine convolution for `Re λ < 0`. -/
theorem isTemperedConvolution_hilbertDiracKernelStar_uStar (v : V) {s : ℂ} (hs : s.re < 0) :
    IsTemperedConvolution (hilbertDiracKernelStar V) (uStar V v s)
      ((2 * (π : ℂ) ^ (1 / 2 : ℂ) * Complex.Gamma (1 - s / 2) *
        (Complex.Gamma ((1 - s) / 2))⁻¹) • uStar V v (s - 1)) := by
  have hd := finrank_pos_real (V := V)
  have H := ((isTemperedConvolution_uStar_tStar (V := V) v (α := s) (β := -1 - finrank ℝ V)
    hs (by simp; linarith) (by simp only [Complex.add_re, Complex.sub_re, Complex.neg_re,
      Complex.natCast_re, Complex.one_re]; linarith)).smul_right (2 * π * hilbertConst V)).symm
  rw [smul_smul] at H
  unfold hilbertDiracKernelStar
  convert H using 2
  · rw [convConst_comm, show (2 * π * hilbertConst V * convConst V (-1 - finrank ℝ V) (s - 1) : ℂ) =
      2 * π * (hilbertConst V * convConst V (-1 - finrank ℝ V) (s - 1)) by ring]
    rw [hilbertConst_mul_convConst_sub_one, ← two_pi_mul_inv_sqrt]; ring
  · congr 1; ring

/-! ## The multiplication operators `ix`, `iω`, `r²`, `r`: [BDKDE04b, §6] -/

variable (V) in
/-- `iω`, `ω = x/|x|`, as the distribution `iΓ((m + 1)/2)/π^{(m+1)/2} U*_0`, in the direction
`v`. -/
def iomegaStar (v : V) : 𝓢'(V, ℂ) := (Complex.I * hilbertConst V) • uStar V v 0

variable (V) in
/-- `r = |x|` as the distribution `Γ((m + 1)/2)/π^{(m+1)/2} T*_1`. -/
def rStar : 𝓢'(V, ℂ) := hilbertConst V • tStar V 1

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
theorem hilbertConst_mul_radialNormalizer_one : hilbertConst V * radialNormalizer V 1 = 1 := by
  have hG : Complex.Gamma ((finrank ℝ V + 1) / 2) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; positivity)
  have hp := pi_cpow_ne_zero (((finrank ℝ V : ℂ) + 1) / 2)
  rw [hilbertConst, radialNormalizer, show ((1 : ℂ) + finrank ℝ V) / 2 = (finrank ℝ V + 1) / 2 by
    ring]
  field_simp

/-- **[BDKDE04b, §6], the operators in the families (ii)**: `iω = iΓ((m + 1)/2)/π^{(m+1)/2} U*_0`,
in the direction `v`. -/
theorem isFunctionDist_iomegaStar (v : V) :
    IsFunctionDist (iomegaStar V v) (fun x => Complex.I * ((⟪x, v⟫_ℝ / ‖x‖ : ℝ) : ℂ)) := by
  have h := (isFunctionDist_uStar (V := V) v (s := 0) (by
    simp only [Complex.zero_re]; linarith [finrank_pos_real (V := V)])).smul
    (Complex.I * hilbertConst V)
  refine h.congr_ae (Eventually.of_forall fun x => ?_)
  simp only [zero_add, Complex.cpow_zero, one_mul]
  linear_combination Complex.I * ((⟪x, v⟫_ℝ / ‖x‖ : ℝ) : ℂ) *
    hilbertConst_mul_radialNormalizer_one (V := V)

omit [Nontrivial V] in
/-- **[BDKDE04b, §6], the operators in the families (iv)**: `r = Γ((m + 1)/2)/π^{(m+1)/2} T*_1`. -/
theorem isFunctionDist_rStar : IsFunctionDist (rStar V) (fun x => ((‖x‖ : ℝ) : ℂ)) := by
  have h := (isFunctionDist_tStar (V := V) (s := 1) (by
    simp only [Complex.one_re]; linarith [(Nat.cast_nonneg (finrank ℝ V) : (0 : ℝ) ≤ _)])).smul
      (hilbertConst V)
  refine h.congr_ae (Eventually.of_forall fun x => ?_)
  simp only [Complex.cpow_one]
  linear_combination ((‖x‖ : ℝ) : ℂ) * hilbertConst_mul_radialNormalizer_one (V := V)

/-- **[BDKDE04b, §6], the operators in the families (i)**: `ix = iΓ(m/2 + 1)/π^{m/2+1} U*_1`, in the
direction `v`. -/
theorem isFunctionDist_ix (v : V) :
    IsFunctionDist ((Complex.I * Complex.Gamma (finrank ℝ V / 2 + 1) *
      ((π : ℂ) ^ ((finrank ℝ V : ℂ) / 2 + 1))⁻¹) • uStar V v 1)
      (fun x => Complex.I * ((⟪x, v⟫_ℝ : ℝ) : ℂ)) := by
  have h := (isFunctionDist_uStar_two_mul_add_one (V := V) v 0).smul
    (Complex.I * Complex.Gamma (finrank ℝ V / 2 + 1) * ((π : ℂ) ^ ((finrank ℝ V : ℂ) / 2 + 1))⁻¹)
  simp only [Nat.cast_zero, mul_zero, zero_add] at h
  refine h.congr_ae (Eventually.of_forall fun x => ?_)
  have hG : Complex.Gamma (finrank ℝ V / 2 + 1) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; positivity)
  have hp := pi_cpow_ne_zero ((finrank ℝ V : ℂ) / 2 + 1)
  have hG2 : Complex.Gamma (((finrank ℝ V : ℂ) + 2) / 2) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; positivity)
  simp only [normSqPowC, pow_zero, Complex.ofReal_one, one_mul, radialNormalizer]
  rw [show (2 * ((0 + 1 : ℕ) : ℂ) + finrank ℝ V) / 2 = finrank ℝ V / 2 + 1 by push_cast; ring]
  field_simp

/-- **[BDKDE04b, §6], the operators in the families (iii)**: `r² = Γ(m/2 + 1)/π^{m/2+1} T*_2`. -/
theorem isFunctionDist_rSq :
    IsFunctionDist ((Complex.Gamma (finrank ℝ V / 2 + 1) *
      ((π : ℂ) ^ ((finrank ℝ V : ℂ) / 2 + 1))⁻¹) • tStar V 2) (fun x => ((‖x‖ ^ 2 : ℝ) : ℂ)) := by
  have h := (isFunctionDist_tStar_two_mul (V := V) 1).smul
    (Complex.Gamma (finrank ℝ V / 2 + 1) * ((π : ℂ) ^ ((finrank ℝ V : ℂ) / 2 + 1))⁻¹)
  simp only [Nat.cast_one, mul_one] at h
  refine h.congr_ae (Eventually.of_forall fun x => ?_)
  have hG : Complex.Gamma (finrank ℝ V / 2 + 1) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; positivity)
  have hp := pi_cpow_ne_zero ((finrank ℝ V : ℂ) / 2 + 1)
  have hG2 : Complex.Gamma (((finrank ℝ V : ℂ) + 2) / 2) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; positivity)
  simp only [normSqPowC, pow_one, radialNormalizer]
  rw [show ((2 : ℂ) + finrank ℝ V) / 2 = finrank ℝ V / 2 + 1 by ring]
  field_simp

/-- **[BDKDE04b, §6], the operators in the families (i)**: `∂δ = −2Γ(m/2 + 1)/π^{m/2} U*_{−m−1}`, in
the direction `v`. -/
theorem lineDerivOp_delta_eq_uStar (v : V) :
    ∂_{v} (TemperedDistribution.delta (0 : V)) =
      ((-(2 * Real.Gamma (finrank ℝ V / 2 + 1) / π ^ ((finrank ℝ V : ℝ) / 2)) : ℝ) : ℂ) •
        uStar V v (-(finrank ℝ V : ℂ) - 1) := by
  ext φ
  have h := uStar_neg_finrank_sub_two_mul_sub_one (V := V) 0 v φ
  simp only [Nat.cast_zero, mul_zero, sub_zero, pow_zero, one_mul, Function.iterate_zero, id,
    zero_add, pow_one, add_zero] at h
  rw [TemperedDistribution.lineDerivOp_apply_apply, TemperedDistribution.delta_apply, smul_apply, h,
    smul_eq_mul, neg_apply, ← mul_assoc, ← Complex.ofReal_mul]
  have hG : 0 < Real.Gamma (finrank ℝ V / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hπ : 0 < π ^ ((finrank ℝ V : ℝ) / 2) := Real.rpow_pos_of_pos pi_pos _
  rw [show -(2 * Real.Gamma (finrank ℝ V / 2 + 1) / π ^ ((finrank ℝ V : ℝ) / 2)) *
    (π ^ ((finrank ℝ V : ℝ) / 2) / (2 * Real.Gamma (finrank ℝ V / 2 + 1))) = -1 by field_simp]
  push_cast; ring

/-- **[BDKDE04b, §6], the operators in the families (iii)**: `Δδ = −4Γ(m/2 + 1)/π^{m/2−1}
T*_{−m−2}` (printed with `+`, `laplacian_delta_printed`). -/
theorem laplacian_delta_eq_tStar :
    Δ (TemperedDistribution.delta (0 : V)) =
      ((-(4 * Real.Gamma (finrank ℝ V / 2 + 1) / π ^ ((finrank ℝ V : ℝ) / 2 - 1)) : ℝ) : ℂ) •
        tStar V (-(finrank ℝ V : ℂ) - 2) := by
  ext φ
  have h := tStar_neg_finrank_sub_two_mul (V := V) 1 φ
  simp only [Nat.cast_one, mul_one, pow_one, Function.iterate_one] at h
  rw [TemperedDistribution.laplacian_apply_apply, TemperedDistribution.delta_apply, smul_apply, h,
    smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul]
  have hG : 0 < Real.Gamma (finrank ℝ V / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hπ : 0 < π ^ ((finrank ℝ V : ℝ) / 2 - 1) := Real.rpow_pos_of_pos pi_pos _
  rw [show -(4 * Real.Gamma (finrank ℝ V / 2 + 1) / π ^ ((finrank ℝ V : ℝ) / 2 - 1)) *
    (π ^ ((finrank ℝ V : ℝ) / 2 - 1) / (2 ^ 2 * Real.Gamma (finrank ℝ V / 2 + 1))) = -1 by
      field_simp; norm_num]
  push_cast; ring

/-- **[BDKDE04b, §6], (i) of the multiplication operators**: `ix T*_{−λ−m} = −iλ/(2π) U*_{−λ−m+1}`,
in the direction `v`. -/
theorem ix_tStar (v : V) (s : ℂ) :
    Complex.I • innerCoordMul V v (tStar V (-s - finrank ℝ V)) =
      (-Complex.I * s / (2 * π)) • uStar V v (-s - finrank ℝ V + 1) := by
  rw [innerCoordMul_tStar, smul_smul]; congr 1; ring

/-- **[BDKDE04b, §6], (i) of the multiplication operators**: `ix U*_{−λ−m} = −i T*_{−λ−m+1}`, the
scalar part `−i ∑ᵢ xᵢU*ᵢ` of the Clifford product. -/
theorem ix_uStar {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) (s : ℂ) :
    -(Complex.I • ∑ i, innerCoordMul V (b i) (uStar V (b i) (-s - finrank ℝ V))) =
      (-Complex.I) • tStar V (-s - finrank ℝ V + 1) := by
  rw [sum_innerCoordMul_uStar]; exact (neg_smul Complex.I _).symm

/-- **[BDKDE04b, §6], (iii) of the multiplication operators**: `r² T*_{−λ−m} = −λ/(2π) T*_{−λ−m+2}`. -/
theorem rSq_tStar (s : ℂ) :
    TemperedDistribution.smulLeftCLM ℂ (normSqPowC 1) (tStar V (-s - finrank ℝ V)) =
      (-s / (2 * π)) • tStar V (-s - finrank ℝ V + 2) := by
  rw [smulLeftCLM_normSqPowC_one_tStar]; congr 1; ring

/-- **[BDKDE04b, §6], (iii) of the multiplication operators**: `r² U*_{−λ−m} = (1 − λ)/(2π)
U*_{−λ−m+2}`, in the direction `v`. -/
theorem rSq_uStar (v : V) (s : ℂ) :
    TemperedDistribution.smulLeftCLM ℂ (normSqPowC 1) (uStar V v (-s - finrank ℝ V)) =
      ((1 - s) / (2 * π)) • uStar V v (-s - finrank ℝ V + 2) := by
  rw [smulLeftCLM_normSqPowC_one_uStar]; congr 1; ring

/-- **[BDKDE04b, §6], (ii) of the multiplication operators**: `iω T*_{−λ−m} =
i(1/√π) Γ((1 − λ)/2)/Γ(−λ/2) U*_{−λ−m}` (printed `−iλ/(2π)`, `iomega_tStar_printed`), in the
direction `v`, a genuine product for `Re λ < 0`. -/
theorem isTemperedProduct_iomegaStar_tStar (v : V) {s : ℂ} (hs : s.re < 0) :
    IsTemperedProduct (iomegaStar V v) (tStar V (-s - finrank ℝ V))
      ((Complex.I * (((π : ℂ) ^ (1 / 2 : ℂ))⁻¹ * Complex.Gamma ((1 - s) / 2) *
        (Complex.Gamma (-s / 2))⁻¹)) • uStar V v (-s - finrank ℝ V)) := by
  have hd := finrank_pos_real (V := V)
  have H := ((isTemperedProduct_tStar_uStar (V := V) v (α := -s - finrank ℝ V) (β := 0)
    (by simp; linarith) (by simp only [Complex.zero_re]; linarith) (by simp; linarith)).symm).smul_left
      (Complex.I * hilbertConst V)
  rw [smul_smul, show -(-s - (finrank ℝ V : ℂ)) - finrank ℝ V = s by ring,
    show -(0 : ℂ) - finrank ℝ V - 1 = -1 - finrank ℝ V by ring, convConst_comm, mul_assoc,
    hilbertConst_mul_convConst, add_zero] at H
  exact H

/-- **[BDKDE04b, §6], (ii) of the multiplication operators**: `iω U*_{−λ−m} =
−i√π Γ(−λ/2)/Γ((1 − λ)/2) T*_{−λ−m}` (printed `−iT*_{−λ−m}`, `iomega_uStar_printed`): the scalar
part `−∑ᵢ (iω)ᵢ U*ᵢ`, so `∑ᵢ (iω)ᵢ U*ᵢ = i√π Γ(−λ/2)/Γ((1 − λ)/2) T*_{−λ−m}`, a genuine product for
`Re λ < 0`. -/
theorem isTemperedProductSum_iomegaStar_uStar {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ V) {s : ℂ} (hs : s.re < 0) :
    IsTemperedProductSum (fun i => iomegaStar V (b i)) (fun i => uStar V (b i) (-s - finrank ℝ V))
      ((Complex.I * ((π : ℂ) ^ (1 / 2 : ℂ) * Complex.Gamma (-s / 2) *
        (Complex.Gamma ((1 - s) / 2))⁻¹)) • tStar V (-s - finrank ℝ V)) := by
  have hd := finrank_pos_real (V := V)
  have H := (isTemperedProductSum_uStar_uStar (V := V) b (α := 0) (β := -s - finrank ℝ V)
    (by simp only [Complex.zero_re]; linarith) (by simp; linarith) (by simp; linarith)).smul_left
      (Complex.I * hilbertConst V)
  rw [smul_smul, show -(-s - (finrank ℝ V : ℂ)) - finrank ℝ V = s by ring,
    show -(0 : ℂ) - finrank ℝ V = -finrank ℝ V by ring, mul_assoc, hilbertConst_mul_convConstUU,
    zero_add] at H
  exact H

/-- **[BDKDE04b, §6], (iv) of the multiplication operators**: `r T*_{−λ−m} =
(1/√π) Γ((1 − λ)/2)/Γ(−λ/2) T*_{−λ−m+1}` (printed `−λ/(2π)`, `r_tStar_printed`), a genuine product for
`Re λ < 0`. -/
theorem isTemperedProduct_rStar_tStar {s : ℂ} (hs : s.re < 0) :
    IsTemperedProduct (rStar V) (tStar V (-s - finrank ℝ V))
      ((((π : ℂ) ^ (1 / 2 : ℂ))⁻¹ * Complex.Gamma ((1 - s) / 2) * (Complex.Gamma (-s / 2))⁻¹) •
        tStar V (-s - finrank ℝ V + 1)) := by
  have hd := finrank_pos_real (V := V)
  have H := (isTemperedProduct_tStar_tStar (V := V) (α := 1) (β := -s - finrank ℝ V)
    (by simp; linarith) (by simp; linarith) (by simp; linarith)).smul_left (hilbertConst V)
  rw [smul_smul, show -(-s - (finrank ℝ V : ℂ)) - finrank ℝ V = s by ring,
    show -(1 : ℂ) - finrank ℝ V = -1 - finrank ℝ V by ring, hilbertConst_mul_convConst,
    show (1 : ℂ) + (-s - finrank ℝ V) = -s - finrank ℝ V + 1 by ring] at H
  exact H

/-- **[BDKDE04b, §6], (iv) of the multiplication operators**: `r U*_{−λ−m} =
(1/√π) Γ(1 − λ/2)/Γ((1 − λ)/2) U*_{−λ−m+1}` (printed `(1 − λ)/(2π)`, `r_uStar_printed`), in the
direction `v`, a genuine product for `Re λ < 0`. -/
theorem isTemperedProduct_rStar_uStar (v : V) {s : ℂ} (hs : s.re < 0) :
    IsTemperedProduct (rStar V) (uStar V v (-s - finrank ℝ V))
      ((((π : ℂ) ^ (1 / 2 : ℂ))⁻¹ * Complex.Gamma (1 - s / 2) * (Complex.Gamma ((1 - s) / 2))⁻¹) •
        uStar V v (-s - finrank ℝ V + 1)) := by
  have hd := finrank_pos_real (V := V)
  have H := (isTemperedProduct_tStar_uStar (V := V) v (α := 1) (β := -s - finrank ℝ V)
    (by simp; linarith) (by simp; linarith) (by simp; linarith)).smul_left (hilbertConst V)
  rw [smul_smul, show -(-s - (finrank ℝ V : ℂ)) - finrank ℝ V - 1 = s - 1 by ring,
    show -(1 : ℂ) - finrank ℝ V = -1 - finrank ℝ V by ring, hilbertConst_mul_convConst_sub_one,
    show (1 : ℂ) + (-s - finrank ℝ V) = -s - finrank ℝ V + 1 by ring] at H
  exact H

/-! ## The printed forms that fail -/

/-- `√π √π = π`. -/
theorem pi_half_mul_self : (π : ℂ) ^ (1 / 2 : ℂ) * (π : ℂ) ^ (1 / 2 : ℂ) = π := by
  rw [← Complex.cpow_add _ _ (by exact_mod_cast pi_ne_zero)]; norm_num

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
/-- From `a • T = b • T` and `T φ ≠ 0`, `a = b`. -/
theorem eq_of_smul_eq_smul {T : 𝓢'(V, ℂ)} {a b : ℂ} (h : a • T = b • T) {φ : 𝓢(V, ℂ)}
    (hφ : T φ ≠ 0) : a = b := by
  have := congrArg (fun S : 𝓢'(V, ℂ) => S φ) h
  simp only [smul_apply, smul_eq_mul] at this
  exact mul_right_cancel₀ hφ this

/-- **Erratum to [BDKDE04b, §6], (ii) of the multiplication operators, p. 11**: the printed
`iω T*_{−λ−m} = −iλ/(2π) U*_{−λ−m}` fails at `λ = −1`, where the product is `(i/π) U*_{1−m}`
(`isTemperedProduct_iomegaStar_tStar`), not `(i/(2π)) U*_{1−m}`. -/
theorem iomega_tStar_printed {v : V} (hv : v ≠ 0) :
    ¬ ∀ s : ℂ, s.re < 0 → IsTemperedProduct (iomegaStar V v) (tStar V (-s - finrank ℝ V))
      ((-Complex.I * s / (2 * π)) • uStar V v (-s - finrank ℝ V)) := by
  intro h
  have hd := finrank_pos_real (V := V)
  have he := (isTemperedProduct_iomegaStar_tStar v (s := -1) (by norm_num)).unique
    (h (-1) (by norm_num))
  have hU : uStar V v (-(-1) - finrank ℝ V) (bumpSchwartz V ((2 / ‖v‖) • v)) ≠ 0 := by
    have := uStar_bump_ne_zero hv (t := 1 - finrank ℝ V) (by linarith)
    convert this using 2; push_cast; ring_nf
  have hc := eq_of_smul_eq_smul he hU
  have hp := pi_half_mul_self
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  have hh := pi_cpow_ne_zero (1 / 2)
  norm_num [Complex.Gamma_one_half_eq] at hc
  field_simp at hc
  exact hπ (by linear_combination hc + hp)

/-- **Erratum to [BDKDE04b, §6], (ii) of the multiplication operators, p. 11**: the printed
`iω U*_{−λ−m} = −i T*_{−λ−m}`, i.e. `∑ᵢ (iω)ᵢ U*ᵢ = i T*_{−λ−m}`, fails at `λ = −1`, where the sum is
`iπ T*_{1−m}` (`isTemperedProductSum_iomegaStar_uStar`). -/
theorem iomega_uStar_printed {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) :
    ¬ ∀ s : ℂ, s.re < 0 → IsTemperedProductSum (fun i => iomegaStar V (b i))
      (fun i => uStar V (b i) (-s - finrank ℝ V)) (Complex.I • tStar V (-s - finrank ℝ V)) := by
  intro h
  have hd := finrank_pos_real (V := V)
  have he := (isTemperedProductSum_iomegaStar_uStar b (s := -1) (by norm_num)).unique
    (h (-1) (by norm_num))
  obtain ⟨c, hc2⟩ := exists_norm_eq V zero_le_two
  have hT : tStar V (-(-1) - finrank ℝ V) (bumpSchwartz V c) ≠ 0 := by
    have := tStar_bump_ne_zero (V := V) (t := 1 - finrank ℝ V) (by linarith) hc2
    convert this using 2; push_cast; ring_nf
  have hc := eq_of_smul_eq_smul he hT
  have hp := pi_half_mul_self
  norm_num [Complex.Gamma_one_half_eq] at hc
  have h1 : (π : ℂ) = 1 := by linear_combination hc - hp
  have h3 : (3 : ℝ) < π := Real.pi_gt_three
  have : π = 1 := by exact_mod_cast h1
  linarith

/-- **Erratum to [BDKDE04b, §6], (iv) of the multiplication operators, p. 11**: the printed
`r T*_{−λ−m} = −λ/(2π) T*_{−λ−m+1}` fails at `λ = −1`, where the product is `(1/π) T*_{2−m}`
(`isTemperedProduct_rStar_tStar`). -/
theorem r_tStar_printed :
    ¬ ∀ s : ℂ, s.re < 0 → IsTemperedProduct (rStar V) (tStar V (-s - finrank ℝ V))
      ((-s / (2 * π)) • tStar V (-s - finrank ℝ V + 1)) := by
  intro h
  have hd := finrank_pos_real (V := V)
  have he := (isTemperedProduct_rStar_tStar (V := V) (s := -1) (by norm_num)).unique
    (h (-1) (by norm_num))
  obtain ⟨c, hc2⟩ := exists_norm_eq V zero_le_two
  have hT : tStar V (-(-1) - finrank ℝ V + 1) (bumpSchwartz V c) ≠ 0 := by
    have := tStar_bump_ne_zero (V := V) (t := 2 - finrank ℝ V) (by linarith) hc2
    convert this using 2; push_cast; ring_nf
  have hc := eq_of_smul_eq_smul he hT
  have hp := pi_half_mul_self
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  have hh := pi_cpow_ne_zero (1 / 2)
  norm_num [Complex.Gamma_one_half_eq] at hc
  field_simp at hc
  exact hπ (by linear_combination hc + hp)

/-- **Erratum to [BDKDE04b, §6], (iv) of the multiplication operators, p. 11**: the printed
`r U*_{−λ−m} = (1 − λ)/(2π) U*_{−λ−m+1}` fails at `λ = −1`, where the product is `½ U*_{2−m}`
(`isTemperedProduct_rStar_uStar`), not `(1/π) U*_{2−m}`. -/
theorem r_uStar_printed {v : V} (hv : v ≠ 0) :
    ¬ ∀ s : ℂ, s.re < 0 → IsTemperedProduct (rStar V) (uStar V v (-s - finrank ℝ V))
      (((1 - s) / (2 * π)) • uStar V v (-s - finrank ℝ V + 1)) := by
  intro h
  have hd := finrank_pos_real (V := V)
  have he := (isTemperedProduct_rStar_uStar (V := V) v (s := -1) (by norm_num)).unique
    (h (-1) (by norm_num))
  have hU : uStar V v (-(-1) - finrank ℝ V + 1) (bumpSchwartz V ((2 / ‖v‖) • v)) ≠ 0 := by
    have := uStar_bump_ne_zero hv (t := 2 - finrank ℝ V) (by linarith)
    convert this using 2; push_cast; ring_nf
  have hc := eq_of_smul_eq_smul he hU
  have hp := pi_half_mul_self
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  have hh := pi_cpow_ne_zero (1 / 2)
  have hG : Complex.Gamma (3 / 2) = 1 / 2 * (π : ℂ) ^ (1 / 2 : ℂ) := by
    rw [show (3 / 2 : ℂ) = 1 / 2 + 1 by norm_num, Complex.Gamma_add_one _ (by norm_num),
      Complex.Gamma_one_half_eq]
  norm_num [hG] at hc
  field_simp at hc
  have h2 : (π : ℂ) = 2 := by linear_combination hc
  have h3 : (3 : ℝ) < π := Real.pi_gt_three
  have : π = 2 := by exact_mod_cast h2
  linarith

/-- **Erratum to [BDKDE04b, §6], the operators in the families (iii), p. 11**: the printed
`Δδ = 4Γ(m/2 + 1)/π^{m/2−1} T*_{−m−2}` fails; the sign is `−` (`laplacian_delta_eq_tStar`). -/
theorem laplacian_delta_printed :
    Δ (TemperedDistribution.delta (0 : V)) ≠
      ((4 * Real.Gamma (finrank ℝ V / 2 + 1) / π ^ ((finrank ℝ V : ℝ) / 2 - 1) : ℝ) : ℂ) •
        tStar V (-(finrank ℝ V : ℂ) - 2) := by
  intro h
  have hd := finrank_pos_real (V := V)
  rw [laplacian_delta_eq_tStar] at h
  set c : ℝ := 4 * Real.Gamma (finrank ℝ V / 2 + 1) / π ^ ((finrank ℝ V : ℝ) / 2 - 1)
  have hc : c ≠ 0 := (div_pos (mul_pos (by norm_num) (Real.Gamma_pos_of_pos (by positivity)))
    (Real.rpow_pos_of_pos pi_pos _)).ne'
  obtain ⟨b, hb2⟩ := exists_norm_eq V zero_le_two
  have hT : 𝓕 (tStar V (-(finrank ℝ V : ℂ) - 2)) (bumpSchwartz V b) ≠ 0 := by
    rw [show (-(finrank ℝ V : ℂ) - 2) = -(finrank ℝ V : ℂ) - 2 * ((1 : ℕ) : ℂ) by push_cast; ring,
      fourier_tStar_neg_sub_two_mul]
    have := tStar_bump_ne_zero (V := V) (t := 2) (by linarith) hb2
    convert this using 2; push_cast; ring_nf
  apply hT
  have h2 := congrArg (fun T : 𝓢'(V, ℂ) => 𝓕 T (bumpSchwartz V b)) h
  simp only [FourierTransform.fourier_smul, smul_apply, smul_eq_mul] at h2
  have h3 : ((c : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc
  have h4 : (2 * (c : ℂ)) * 𝓕 (tStar V (-(finrank ℝ V : ℂ) - 2)) (bumpSchwartz V b) = 0 := by
    push_cast at h2 ⊢; linear_combination -h2
  rcases mul_eq_zero.1 h4 with h5 | h5
  · exact absurd h5 (mul_ne_zero two_ne_zero h3)
  · exact h5

omit [Nontrivial V] in
/-- `U*_t` vanishes on the bump about the origin, `t > −d` real: the weight is odd. -/
theorem uStar_bump_zero_eq_zero (v : V) {t : ℝ} (ht : -(finrank ℝ V : ℝ) < t) :
    uStar V v t (bumpSchwartz V 0) = 0 := by
  rw [(isFunctionDist_uStar v (by simpa using ht)).apply]
  refine integral_eq_zero_of_odd volume _ fun x => ?_
  simp only [norm_neg, inner_neg_left, neg_div, Complex.ofReal_neg, bumpSchwartz_apply,
    (halfUnitBump (0 : V)).neg]
  ring

/-- `T*_t` does not vanish on the bump about the origin, `−d < t ≤ 0` real. -/
theorem tStar_bump_zero_ne_zero {t : ℝ} (ht : -(finrank ℝ V : ℝ) < t) (ht0 : t ≤ 0) :
    tStar V t (bumpSchwartz V 0) ≠ 0 := by
  have hd := finrank_pos_real (V := V)
  set β := halfUnitBump (0 : V)
  rw [(isFunctionDist_tStar (by simpa using ht)).apply, radialNormalizer_ofReal]
  have he : ∀ x : V, ((π ^ ((t + finrank ℝ V) / 2) / Real.Gamma ((t + finrank ℝ V) / 2) : ℝ) : ℂ) *
      (‖x‖ : ℂ) ^ (t : ℂ) * bumpSchwartz V 0 x = (((π ^ ((t + finrank ℝ V) / 2) /
        Real.Gamma ((t + finrank ℝ V) / 2)) * (‖x‖ ^ t * halfUnitBump (0 : V) x) : ℝ) : ℂ) :=
    fun x => by rw [bumpSchwartz_apply, ← Complex.ofReal_cpow (norm_nonneg x)]; push_cast; ring
  simp_rw [he]
  rw [integral_complex_ofReal, integral_const_mul, Complex.ofReal_ne_zero]
  refine (mul_pos (div_pos (Real.rpow_pos_of_pos pi_pos _) (Real.Gamma_pos_of_pos (by linarith)))
    ?_).ne'
  have hβi : Integrable (fun x => halfUnitBump (0 : V) x) :=
    (halfUnitBump (0 : V)).continuous.integrable_of_hasCompactSupport
      (halfUnitBump (0 : V)).hasCompactSupport
  have hi : Integrable (fun x => ‖x‖ ^ t * halfUnitBump (0 : V) x) := by
    have := integrable_norm_rpow_mul_schwartz (bumpSchwartz V 0) ht
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp only
    rw [bumpSchwartz_apply, Complex.norm_real, Real.norm_of_nonneg (halfUnitBump (0 : V)).nonneg]
  refine ((halfUnitBump (0 : V)).integral_pos (μ := volume)).trans_le
    (integral_mono_ae hβi hi ?_)
  filter_upwards [MeasureTheory.Measure.ae_ne volume 0] with x hx
  by_cases hx1 : x ∈ Metric.ball (0 : V) 1
  · have h1 : ‖x‖ < 1 := by simpa using hx1
    have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx
    have : 1 ≤ ‖x‖ ^ t := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hpos h1.le ht0
    simpa using mul_le_mul_of_nonneg_right this (halfUnitBump (0 : V)).nonneg
  · have h0 : halfUnitBump (0 : V) x = 0 := by
      rw [← Function.notMem_support, (halfUnitBump (0 : V)).support_eq]
      simpa [halfUnitBump] using hx1
    simp [h0]

/-- **Erratum to [BDKDE04b, Remark 4.4 (ii)], p. 8**: the printed `J^a[I^b[f]] = I^{a+b}[f]` fails:
the composition is `J^{a+b}` (`isTemperedConvolution_rieszKernelJ_rieszKernel`); at `a = b = 1/4`
the kernel `J_{1/2}` is odd and vanishes on the bump about the origin, where `R_{1/2}` does not. -/
theorem rieszKernelJ_rieszKernel_printed (v : V) :
    ¬ ∀ a b : ℂ, a.re < finrank ℝ V → b.re < finrank ℝ V → (a + b).re < finrank ℝ V →
      IsTemperedConvolution (rieszKernelJ V v a) (rieszKernel V b) (rieszKernel V (a + b)) := by
  intro h
  have hd := finrank_pos_real (V := V)
  have hd1 : (1 : ℝ) ≤ finrank ℝ V := by exact_mod_cast Module.finrank_pos
  have he := (isTemperedConvolution_rieszKernelJ_rieszKernel (V := V) v (a := 1 / 4) (b := 1 / 4)
    (by simp; linarith) (by simp; linarith) (by norm_num; linarith)).unique
    (h (1 / 4) (1 / 4) (by simp; linarith) (by simp; linarith) (by norm_num; linarith))
  have h2 := congrArg (fun T : 𝓢'(V, ℂ) => T (bumpSchwartz V 0)) he
  simp only [rieszKernelJ, rieszKernel, smul_apply, smul_eq_mul] at h2
  rw [show (1 / 4 + 1 / 4 : ℂ) - finrank ℝ V = ((1 / 2 - finrank ℝ V : ℝ) : ℂ) by push_cast; ring,
    uStar_bump_zero_eq_zero v (by linarith), mul_zero] at h2
  have hG : Complex.Gamma ((finrank ℝ V - (1 / 4 + 1 / 4)) / 2) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hT := tStar_bump_zero_ne_zero (V := V) (t := 1 / 2 - finrank ℝ V) (by linarith)
    (by linarith)
  exact (mul_ne_zero (mul_ne_zero hG (inv_ne_zero (mul_ne_zero (two_cpow_ne_zero _)
    (pi_cpow_ne_zero _)))) hT) h2.symm

/-! ## `J⁰ = 𝓗`, `𝒫_U^γ` and `J^γ`, the continued Hilbert transforms, `∂𝓗`, and Riesz's and
Horváth's kernels as functions: [BDKDE06, §§3, 4, 6, 8] -/

omit [Nontrivial V] in
/-- **[BDKDE06, §6]: `𝓗 = J⁰`**: the kernel of `J^γ` at `γ = 0` is the Hilbert kernel, in the
direction `v`. -/
theorem rieszKernelJ_zero (v : V) : rieszKernelJ V v 0 = hilbertKernelStar V v := by
  simp only [rieszKernelJ, hilbertKernelStar, hilbertConst, sub_zero, Complex.cpow_zero, one_mul,
    zero_add, zero_sub]

omit [Nontrivial V] in
/-- **[BDKDE04b, §3], [BDKDE06, §3]: `𝒫_U^γ = −2^γπ^{(γ+m+1)/2}/Γ((m − γ + 1)/2) J^γ`** for
`γ ≠ m + 2k + 1`: `U*_{γ−m}` is that multiple of the kernel of `J^γ`, in the direction `v`. -/
theorem uStar_eq_smul_rieszKernelJ (v : V) {γ : ℂ}
    (h : Complex.Gamma ((finrank ℝ V - γ + 1) / 2) ≠ 0) :
    uStar V v (γ - finrank ℝ V) =
      (-((2 : ℂ) ^ γ * (π : ℂ) ^ ((γ + finrank ℝ V + 1) / 2) *
        (Complex.Gamma ((finrank ℝ V - γ + 1) / 2))⁻¹)) • rieszKernelJ V v γ := by
  rw [rieszKernelJ, smul_smul]
  have h2 := two_cpow_ne_zero γ
  have hp := pi_cpow_ne_zero ((γ + finrank ℝ V + 1) / 2)
  rw [show -((2 : ℂ) ^ γ * (π : ℂ) ^ ((γ + finrank ℝ V + 1) / 2) *
      (Complex.Gamma ((finrank ℝ V - γ + 1) / 2))⁻¹) * -(Complex.Gamma ((finrank ℝ V - γ + 1) / 2) *
        ((2 : ℂ) ^ γ * (π : ℂ) ^ ((γ + finrank ℝ V + 1) / 2))⁻¹) = 1 by field_simp, one_smul]

omit [Nontrivial V] in
/-- **[BDKDE06, §6], `𝓗[T*_λ]` continued**: with the convolution `U*_{−m} ∗ T*_λ` of Definition
4.3, `𝓗 ∗ T*_λ = −(1/√π) Γ((1 − λ)/2)/Γ(−λ/2) U*_λ` for every `λ`, in the direction `v`. -/
theorem neg_hilbertConst_smul_utConv (v : V) (s : ℂ) :
    (-hilbertConst V) • utConv V v (-finrank ℝ V) s =
      (-(((π : ℂ) ^ (1 / 2 : ℂ))⁻¹ * Complex.Gamma ((1 - s) / 2) * (Complex.Gamma (-s / 2))⁻¹)) •
        uStar V v s := by
  rw [utConv, smul_smul, show -(finrank ℝ V : ℂ) - 1 = -1 - finrank ℝ V by ring, neg_mul,
    hilbertConst_mul_convConst, show -(finrank ℝ V : ℂ) + s + finrank ℝ V = s by ring]

omit [Nontrivial V] in
/-- **[BDKDE06, §6], `𝓗[U*_λ]` continued**: with the convolution `U*_{−m} ∗ U*_λ` of Definition
4.3, `𝓗 ∗ U*_λ = −√π Γ(−λ/2)/Γ((1 − λ)/2) T*_λ` for every `λ`. -/
theorem neg_hilbertConst_smul_uuConv (s : ℂ) :
    (-hilbertConst V) • uuConv V (-finrank ℝ V) s =
      (-((π : ℂ) ^ (1 / 2 : ℂ) * Complex.Gamma (-s / 2) * (Complex.Gamma ((1 - s) / 2))⁻¹)) •
        tStar V s := by
  rw [uuConv, smul_smul, neg_mul, hilbertConst_mul_convConstUU,
    show -(finrank ℝ V : ℂ) + s + finrank ℝ V = s by ring]

omit [Nontrivial V] in
/-- **[BDKDE06, §6 (iv)], `𝓗∂[T*_λ]` continued**: with the convolution of Definition 4.3,
`𝓗∂ ∗ T*_λ = 2√π Γ((1 − λ)/2)/Γ(−λ/2) T*_{λ−1}` for every `λ`. -/
theorem hilbertDirac_smul_ttConv (s : ℂ) :
    (2 * π * hilbertConst V) • ttConv V (-1 - finrank ℝ V) s =
      (2 * (π : ℂ) ^ (1 / 2 : ℂ) * Complex.Gamma ((1 - s) / 2) * (Complex.Gamma (-s / 2))⁻¹) •
        tStar V (s - 1) := by
  rw [ttConv, smul_smul, show -1 - (finrank ℝ V : ℂ) + s + finrank ℝ V = s - 1 by ring]
  congr 1
  rw [show (2 * π * hilbertConst V * convConst V (-1 - finrank ℝ V) s : ℂ) =
    2 * π * (hilbertConst V * convConst V (-1 - finrank ℝ V) s) by ring,
    hilbertConst_mul_convConst, ← two_pi_mul_inv_sqrt]; ring

omit [Nontrivial V] in
/-- **[BDKDE06, §6 (iv)], `𝓗∂[U*_λ]` continued**: with the convolution of Definition 4.3,
`𝓗∂ ∗ U*_λ = 2√π Γ(1 − λ/2)/Γ((1 − λ)/2) U*_{λ−1}` for every `λ`, in the direction `v`. -/
theorem hilbertDirac_smul_utConv (v : V) (s : ℂ) :
    (2 * π * hilbertConst V) • utConv V v s (-1 - finrank ℝ V) =
      (2 * (π : ℂ) ^ (1 / 2 : ℂ) * Complex.Gamma (1 - s / 2) *
        (Complex.Gamma ((1 - s) / 2))⁻¹) • uStar V v (s - 1) := by
  rw [utConv, smul_smul, show s + (-1 - (finrank ℝ V : ℂ)) + finrank ℝ V = s - 1 by ring,
    convConst_comm]
  congr 1
  rw [show (2 * π * hilbertConst V * convConst V (-1 - finrank ℝ V) (s - 1) : ℂ) =
    2 * π * (hilbertConst V * convConst V (-1 - finrank ℝ V) (s - 1)) by ring,
    hilbertConst_mul_convConst_sub_one, ← two_pi_mul_inv_sqrt]; ring

/-- **[BDKDE06, §6], the operators in the families (iv)**: `𝓗∂ = ∂𝓗 = 2Γ((m + 1)/2)/π^{(m−1)/2}
T*_{−m−1}`: the scalar part `−∑ᵢ ∂ᵢ𝓗ᵢ` of `∂𝓗` is the kernel `hilbertDiracKernelStar`, which is
`2Γ((m + 1)/2)/π^{(m−1)/2} T*_{−m−1}`. -/
theorem neg_sum_lineDerivOp_hilbertKernelStar {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ V) :
    -∑ i, ∂_{b i} (hilbertKernelStar V (b i)) = hilbertDiracKernelStar V ∧
      hilbertDiracKernelStar V = (2 * Complex.Gamma ((finrank ℝ V + 1) / 2) *
        ((π : ℂ) ^ (((finrank ℝ V : ℂ) - 1) / 2))⁻¹) • tStar V (-(finrank ℝ V : ℂ) - 1) := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  refine ⟨?_, ?_⟩
  · simp only [hilbertKernelStar, LineDeriv.lineDerivOp_smul]
    rw [← Finset.smul_sum, sum_lineDerivOp_uStar, smul_smul, hilbertDiracKernelStar,
      show -(finrank ℝ V : ℂ) - 1 = -1 - finrank ℝ V by ring, ← neg_smul]
    congr 1; ring
  · rw [hilbertDiracKernelStar, hilbertConst, show (-1 - finrank ℝ V : ℂ) =
      -(finrank ℝ V : ℂ) - 1 by ring]
    congr 1
    have hp := pi_cpow_ne_zero (((finrank ℝ V : ℂ) - 1) / 2)
    rw [show ((finrank ℝ V : ℂ) + 1) / 2 = 1 + ((finrank ℝ V : ℂ) - 1) / 2 by ring,
      Complex.cpow_add _ _ hπ, Complex.cpow_one]
    field_simp

/-- **[BDKDE06, §6]**: the bivector part of `∂𝓗` vanishes, `∂_u𝓗_v = ∂_v𝓗_u`. -/
theorem lineDerivOp_hilbertKernelStar_comm (u v : V) :
    ∂_{u} (hilbertKernelStar V v) = ∂_{v} (hilbertKernelStar V u) := by
  simp only [hilbertKernelStar, LineDeriv.lineDerivOp_smul]
  rw [lineDerivOp_uStar_comm u v]

omit [Nontrivial V] in
/-- **[BDKDE06, §4]: Riesz's kernel as a function**: for `Re γ > 0`,
`R_γ = Γ((m − γ)/2)/(2^γπ^{m/2}Γ(γ/2)) |x|^{γ−m}`, locally integrable. -/
theorem isFunctionDist_rieszKernel {γ : ℂ} (hγ : 0 < γ.re) :
    IsFunctionDist (rieszKernel V γ) (fun x => Complex.Gamma ((finrank ℝ V - γ) / 2) *
      ((2 : ℂ) ^ γ * (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2) * Complex.Gamma (γ / 2))⁻¹ *
        (‖x‖ : ℂ) ^ (γ - finrank ℝ V)) := by
  have h := (isFunctionDist_tStar (V := V) (s := γ - finrank ℝ V) (by
    simp only [Complex.sub_re, Complex.natCast_re]; linarith)).smul
      (Complex.Gamma ((finrank ℝ V - γ) / 2) * ((2 : ℂ) ^ γ * (π : ℂ) ^ ((γ + finrank ℝ V) / 2))⁻¹)
  refine h.congr_ae (Eventually.of_forall fun x => ?_)
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  have hG : Complex.Gamma (γ / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have h2 := two_cpow_ne_zero γ
  have hp1 := pi_cpow_ne_zero (γ / 2)
  have hp2 := pi_cpow_ne_zero ((finrank ℝ V : ℂ) / 2)
  simp only [radialNormalizer]
  rw [show (γ - finrank ℝ V + finrank ℝ V) / 2 = γ / 2 by ring,
    show (γ + finrank ℝ V) / 2 = γ / 2 + (finrank ℝ V : ℂ) / 2 by ring, Complex.cpow_add _ _ hπ]
  field_simp

omit [Nontrivial V] in
/-- **[BDKDE06, §8]: Horváth's kernel as a function**: for `Re γ > 0`, `N⃗_γ = −J_γ =
Γ((m − γ + 1)/2)/(2^γπ^{(γ+m+1)/2}) U*_{γ−m}` is the locally integrable function
`Γ((m − γ + 1)/2)/(2^γπ^{m/2}Γ((γ + 1)/2)) x/r^{m−γ+1}`, in the direction `v`. -/
theorem isFunctionDist_neg_rieszKernelJ (v : V) {γ : ℂ} (hγ : 0 < γ.re) :
    IsFunctionDist (-rieszKernelJ V v γ) (fun x => Complex.Gamma ((finrank ℝ V - γ + 1) / 2) *
      ((2 : ℂ) ^ γ * (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2) * Complex.Gamma ((γ + 1) / 2))⁻¹ *
        (((⟪x, v⟫_ℝ : ℝ) : ℂ) / (‖x‖ : ℂ) ^ (finrank ℝ V - γ + 1))) := by
  rw [show -rieszKernelJ V v γ = (Complex.Gamma ((finrank ℝ V - γ + 1) / 2) *
      ((2 : ℂ) ^ γ * (π : ℂ) ^ ((γ + finrank ℝ V + 1) / 2))⁻¹) • uStar V v (γ - finrank ℝ V) by
    ext φ; simp [rieszKernelJ]]
  have h := (isFunctionDist_uStar (V := V) v (s := γ - finrank ℝ V) (by
    simp only [Complex.sub_re, Complex.natCast_re]; linarith)).smul
      (Complex.Gamma ((finrank ℝ V - γ + 1) / 2) *
        ((2 : ℂ) ^ γ * (π : ℂ) ^ ((γ + finrank ℝ V + 1) / 2))⁻¹)
  refine h.congr_ae (Eventually.of_forall fun x => ?_)
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  have hG : Complex.Gamma ((γ + 1) / 2) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have h2 := two_cpow_ne_zero γ
  have hp1 := pi_cpow_ne_zero ((γ + 1) / 2)
  have hp2 := pi_cpow_ne_zero ((finrank ℝ V : ℂ) / 2)
  simp only [radialNormalizer]
  rw [show (γ - finrank ℝ V + 1 + finrank ℝ V) / 2 = (γ + 1) / 2 by ring,
    show (γ + finrank ℝ V + 1) / 2 = (γ + 1) / 2 + (finrank ℝ V : ℂ) / 2 by ring,
    Complex.cpow_add _ _ hπ]
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hn : (‖x‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hx
  have hc : (‖x‖ : ℂ) ^ (γ - finrank ℝ V) ≠ 0 := Complex.cpow_ne_zero_iff.2 (Or.inl hn)
  rw [show (‖x‖ : ℂ) ^ ((finrank ℝ V : ℂ) - γ + 1) = ((‖x‖ : ℂ) ^ (γ - finrank ℝ V))⁻¹ * ‖x‖ by
    rw [show (finrank ℝ V : ℂ) - γ + 1 = -(γ - finrank ℝ V) + 1 by ring,
      Complex.cpow_add _ _ hn, Complex.cpow_neg, Complex.cpow_one]]
  push_cast
  field_simp

end ClassicalAnalysis
