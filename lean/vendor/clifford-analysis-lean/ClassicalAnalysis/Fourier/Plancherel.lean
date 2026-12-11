/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Analysis.Fourier.LpSpace

/-!
# Plancherel's theorem for integrable square-integrable functions

mathlib defines the Fourier transform on `L²` by extension from the Schwartz functions
(`MeasureTheory.Lp.fourierTransformₗᵢ`) and proves it an isometry. For `f ∈ L¹ ∩ L²` on a
finite-dimensional real inner product space, with values in a complete complex inner product
space:

* `coeFn_fourier_toLp_ae_eq` — the `L²` Fourier transform of `f` is a.e. its Fourier integral
  `𝓕 f(ξ) = ∫ e^{−2πi⟨x, ξ⟩} f(x) dx`: both are the same tempered distribution
  (`Lp.fourier_toTemperedDistribution_eq` and the self-adjointness `∫ 𝓕f · g = ∫ f · 𝓕g`), and two
  locally integrable functions agreeing against all smooth compactly supported functions agree a.e.;
* `L2_norm_sq_eq_integral` — `‖K‖² = ∫ |K|²` in `L²`;
* `coeFn_fourierInv_toLp_ae_eq` — the same for the inverse transforms;
* `memLp_fourier_and_integral_norm_sq` — **Plancherel's theorem**, `𝓕 f ∈ L²` and
  `∫ |𝓕 f|² = ∫ |f|²`.

Clifford-free; an upstream candidate. See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory FourierTransform SchwartzMap
open scoped ComplexInnerProductSpace ContDiff

namespace ClassicalAnalysis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- In `L²`, the squared norm is the integral of the squared pointwise norm. -/
theorem L2_norm_sq_eq_integral {α 𝕜 E : Type*} [MeasurableSpace α] {μ : Measure α} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] (K : Lp E 2 μ) :
    ‖K‖ ^ 2 = ∫ x, ‖(K : α → E) x‖ ^ 2 ∂μ := by
  rw [← @inner_self_eq_norm_sq 𝕜, L2.inner_def]
  have hint : Integrable (fun x => (inner 𝕜 ((K : α → E) x) ((K : α → E) x) : 𝕜)) μ :=
    L2.integrable_inner K K
  rw [← integral_re hint]
  congr 1; funext x
  exact inner_self_eq_norm_sq _

omit [CompleteSpace F] in
/-- The Fourier integral of an integrable function is continuous. -/
theorem continuous_fourier_of_integrable {f : V → F} (hf : Integrable f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (continuous_inner : Continuous fun p : V × V => inner ℝ p.1 p.2) hf

/-- **The `L²` Fourier transform of an integrable square-integrable function is its Fourier
integral**, almost everywhere. -/
theorem coeFn_fourier_toLp_ae_eq {f : V → F} (hf1 : Integrable f) (hf2 : MemLp f 2) :
    ((𝓕 (hf2.toLp f) : Lp F 2 (volume : Measure V)) : V → F) =ᵐ[volume] 𝓕 f := by
  set H : Lp F 2 (volume : Measure V) := hf2.toLp f
  -- the two functions agree as tempered distributions
  have hdist : ∀ G : 𝓢(V, ℂ),
      ∫ x, G x • ((𝓕 H : Lp F 2 (volume : Measure V)) : V → F) x = ∫ x, G x • 𝓕 f x := by
    intro G
    have h1 := congrArg (fun T : 𝓢'(V, F) => T G) (Lp.fourier_toTemperedDistribution_eq H)
    simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply] at h1
    rw [← h1]
    have hHf : ∫ x, (𝓕 G) x • H x = ∫ x, (𝓕 G) x • f x := by
      apply integral_congr_ae
      filter_upwards [hf2.coeFn_toLp] with x hx
      rw [hx]
    rw [hHf, fourier_coe]
    have hflip := VectorFourier.integral_fourierIntegral_smul_eq_flip (μ := volume) (ν := volume)
      (L := innerₗ V)
      Real.continuous_fourierChar (continuous_inner : Continuous fun p : V × V => inner ℝ p.1 p.2)
      G.integrable hf1
    have hL : (innerₗ V).flip = innerₗ V := by
      ext v w; simp
    rw [hL] at hflip
    exact hflip
  refine ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp (𝓕 H : Lp F 2 (volume : Measure V))).locallyIntegrable (by norm_num))
    (continuous_fourier_of_integrable hf1).locallyIntegrable fun g hg hgc => ?_
  have hG : ContDiff ℝ ∞ (fun x => (g x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hg
  have hGc : HasCompactSupport (fun x => (g x : ℂ)) := hgc.comp_left Complex.ofReal_zero
  have h := hdist (hGc.toSchwartzMap hG)
  simp only [HasCompactSupport.toSchwartzMap_toFun] at h
  simpa only [Complex.coe_smul] using h

/-- **Plancherel's theorem for integrable square-integrable functions**: `𝓕 f ∈ L²` and
`∫ |𝓕 f|² = ∫ |f|²`. -/
theorem memLp_fourier_and_integral_norm_sq {f : V → F} (hf1 : Integrable f) (hf2 : MemLp f 2) :
    MemLp (𝓕 f) 2 ∧ ∫ ξ, ‖𝓕 f ξ‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  set H : Lp F 2 (volume : Measure V) := hf2.toLp f
  have hae := coeFn_fourier_toLp_ae_eq hf1 hf2
  refine ⟨(Lp.memLp (𝓕 H : Lp F 2 (volume : Measure V))).ae_eq hae, ?_⟩
  have h1 := L2_norm_sq_eq_integral (𝕜 := ℂ) (𝓕 H : Lp F 2 (volume : Measure V))
  have h2 := L2_norm_sq_eq_integral (𝕜 := ℂ) H
  rw [Lp.norm_fourier_eq] at h1
  calc ∫ ξ, ‖𝓕 f ξ‖ ^ 2 = ∫ ξ, ‖((𝓕 H : Lp F 2 (volume : Measure V)) : V → F) ξ‖ ^ 2 := by
        apply integral_congr_ae
        filter_upwards [hae] with ξ hξ
        rw [hξ]
    _ = ∫ x, ‖(H : V → F) x‖ ^ 2 := by rw [← h1, h2]
    _ = ∫ x, ‖f x‖ ^ 2 := by
        apply integral_congr_ae
        filter_upwards [hf2.coeFn_toLp] with x hx
        rw [hx]

omit [CompleteSpace F] in
theorem fourierInv_eq_vectorFourier (f : V → F) :
    𝓕⁻ f = VectorFourier.fourierIntegral 𝐞 volume (-innerₗ V) f := by
  ext w
  simp [Real.fourierInv_eq, VectorFourier.fourierIntegral]

/-- **The `L²` inverse Fourier transform of an integrable square-integrable function is its inverse
Fourier integral**, almost everywhere. -/
theorem coeFn_fourierInv_toLp_ae_eq {f : V → F} (hf1 : Integrable f) (hf2 : MemLp f 2) :
    ((𝓕⁻ (hf2.toLp f) : Lp F 2 (volume : Measure V)) : V → F) =ᵐ[volume] 𝓕⁻ f := by
  set H : Lp F 2 (volume : Measure V) := hf2.toLp f
  have hdist : ∀ G : 𝓢(V, ℂ),
      ∫ x, G x • ((𝓕⁻ H : Lp F 2 (volume : Measure V)) : V → F) x = ∫ x, G x • 𝓕⁻ f x := by
    intro G
    have h1 := congrArg (fun T : 𝓢'(V, F) => T G) (Lp.fourierInv_toTemperedDistribution_eq H)
    simp only [TemperedDistribution.fourierInv_apply, Lp.toTemperedDistribution_apply] at h1
    rw [← h1]
    have hHf : ∫ x, (𝓕⁻ G) x • H x = ∫ x, (𝓕⁻ G) x • f x := by
      apply integral_congr_ae
      filter_upwards [hf2.coeFn_toLp] with x hx
      rw [hx]
    rw [hHf, fourierInv_coe, fourierInv_eq_vectorFourier, fourierInv_eq_vectorFourier]
    have hflip := VectorFourier.integral_fourierIntegral_smul_eq_flip (μ := volume) (ν := volume)
      (L := -innerₗ V)
      Real.continuous_fourierChar
      ((continuous_inner : Continuous fun p : V × V => inner ℝ p.1 p.2).neg)
      G.integrable hf1
    have hL : (-innerₗ V).flip = -innerₗ V := by
      ext v w; simp [real_inner_comm]
    rw [hL] at hflip
    exact hflip
  have hcont : Continuous (𝓕⁻ f) := by
    rw [Real.fourierInv_eq_fourier_comp_neg]
    exact continuous_fourier_of_integrable (hf1.comp_neg)
  refine ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp (𝓕⁻ H : Lp F 2 (volume : Measure V))).locallyIntegrable (by norm_num))
    hcont.locallyIntegrable fun g hg hgc => ?_
  have hG : ContDiff ℝ ∞ (fun x => (g x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hg
  have hGc : HasCompactSupport (fun x => (g x : ℂ)) := hgc.comp_left Complex.ofReal_zero
  have h := hdist (hGc.toSchwartzMap hG)
  simp only [HasCompactSupport.toSchwartzMap_toFun] at h
  simpa only [Complex.coe_smul] using h

end ClassicalAnalysis
