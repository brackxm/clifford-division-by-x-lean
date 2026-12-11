/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DistributionTheory.IntegralExchange
public import ClassicalAnalysis.DistributionTheory.TestFunctionDerivatives
public import ClassicalAnalysis.Calculus.IteratedFDerivSymmetric
public import ClassicalAnalysis.Lp.YoungConvolution
public import ClassicalAnalysis.Sphere.RadialIntegrability
public import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Weak derivatives of kernels with a point singularity and of their convolutions

Clifford-free, on a finite-dimensional real normed space `E` with an additive Haar measure.

* `integral_iteratedFDeriv_smul_eq` — **integration by parts `i` times**:
  `∫ Dⁱφ(x)(w) g(x) dx = (−1)ⁱ ∫ φ(x) Dⁱg(x)(w) dx` for `φ` smooth with compact support and `g`
  smooth.
* `integral_fderiv_smul_eq_neg_of_singular` — the same for one derivative and `g` differentiable
  off `0`, with `g`, `∂ᵥg` locally integrable and `r⁻¹ ∫_{|x| ≤ r} |g| → 0` as `r → 0`: cut `φ` off
  by `1 − ψ(x/r)`, the term with `∂ψ(x/r) = O(1/r)` vanishing in the limit;
  `integral_iteratedFDeriv_smul_eq_of_singular` — for `i` derivatives of `g` smooth off `0`, the
  condition for `Dʲg`, `j < i` [BP82, 3.5, p. 228].
* `integral_iteratedFDeriv_smul_integral_eq` — **the weak derivatives of a convolution**: if `gᵥ`
  is the weak derivative `∂^w g` of an integrable `g`, then `∂^w(g ∗ h) = gᵥ ∗ h`, `h` integrable, for
  any continuous bilinear product, by Fubini.
* `integrable_norm_rpow_integral_bilin` — **Young's inequality `L_q ∗ L₁ ⊆ L_q`** for a continuous
  bilinear product.
* `continuousOn_apply_translate` — `y ↦ ⟨T, h(· − y)⟩` is continuous, `T` a distribution and `h`
  smooth with compact support, through the finite order of `T` on a compact set.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped ContDiff ENNReal Distributions Pointwise

namespace ClassicalAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
@[deprecated locallyIntegrable_clm_comp +typeChanged (since := "2026-12-07")]
theorem LocallyIntegrable.clm_comp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F} (hf : LocallyIntegrable f μ) (L : F →L[ℝ] G) :
    LocallyIntegrable (fun x => L (f x)) μ :=
  locallyIntegrable_clm_comp L hf

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- `D^{i+1}φ(x)(w) = Dⁱ(y ↦ Dφ(y)(w₀))(x)(w₁, …, wᵢ)`. -/
theorem iteratedFDeriv_succ_eq_fderiv_apply {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (i : ℕ) (x : E)
    (w : Fin (i + 1) → E) :
    iteratedFDeriv ℝ (i + 1) φ x w = iteratedFDeriv ℝ i (fun y => fderiv ℝ φ y (w 0)) x
      (Fin.tail w) := by
  rw [iteratedFDeriv_fderiv_apply_const hφ i x (w 0) (Fin.tail w), Fin.cons_self_tail]

/-! ## Integration by parts against a test function -/

/-- **Integration by parts `i` times**: `∫ Dⁱφ(x)(w) g(x) dx = (−1)ⁱ ∫ φ(x) Dⁱg(x)(w) dx`. -/
theorem integral_iteratedFDeriv_smul_eq {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) {g : E → F} (hg : ContDiff ℝ ∞ g) (i : ℕ) (w : Fin i → E) :
    ∫ x, iteratedFDeriv ℝ i φ x w • g x ∂μ =
      (-1 : ℝ) ^ i • ∫ x, φ x • iteratedFDeriv ℝ i g x w ∂μ := by
  induction i generalizing φ with
  | zero => simp
  | succ i ih =>
    set φ' : E → ℝ := fun y => fderiv ℝ φ y (w 0)
    have hφ' : ContDiff ℝ ∞ φ' :=
      (hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    have hφ'c : HasCompactSupport φ' := hφc.fderiv_apply (𝕜 := ℝ) (w 0)
    simp_rw [iteratedFDeriv_succ_eq_fderiv_apply hφ i _ w]
    rw [ih hφ' hφ'c (Fin.tail w)]
    set G' : E → F := fun x => iteratedFDeriv ℝ i g x (Fin.tail w)
    have hG'd : ∀ x, DifferentiableAt ℝ (iteratedFDeriv ℝ i g) x := fun x =>
      hg.contDiffAt.differentiableAt_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_top _)
    have hG' : Continuous G' :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin i => E) F (Fin.tail w)).continuous.comp
        (hg.continuous_iteratedFDeriv (m := i) (by exact_mod_cast le_top))
    have hdG' : ∀ x, fderiv ℝ G' x (w 0) = iteratedFDeriv ℝ (i + 1) g x w := fun x => by
      rw [fderiv_continuousMultilinear_apply_const_apply (hG'd x), iteratedFDeriv_succ_apply_left]
    have hdG'c : Continuous (fun x => iteratedFDeriv ℝ (i + 1) g x w) :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (i + 1) => E) F w).continuous.comp
        (hg.continuous_iteratedFDeriv (m := i + 1) (by exact_mod_cast le_top))
    have hibp := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ := μ) (f := φ)
      (g := G') (v := w 0)
      ((hφ'.continuous.smul hG').integrable_of_hasCompactSupport hφ'c.smul_right)
      ((hφ.continuous.smul (by simpa [hdG'] using hdG'c)).integrable_of_hasCompactSupport
        hφc.smul_right)
      ((hφ.continuous.smul hG').integrable_of_hasCompactSupport hφc.smul_right)
      (fun x _ => hφ.contDiffAt.differentiableAt (by simp))
      (fun x _ => (hG'd x).continuousMultilinear_apply_const _)
    simp only [hdG'] at hibp
    change (-1 : ℝ) ^ i • ∫ x, φ' x • G' x ∂μ = _
    rw [show (∫ x, φ' x • G' x ∂μ) = -∫ x, φ x • iteratedFDeriv ℝ (i + 1) g x w ∂μ by
      rw [hibp, neg_neg], smul_neg, pow_succ, mul_neg_one, neg_smul]

/-- **One weak derivative of a kernel with a point singularity**: for `g` differentiable off `0`,
`g` and `∂ᵥg` locally integrable and `r⁻¹ ∫_{|x| ≤ r} |g| → 0`,
`∫ ∂ᵥφ(x) g(x) dx = −∫ φ(x) ∂ᵥg(x) dx`. -/
theorem integral_fderiv_smul_eq_neg_of_singular [Nontrivial E] {g : E → F}
    (hd : ∀ x, x ≠ 0 → DifferentiableAt ℝ g x) (hgi : LocallyIntegrable g μ) (v : E)
    (hdg : LocallyIntegrable (fun x => fderiv ℝ g x v) μ)
    (hsmall : Tendsto (fun r => r⁻¹ * ∫ x in closedBall (0 : E) r, ‖g x‖ ∂μ) (𝓝[>] 0) (𝓝 0))
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    ∫ x, fderiv ℝ φ x v • g x ∂μ = -∫ x, φ x • fderiv ℝ g x v ∂μ := by
  set b : ContDiffBump (0 : E) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  set ψ : ℝ → E → ℝ := fun r x => b (r⁻¹ • x) with hψdef
  have hbc : ContDiff ℝ ∞ (fun y => b y) := b.contDiff
  have hψc : ∀ r, ContDiff ℝ ∞ (ψ r) := fun r => hbc.comp (contDiff_const_smul _)
  have hψ0 : ∀ r > 0, ∀ x : E, r ≤ ‖x‖ → ψ r x = 0 := fun r hr x hx => by
    refine b.zero_of_le_dist ?_
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
    show (1 : ℝ) ≤ r⁻¹ * ‖x‖
    rw [inv_mul_eq_div, le_div_iff₀ hr, one_mul]; exact hx
  have hψ01 : ∀ r x, 0 ≤ ψ r x ∧ ψ r x ≤ 1 := fun r x => ⟨b.nonneg, b.le_one⟩
  obtain ⟨A, hA⟩ : ∃ A, ∀ y, ‖fderiv ℝ (fun y => b y) y‖ ≤ A :=
    (hbc.continuous_fderiv (by simp)).bounded_above_of_compact_support
      (b.hasCompactSupport.fderiv (𝕜 := ℝ))
  have hdψ : ∀ r x, fderiv ℝ (ψ r) x v = fderiv ℝ (fun y => b y) (r⁻¹ • x) (r⁻¹ • v) := by
    intro r x
    have h1 := ((hbc.differentiable (by simp)) (r⁻¹ • x)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).const_smul r⁻¹)
    rw [show ψ r = (fun y => b y) ∘ fun y => r⁻¹ • y from rfl, h1.fderiv]
    simp
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  have hdψb : ∀ r > 0, ∀ x, ‖fderiv ℝ (ψ r) x v‖ ≤ A * r⁻¹ * ‖v‖ := fun r hr x => by
    rw [hdψ]
    refine ((fderiv ℝ (fun y => b y) (r⁻¹ • x)).le_opNorm _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le), ← mul_assoc]
    gcongr
    exact hA _
  have hdψ0 : ∀ r > 0, ∀ x : E, r < ‖x‖ → fderiv ℝ (ψ r) x v = 0 := fun r hr x hx => by
    have hev : ψ r =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
      exact hψ0 r hr y (le_of_lt hy)
    rw [hev.fderiv_eq]; simp
  -- the cut-off test functions `χ_r = φ(1 − ψ_r)`
  set χ : ℝ → E → ℝ := fun r x => φ x * (1 - ψ r x)
  have hχc : ∀ r, ContDiff ℝ ∞ (χ r) := fun r => hφ.mul (contDiff_const.sub (hψc r))
  have hχs : ∀ r, HasCompactSupport (χ r) := fun r => hφc.mul_right
  have hχ0 : ∀ r > 0, ∀ x ∈ tsupport (χ r), x ≠ 0 := by
    intro r hr x hx h0
    subst h0
    refine (notMem_tsupport_iff_eventuallyEq.2 ?_) hx
    have : (closedBall (0 : E) (r / 2)) ∈ 𝓝 (0 : E) := closedBall_mem_nhds _ (by positivity)
    filter_upwards [this] with y hy
    have h1 : ψ r y = 1 := b.one_of_mem_closedBall (by
      rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
      rw [mem_closedBall, dist_zero_right] at hy
      show r⁻¹ * ‖y‖ ≤ 1 / 2
      rw [inv_mul_eq_div, div_le_iff₀ hr]; linarith)
    simp [χ, h1]
  have hdχ : ∀ r x, fderiv ℝ (χ r) x v = fderiv ℝ φ x v * (1 - ψ r x) - φ x * fderiv ℝ (ψ r) x v := by
    intro r x
    have hφd := (hφ.differentiable (by simp) x).hasFDerivAt
    have hψd := ((hψc r).differentiable (by simp) x).hasFDerivAt
    have h := hφd.mul ((hasFDerivAt_const (1 : ℝ) x).sub hψd)
    change fderiv ℝ (fun x => φ x * (1 - ψ r x)) x v = _
    rw [show (fun x => φ x * (1 - ψ r x)) = φ * ((fun _ => (1 : ℝ)) - ψ r) from rfl, h.fderiv]
    simp; ring
  have hcdφ : Continuous (fun x => fderiv ℝ φ x v) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcdψ : ∀ r, Continuous (fun x => fderiv ℝ (ψ r) x v) := fun r =>
    ((hψc r).continuous_fderiv (by simp)).clm_apply continuous_const
  have hdφc : HasCompactSupport (fun x => fderiv ℝ φ x v) := hφc.fderiv_apply (𝕜 := ℝ) v
  -- integration by parts for each `r > 0`
  have I1 : ∀ r, Integrable (fun x => (φ x * (1 - ψ r x)) • fderiv ℝ g x v) μ := fun r =>
    hdg.integrable_smul_left_of_hasCompactSupport (hχc r).continuous (hχs r)
  have I2 : ∀ r, Integrable (fun x => (fderiv ℝ φ x v * (1 - ψ r x)) • g x) μ := fun r =>
    hgi.integrable_smul_left_of_hasCompactSupport
      (hcdφ.mul (continuous_const.sub (hψc r).continuous)) hdφc.mul_right
  have I3 : ∀ r, Integrable (fun x => (φ x * fderiv ℝ (ψ r) x v) • g x) μ := fun r =>
    hgi.integrable_smul_left_of_hasCompactSupport (hφ.continuous.mul (hcdψ r)) hφc.mul_right
  have key : ∀ r > 0, ∫ x, (φ x * (1 - ψ r x)) • fderiv ℝ g x v ∂μ =
      -∫ x, (fderiv ℝ φ x v * (1 - ψ r x)) • g x ∂μ +
        ∫ x, (φ x * fderiv ℝ (ψ r) x v) • g x ∂μ := by
    intro r hr
    have hibp := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ := μ) (f := χ r) (g := g)
      (v := v) (((I2 r).sub (I3 r)).congr (.of_forall fun x => by simp [hdχ, sub_smul])) (I1 r)
      (hgi.integrable_smul_left_of_hasCompactSupport (hχc r).continuous (hχs r))
      (fun x _ => (hχc r).contDiffAt.differentiableAt (by simp))
      (fun x hx => hd x (hχ0 r hr x hx))
    rw [hibp]
    simp only [hdχ, sub_smul]
    rw [integral_sub (I2 r) (I3 r)]
    abel
  -- the limits
  have hn1 : ∀ r x, ‖1 - ψ r x‖ ≤ 1 := fun r x => by
    rw [Real.norm_of_nonneg (by linarith [(hψ01 r x).2])]; linarith [(hψ01 r x).1]
  have hne : ∀ᵐ x ∂μ, x ≠ 0 := by
    rw [ae_iff]; simp [measure_singleton]
  have hev : ∀ x : E, x ≠ 0 → ∀ᶠ r in 𝓝[>] (0 : ℝ), ψ r x = 0 := fun x hx => by
    filter_upwards [Ioo_mem_nhdsGT (norm_pos_iff.2 hx)] with r hr
    exact hψ0 r hr.1 x hr.2.le
  have L1 : Tendsto (fun r => ∫ x, (φ x * (1 - ψ r x)) • fderiv ℝ g x v ∂μ) (𝓝[>] 0)
      (𝓝 (∫ x, φ x • fderiv ℝ g x v ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖φ x‖ * ‖fderiv ℝ g x v‖)
      (.of_forall fun r => (I1 r).aestronglyMeasurable) (.of_forall fun r => .of_forall fun x => ?_)
      (by simpa [norm_smul] using
        (hdg.integrable_smul_left_of_hasCompactSupport hφ.continuous hφc).norm) ?_
    · rw [norm_smul, norm_mul]
      calc ‖φ x‖ * ‖1 - ψ r x‖ * ‖fderiv ℝ g x v‖ ≤ ‖φ x‖ * 1 * ‖fderiv ℝ g x v‖ := by
            gcongr; exact hn1 r x
        _ = _ := by ring
    · filter_upwards [hne] with x hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev x hx] with r hr
      simp [hr]
  have L2 : Tendsto (fun r => ∫ x, (fderiv ℝ φ x v * (1 - ψ r x)) • g x ∂μ) (𝓝[>] 0)
      (𝓝 (∫ x, fderiv ℝ φ x v • g x ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖fderiv ℝ φ x v‖ * ‖g x‖)
      (.of_forall fun r => (I2 r).aestronglyMeasurable) (.of_forall fun r => .of_forall fun x => ?_)
      (by simpa [norm_smul] using
        (hgi.integrable_smul_left_of_hasCompactSupport hcdφ hdφc).norm) ?_
    · rw [norm_smul, norm_mul]
      calc ‖fderiv ℝ φ x v‖ * ‖1 - ψ r x‖ * ‖g x‖ ≤ ‖fderiv ℝ φ x v‖ * 1 * ‖g x‖ := by
            gcongr; exact hn1 r x
        _ = _ := by ring
    · filter_upwards [hne] with x hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev x hx] with r hr
      simp [hr]
  obtain ⟨Cφ, hCφ⟩ := hφ.continuous.bounded_above_of_compact_support hφc
  have hCφ0 : 0 ≤ Cφ := (norm_nonneg _).trans (hCφ 0)
  have L3 : Tendsto (fun r => ∫ x, (φ x * fderiv ℝ (ψ r) x v) • g x ∂μ) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using hsmall.const_mul (Cφ * A * ‖v‖))
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    have hzero : ∀ x ∉ closedBall (0 : E) r, (φ x * fderiv ℝ (ψ r) x v) • g x = 0 := by
      intro x hx
      rw [mem_closedBall, dist_zero_right, not_le] at hx
      simp [hdψ0 r hr x hx]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
    calc ‖∫ x in closedBall (0 : E) r, (φ x * fderiv ℝ (ψ r) x v) • g x ∂μ‖
        ≤ ∫ x in closedBall (0 : E) r, (Cφ * A * ‖v‖ * r⁻¹) * ‖g x‖ ∂μ := by
          refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on
            (I3 r).norm.integrableOn
            ((hgi.integrableOn_isCompact (isCompact_closedBall 0 r)).norm.const_mul _)
            measurableSet_closedBall fun x _ => ?_)
          rw [norm_smul, norm_mul]
          calc ‖φ x‖ * ‖fderiv ℝ (ψ r) x v‖ * ‖g x‖ ≤ Cφ * (A * r⁻¹ * ‖v‖) * ‖g x‖ := by
                gcongr
                · exact hCφ x
                · exact hdψb r hr x
            _ = Cφ * A * ‖v‖ * r⁻¹ * ‖g x‖ := by ring
      _ = Cφ * A * ‖v‖ * (r⁻¹ * ∫ x in closedBall (0 : E) r, ‖g x‖ ∂μ) := by
          rw [integral_const_mul]; ring
  have L : Tendsto (fun r => ∫ x, (φ x * (1 - ψ r x)) • fderiv ℝ g x v ∂μ) (𝓝[>] 0)
      (𝓝 (-∫ x, fderiv ℝ φ x v • g x ∂μ + 0)) := by
    refine (L2.neg.add L3).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    exact (key r hr).symm
  have := tendsto_nhds_unique L1 L
  rw [add_zero] at this
  rw [this, neg_neg]

/-- **`i` weak derivatives of a kernel smooth off `0`** [BP82, 3.5, p. 228]: if `Dʲg` is locally
integrable for `j ≤ i` and `r⁻¹ ∫_{|x| ≤ r} |Dʲg| → 0` for `j < i`, then
`∫ Dⁱφ(x)(w) g(x) dx = (−1)ⁱ ∫ φ(x) Dⁱg(x)(w) dx`. -/
theorem integral_iteratedFDeriv_smul_eq_of_singular [Nontrivial E] {g : E → F}
    (hg : ContDiffOn ℝ ∞ g {0}ᶜ) (i : ℕ)
    (hgi : ∀ j ≤ i, LocallyIntegrable (iteratedFDeriv ℝ j g) μ)
    (hsmall : ∀ j < i, Tendsto (fun r => r⁻¹ * ∫ x in closedBall (0 : E) r,
      ‖iteratedFDeriv ℝ j g x‖ ∂μ) (𝓝[>] 0) (𝓝 0))
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (w : Fin i → E) :
    ∫ x, iteratedFDeriv ℝ i φ x w • g x ∂μ =
      (-1 : ℝ) ^ i • ∫ x, φ x • iteratedFDeriv ℝ i g x w ∂μ := by
  induction i generalizing φ with
  | zero => simp
  | succ i ih =>
    set φ' : E → ℝ := fun y => fderiv ℝ φ y (w 0)
    have hφ' : ContDiff ℝ ∞ φ' :=
      (hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    have hφ'c : HasCompactSupport φ' := hφc.fderiv_apply (𝕜 := ℝ) (w 0)
    simp_rw [iteratedFDeriv_succ_eq_fderiv_apply hφ i _ w]
    rw [ih (fun j hj => hgi j (hj.trans (Nat.le_succ i)))
      (fun j hj => hsmall j (hj.trans (Nat.lt_succ_self i))) hφ' hφ'c (Fin.tail w)]
    set ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin i => E) F (Fin.tail w)
    set G' : E → F := fun x => iteratedFDeriv ℝ i g x (Fin.tail w)
    have hG'd : ∀ x, x ≠ 0 → DifferentiableAt ℝ (iteratedFDeriv ℝ i g) x := fun x hx =>
      (hg.contDiffAt (isOpen_compl_singleton.mem_nhds hx)).differentiableAt_iteratedFDeriv
        (by exact_mod_cast WithTop.coe_lt_top _)
    have hdG' : ∀ x, x ≠ 0 → fderiv ℝ G' x (w 0) = iteratedFDeriv ℝ (i + 1) g x w :=
      fun x hx => by
        rw [fderiv_continuousMultilinear_apply_const_apply (hG'd x hx),
          iteratedFDeriv_succ_apply_left]
    have hne : ∀ᵐ x ∂μ, x ≠ 0 := by
      rw [ae_iff]; simp [measure_singleton]
    have hG'i : LocallyIntegrable G' μ := locallyIntegrable_clm_comp ev (hgi i (Nat.le_succ i))
    have hdG'i : LocallyIntegrable (fun x => fderiv ℝ G' x (w 0)) μ := by
      have h1 := locallyIntegrable_clm_comp
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (i + 1) => E) F w) (hgi (i + 1) le_rfl)
      refine (locallyIntegrable_congr ?_).1 h1
      filter_upwards [hne] with x hx
      exact (hdG' x hx).symm
    have hsm : Tendsto (fun r => r⁻¹ * ∫ x in closedBall (0 : E) r, ‖G' x‖ ∂μ) (𝓝[>] 0)
        (𝓝 0) := by
      refine squeeze_zero' ?_ ?_ (by simpa using (hsmall i (Nat.lt_succ_self i)).const_mul ‖ev‖)
      · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
        exact mul_nonneg (inv_nonneg.2 hr.le) (integral_nonneg fun _ => norm_nonneg _)
      · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
        have hK := isCompact_closedBall (0 : E) r
        calc r⁻¹ * ∫ x in closedBall (0 : E) r, ‖G' x‖ ∂μ
            ≤ r⁻¹ * ∫ x in closedBall (0 : E) r, ‖ev‖ * ‖iteratedFDeriv ℝ i g x‖ ∂μ := by
              refine mul_le_mul_of_nonneg_left (setIntegral_mono_on
                ((hG'i.integrableOn_isCompact hK).norm)
                (((hgi i (Nat.le_succ i)).integrableOn_isCompact hK).norm.const_mul _)
                measurableSet_closedBall fun x _ => ev.le_opNorm _) (inv_nonneg.2 hr.le)
          _ = ‖ev‖ * (r⁻¹ * ∫ x in closedBall (0 : E) r, ‖iteratedFDeriv ℝ i g x‖ ∂μ) := by
              rw [integral_const_mul]; ring
    have hS1 := integral_fderiv_smul_eq_neg_of_singular (μ := μ)
      (fun x hx => (hG'd x hx).continuousMultilinear_apply_const _) hG'i (w 0) hdG'i hsm hφ hφc
    change (-1 : ℝ) ^ i • ∫ x, φ' x • G' x ∂μ = _
    rw [hS1, integral_congr_ae (g := fun x => φ x • iteratedFDeriv ℝ (i + 1) g x w)
      (by filter_upwards [hne] with x hx; rw [hdG' x hx]), smul_neg, pow_succ, mul_neg_one,
      neg_smul]

/-! ## Weak derivatives of convolutions -/

variable {F' F'' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedAddCommGroup F'']
  [NormedSpace ℝ F''] [CompleteSpace F'']

/-- **The weak derivatives of a convolution**: if `∫ Dⁱψ(w) g = (−1)ⁱ ∫ ψ g_w` for every smooth `ψ`
with compact support, then, `h` integrable and `M` bilinear,
`∫ Dⁱφ(y)(w) ∫ M(g(y − x), h(x)) dx dy = (−1)ⁱ ∫ φ(y) ∫ M(g_w(y − x), h(x)) dx dy`. -/
theorem integral_iteratedFDeriv_smul_integral_eq [CompleteSpace F] (M : F →L[ℝ] F' →L[ℝ] F'')
    {g gw : E → F} (hg : Integrable g μ) (hgw : Integrable gw μ) (i : ℕ) (w : Fin i → E)
    (hweak : ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫ x, iteratedFDeriv ℝ i ψ x w • g x ∂μ = (-1 : ℝ) ^ i • ∫ x, ψ x • gw x ∂μ)
    {h : E → F'} (hh : Integrable h μ) {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) :
    ∫ y, iteratedFDeriv ℝ i φ y w • ∫ x, M (g (y - x)) (h x) ∂μ ∂μ =
      (-1 : ℝ) ^ i • ∫ y, φ y • ∫ x, M (gw (y - x)) (h x) ∂μ ∂μ := by
  -- Fubini for a bounded continuous factor `a`
  have hfub : ∀ (a : E → ℝ), Continuous a → (∃ C, ∀ y, ‖a y‖ ≤ C) → ∀ k : E → F,
      Integrable k μ → ∫ y, a y • ∫ x, M (k (y - x)) (h x) ∂μ ∂μ =
        ∫ x, M (∫ y, a y • k (y - x) ∂μ) (h x) ∂μ := by
    intro a ha ⟨C, hC⟩ k hk
    have hP : Integrable (fun p : E × E => a p.1 • M.flip (h p.2) (k (p.1 - p.2))) (μ.prod μ) :=
      (hh.convolution_integrand M.flip hk).bdd_smul C
        (ha.measurable.comp measurable_fst).aestronglyMeasurable (.of_forall fun p => hC p.1)
    have e1 : ∀ y, a y • ∫ x, M (k (y - x)) (h x) ∂μ =
        ∫ x, a y • M.flip (h x) (k (y - x)) ∂μ := fun y => by
      rw [← integral_smul]; rfl
    have e2 : ∀ x, M (∫ y, a y • k (y - x) ∂μ) (h x) =
        ∫ y, a y • M.flip (h x) (k (y - x)) ∂μ := fun x => by
      have hi : Integrable (fun y => a y • k (y - x)) μ :=
        (hk.comp_sub_right x).bdd_smul C ha.aestronglyMeasurable (.of_forall hC)
      rw [← M.flip_apply, ← (M.flip (h x)).integral_comp_comm hi]
      simp only [map_smul]
    simp_rw [e1, e2]
    exact integral_integral_swap (f := fun y x => a y • M.flip (h x) (k (y - x))) hP
  have hDc : Continuous (fun y => iteratedFDeriv ℝ i φ y w) :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin i => E) ℝ w).continuous.comp
      (hφ.continuous_iteratedFDeriv (m := i) (by exact_mod_cast le_top))
  have hDcs : HasCompactSupport (fun y => iteratedFDeriv ℝ i φ y w) :=
    (hφc.iteratedFDeriv (𝕜 := ℝ) i).mono' fun y hy => by
      by_contra h'
      exact hy (by simp [image_eq_zero_of_notMem_tsupport h'])
  rw [hfub _ hDc (hDc.bounded_above_of_compact_support hDcs) g hg, hfub _ hφ.continuous
    (hφ.continuous.bounded_above_of_compact_support hφc) gw hgw, ← integral_smul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have hψ : ContDiff ℝ ∞ (fun z => φ (z + x)) := hφ.comp (contDiff_id.add contDiff_const)
  have hψc : HasCompactSupport (fun z => φ (z + x)) :=
    hφc.comp_homeomorph (Homeomorph.addRight x)
  have h1 := hweak _ hψ hψc
  simp only [iteratedFDeriv_comp_add_right] at h1
  have t1 : ∫ y, iteratedFDeriv ℝ i φ y w • g (y - x) ∂μ =
      ∫ z, iteratedFDeriv ℝ i φ (z + x) w • g z ∂μ := by
    rw [← integral_add_right_eq_self _ x]; simp
  have t2 : ∫ y, φ y • gw (y - x) ∂μ = ∫ z, φ (z + x) • gw z ∂μ := by
    rw [← integral_add_right_eq_self _ x]; simp
  change M (∫ y, iteratedFDeriv ℝ i φ y w • g (y - x) ∂μ) (h x) =
    (-1 : ℝ) ^ i • M (∫ y, φ y • gw (y - x) ∂μ) (h x)
  rw [t1, t2, h1, map_smul, smul_apply]

/-! ## Young's inequality `L_q ∗ L₁ ⊆ L_q` -/

omit [CompleteSpace F''] in
/-- **Young's inequality `L_q ∗ L₁ ⊆ L_q`**, for a continuous bilinear product:
`y ↦ |∫ M(κ(y − x), h(x)) dx|^q` is integrable for `|κ|^q` and `h` integrable, `q ≥ 1`. -/
theorem integrable_norm_rpow_integral_bilin (M : F →L[ℝ] F' →L[ℝ] F'') {κ : E → F}
    (hκ : AEStronglyMeasurable κ μ) {q : ℝ} (hq : 1 ≤ q)
    (hκq : Integrable (fun z => ‖κ z‖ ^ q) μ) {h : E → F'} (hh : Integrable h μ) :
    Integrable (fun y => ‖∫ x, M (κ (y - x)) (h x) ∂μ‖ ^ q) μ := by
  have hq0 : 0 < q := by linarith
  set f₁ : E → ℝ≥0∞ := fun y => ‖h y‖ₑ
  set g₁ : E → ℝ≥0∞ := fun z => ‖κ z‖ₑ
  have hY := lintegral_convolution_rpow_le (μ := μ) (f := f₁) (g := g₁)
    hh.aestronglyMeasurable.eNorm hκ.eNorm le_rfl hq hq le_rfl (by ring)
  have hfp : ∫⁻ y, f₁ y ^ (1 : ℝ) ∂μ < ⊤ := by simpa [f₁, HasFiniteIntegral] using hh.2
  have hgq : ∫⁻ z, g₁ z ^ q ∂μ < ⊤ := by
    have e : ∀ z, g₁ z ^ q = ‖‖κ z‖ ^ q‖ₑ := fun z => by
      rw [Real.eNorm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le, ofReal_norm]
    simp_rw [e]
    exact hκq.2
  have hpt : ∀ y, ‖∫ x, M (κ (y - x)) (h x) ∂μ‖ₑ ≤ ‖M‖ₑ * ∫⁻ x, f₁ x * g₁ (y - x) ∂μ := by
    intro y
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    rw [← lintegral_const_mul' _ _ eNorm_ne_top]
    refine lintegral_mono fun x => ?_
    calc ‖M (κ (y - x)) (h x)‖ₑ ≤ ‖M‖ₑ * ‖κ (y - x)‖ₑ * ‖h x‖ₑ := M.le_opENorm₂ _ _
      _ = ‖M‖ₑ * (f₁ x * g₁ (y - x)) := by simp only [f₁, g₁]; ring
  have hm : AEStronglyMeasurable (fun y => ∫ x, M (κ (y - x)) (h x) ∂μ) μ := by
    have hF : AEStronglyMeasurable (Function.uncurry fun y x => M (κ (y - x)) (h x))
        (μ.prod μ) :=
      M.continuous₂.comp_aestronglyMeasurable₂
        (hκ.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub_of_right_invariant μ μ))
        (hh.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
    exact hF.integral_prod_right'
  refine ⟨(hm.norm.aemeasurable.pow_const q).aestronglyMeasurable, ?_⟩
  have hfin : ∫⁻ y, ‖‖∫ x, M (κ (y - x)) (h x) ∂μ‖ ^ q‖ₑ ∂μ ≤
      ‖M‖ₑ ^ q * ((∫⁻ y, f₁ y ^ (1 : ℝ) ∂μ) ^ (q / 1) * (∫⁻ z, g₁ z ^ q ∂μ) ^ (q / q)) := by
    calc ∫⁻ y, ‖‖∫ x, M (κ (y - x)) (h x) ∂μ‖ ^ q‖ₑ ∂μ
        = ∫⁻ y, ‖∫ x, M (κ (y - x)) (h x) ∂μ‖ₑ ^ q ∂μ := by
          refine lintegral_congr fun y => ?_
          rw [Real.eNorm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
            ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le, ofReal_norm]
      _ ≤ ∫⁻ y, (‖M‖ₑ * ∫⁻ x, f₁ x * g₁ (y - x) ∂μ) ^ q ∂μ :=
          lintegral_mono fun y => ENNReal.rpow_le_rpow (hpt y) hq0.le
      _ = ‖M‖ₑ ^ q * ∫⁻ y, (∫⁻ x, f₁ x * g₁ (y - x) ∂μ) ^ q ∂μ := by
          simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le]
          rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq0.le eNorm_ne_top)]
      _ ≤ _ := by gcongr
  exact hfin.trans_lt (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hq0.le eNorm_ne_top)
    (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) hfp.ne)
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) hgq.ne)))

/-! ## Continuity of a distribution on translates -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- **`y ↦ ⟨T, h(· − y)⟩` is continuous** on a compact set `K`, for `T` a distribution on `Ω`, `h`
smooth with compact support and `Ψ y = h(· − y)` test functions on `Ω`, `y ∈ K`: `T` has finite
order `N` on `K + supp h`, and `Dʲh(· − y)`, `j ≤ N`, depend uniformly continuously on `y`. -/
theorem continuousOn_apply_translate {Ω : Opens E} (T : 𝓓'(Ω, ℝ)) {h : E → ℝ}
    (hh : ContDiff ℝ ∞ h) (hhc : HasCompactSupport h) {K : Set E} (hK : IsCompact K)
    (Ψ : E → 𝓓(Ω, ℝ)) (hΨ : ∀ y ∈ K, ∀ x, Ψ y x = h (x - y)) :
    ContinuousOn (fun y => T (Ψ y)) K := by
  set L := K + tsupport h
  have hL : IsCompact L := hK.add hhc.isCompact
  have hΨf : ∀ y ∈ K, ⇑(Ψ y) = fun x => h (x - y) := fun y hy => funext (hΨ y hy)
  have htr : ∀ y, tsupport (fun x => h (x - y)) = (· - y) ⁻¹' tsupport h := fun y =>
    tsupport_comp_eq_preimage h (Homeomorph.subRight y)
  have hΨL : ∀ y ∈ K, tsupport (Ψ y) ⊆ L := fun y hy x hx => by
    rw [hΨf y hy, htr] at hx
    exact ⟨y, hy, x - y, hx, add_sub_cancel y x⟩
  have hLΩ : L ⊆ Ω := by
    rintro z ⟨y, hy, w, hw, rfl⟩
    refine (Ψ y).tsupport_subset ?_
    rw [hΨf y hy, htr]
    simpa [add_sub_cancel_right, add_comm] using hw
  obtain ⟨N, C, hC0, hC⟩ := exists_bound_of_continuous (T : 𝓓(Ω, ℝ) →ₗ[ℝ] ℝ) T.continuous hL hLΩ
  have huc : UniformContinuous (fun z (j : Fin (N + 1)) => iteratedFDeriv ℝ j h z) :=
    uniformContinuous_pi.2 fun j => (hhc.iteratedFDeriv j).uniformContinuous_of_continuous
      (hh.continuous_iteratedFDeriv (m := j) (by exact_mod_cast le_top))
  refine Metric.continuousOn_iff.2 fun y hy ε hε => ?_
  have hε' : 0 < ε / (2 * (C + 1)) := by positivity
  obtain ⟨δ, hδ, hδε⟩ := Metric.uniformContinuous_iff.1 huc _ hε'
  refine ⟨δ, hδ, fun y' hy' hyy' => ?_⟩
  rw [dist_eq_norm, ← map_sub]
  have hsupp : tsupport (Ψ y' - Ψ y) ⊆ L :=
    (tsupport_sub _ _).trans (union_subset (hΨL y' hy') (hΨL y hy))
  have hbd : ∀ j ≤ N, ∀ x, ‖iteratedFDeriv ℝ j (Ψ y' - Ψ y) x‖ ≤ ε / (2 * (C + 1)) := by
    intro j hj x
    have hcd : ∀ y₀, ContDiff ℝ ∞ (fun x => h (x - y₀)) := fun y₀ =>
      hh.comp (contDiff_id.sub contDiff_const)
    have e : ⇑(Ψ y' - Ψ y) = (fun x => h (x - y')) - fun x => h (x - y) := by
      rw [FunLike.coe_sub, hΨf y' hy', hΨf y hy]
    rw [e, iteratedFDeriv_sub_apply ((hcd y').contDiffAt.of_le (by exact_mod_cast le_top))
      ((hcd y).contDiffAt.of_le (by exact_mod_cast le_top)), iteratedFDeriv_comp_sub,
      iteratedFDeriv_comp_sub, ← dist_eq_norm]
    have h1 := hδε (show dist (x - y') (x - y) < δ by
      rw [dist_sub_left]; exact hyy')
    exact ((dist_le_pi_dist _ _ ⟨j, Nat.lt_succ_of_le hj⟩).trans_lt h1).le
  have := hC (Ψ y' - Ψ y) hsupp _ hε'.le hbd
  refine this.trans_lt ?_
  rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
  nlinarith

/-! ## Vector-valued distributions -/

section Pi

variable {ι : Type*} [Fintype ι]

/-- **The exchange lemma for a distribution with values in `ℝ^ι`**, coordinatewise from
`apply_eq_integral_mul_apply`. -/
theorem apply_eq_integral_smul_apply_pi {Ω : Opens E} (T : 𝓓'(Ω, ι → ℝ)) {a : E → ℝ}
    (ha : Continuous a) (hac : HasCompactSupport a) {h : E → ℝ} (hh : ContDiff ℝ ∞ h)
    (hhc : HasCompactSupport h) (Ψ : E → 𝓓(Ω, ℝ)) (hΨ : ∀ y ∈ tsupport a, ∀ x, Ψ y x = h (x - y))
    (Φ : 𝓓(Ω, ℝ)) (hΦ : ∀ x, Φ x = ∫ y, a y * h (x - y) ∂μ) :
    Integrable (fun y => a y • T (Ψ y)) μ ∧ T Φ = ∫ y, a y • T (Ψ y) ∂μ := by
  have hB := fun B : ι => apply_eq_integral_mul_apply (μ := μ)
    (Distribution.mapCLM (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) B) T)
    ha hac hh hhc Ψ hΨ Φ hΦ
  have hBi : ∀ B, Integrable (fun y => (a y • T (Ψ y)) B) μ := fun B => by
    simpa using (hB B).1
  refine ⟨integrable_pi_iff.2 hBi, ?_⟩
  funext B
  rw [eval_integral hBi]
  simpa using (hB B).2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [μ.IsAddHaarMeasure]
  [Fintype ι] in
/-- `y ↦ ⟨T, h(· − y)⟩` is continuous on `K`, `T` with values in `ℝ^ι`. -/
theorem continuousOn_apply_translate_pi {Ω : Opens E} (T : 𝓓'(Ω, ι → ℝ)) {h : E → ℝ}
    (hh : ContDiff ℝ ∞ h) (hhc : HasCompactSupport h) {K : Set E} (hK : IsCompact K)
    (Ψ : E → 𝓓(Ω, ℝ)) (hΨ : ∀ y ∈ K, ∀ x, Ψ y x = h (x - y)) :
    ContinuousOn (fun y => T (Ψ y)) K :=
  continuousOn_pi.2 fun B => continuousOn_apply_translate
    (Distribution.mapCLM (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) B) T) hh hhc hK
    Ψ hΨ

end Pi

/-! ## The small-ball condition for a kernel of power growth -/

/-- `|x| ≤ N ‖x‖` on `ℝᴺ` with the sup norm. -/
theorem euclideanNorm_le_natCast_mul_norm {N : ℕ} (x : EuclideanPoint N) : euclideanNorm x ≤ N * ‖x‖ := by
  have hsq : euclideanNorm x ^ 2 ≤ (N * ‖x‖) ^ 2 := by
    rw [sq_euclideanNorm, euclideanNormSq]
    calc ∑ i, x i ^ 2 ≤ ∑ _i : Fin N, ‖x‖ ^ 2 := Finset.sum_le_sum fun i _ => by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (by simpa using norm_le_pi_norm x i) 2
      _ = N * ‖x‖ ^ 2 := by simp
      _ ≤ (N * ‖x‖) ^ 2 := by
          rw [mul_pow]
          have : (N : ℝ) ≤ (N : ℝ) ^ 2 := by
            rcases Nat.eq_zero_or_pos N with h | h
            · simp [h]
            · have : (1 : ℝ) ≤ N := by exact_mod_cast h
              nlinarith
          nlinarith [sq_nonneg ‖x‖]
  exact (pow_le_pow_iff_left₀ (euclideanNorm_nonneg x) (by positivity) two_ne_zero).1 hsq

omit [NormedSpace ℝ F] in
/-- **The small-ball condition** `r⁻¹ ∫_{‖z‖ ≤ r} |g| → 0` for `|g(z)| ≤ B |z|^s` near `0`,
`s > 1 − N`. -/
theorem tendsto_inv_mul_setIntegral_closedBall_of_le_rpow {N : ℕ} (hN : 0 < N)
    {g : EuclideanPoint N → F} (hgm : AEStronglyMeasurable g volume) {B s δ : ℝ} (hB : 0 ≤ B)
    (hδ : 0 < δ) (hs : 1 - (N : ℝ) < s)
    (hb : ∀ z, z ≠ 0 → ‖z‖ < δ → ‖g z‖ ≤ B * euclideanNorm z ^ s) :
    Tendsto (fun r => r⁻¹ * ∫ z in closedBall (0 : EuclideanPoint N) r, ‖g z‖)
      (𝓝[>] 0) (𝓝 0) := by
  set bound : EuclideanPoint N → ℝ := fun z =>
    N * B * (closedBall (0 : EuclideanPoint N) 1).indicator (fun z => euclideanNorm z ^ (s - 1)) z
  have hne : ∀ᵐ z ∂(volume : Measure (EuclideanPoint N)), z ≠ 0 := by
    have : Nontrivial (EuclideanPoint N) := by
      have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
      infer_instance
    rw [ae_iff]; simp [measure_singleton]
  have hbi : Integrable bound := by
    refine (Integrable.const_mul ?_ _)
    rw [integrable_indicator_iff measurableSet_closedBall]
    refine (integrableOn_euclideanNorm_rpow_ball hN (by linarith) ((N : ℝ) + 1)).mono_set
      fun z hz => ?_
    rw [mem_closedBall, dist_zero_right] at hz
    show euclideanNorm z < N + 1
    have := euclideanNorm_le_natCast_mul_norm z
    have : (N : ℝ) * ‖z‖ ≤ N := by nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    linarith
  have e : ∀ r, r⁻¹ * ∫ z in closedBall (0 : EuclideanPoint N) r, ‖g z‖ =
      ∫ z, r⁻¹ * (closedBall (0 : EuclideanPoint N) r).indicator (fun z => ‖g z‖) z := fun r => by
    rw [integral_const_mul, integral_indicator measurableSet_closedBall]
  simp_rw [e]
  suffices h : Tendsto (fun r => ∫ z, r⁻¹ * (closedBall (0 : EuclideanPoint N) r).indicator
      (fun z => ‖g z‖) z) (𝓝[>] 0) (𝓝 (∫ _z : EuclideanPoint N, (0 : ℝ))) by simpa using h
  refine tendsto_integral_filter_of_dominated_convergence bound
    (.of_forall fun r => ((hgm.norm.indicator measurableSet_closedBall).const_mul _)) ?_ hbi ?_
  · filter_upwards [Ioo_mem_nhdsGT (lt_min hδ one_pos)] with r hr
    filter_upwards [hne] with z hz
    by_cases hzr : z ∈ closedBall (0 : EuclideanPoint N) r
    · rw [indicator_of_mem hzr]
      have hzr' : ‖z‖ ≤ r := by rwa [mem_closedBall, dist_zero_right] at hzr
      have hz1 : z ∈ closedBall (0 : EuclideanPoint N) 1 := by
        rw [mem_closedBall, dist_zero_right]; linarith [hr.2.trans_le (min_le_right _ _)]
      simp only [bound, indicator_of_mem hz1]
      have hep := euclideanNorm_pos_of_ne_zero hz
      have hge := hb z hz (hzr'.trans_lt (hr.2.trans_le (min_le_left _ _)))
      have hen : euclideanNorm z ≤ N * r :=
        (euclideanNorm_le_natCast_mul_norm z).trans (by gcongr)
      rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.2 hr.1.le) (norm_nonneg _))]
      have hsplit : euclideanNorm z ^ s = euclideanNorm z ^ (s - 1) * euclideanNorm z := by
        rw [← Real.rpow_add_one hep.ne']; ring_nf
      calc r⁻¹ * ‖g z‖ ≤ r⁻¹ * (B * euclideanNorm z ^ s) := by
            gcongr; exact inv_nonneg.2 hr.1.le
        _ = B * euclideanNorm z ^ (s - 1) * (euclideanNorm z / r) := by
            rw [hsplit]; field_simp
        _ ≤ B * euclideanNorm z ^ (s - 1) * N := by
            gcongr
            rw [div_le_iff₀ hr.1]; exact hen
        _ = _ := by ring
    · rw [indicator_of_notMem hzr, mul_zero, norm_zero]
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hB) (indicator_nonneg
        (fun z _ => Real.rpow_nonneg (euclideanNorm_nonneg z) _) _)
  · filter_upwards [hne] with z hz
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (norm_pos_iff.2 hz)] with r hr
    rw [indicator_of_notMem (by rw [mem_closedBall, dist_zero_right, not_le]; exact hr.2),
      mul_zero]

end ClassicalAnalysis
