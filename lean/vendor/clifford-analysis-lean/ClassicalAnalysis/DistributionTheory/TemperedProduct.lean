/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.NormalizedRadial.Fourier

/-!
# Products and convolutions of tempered distributions, where they are genuine

The product of two tempered distributions is not defined in general; it is defined, and is a
product in `𝓢'`, in two cases: both are locally integrable functions whose product is again one
(tested against every Schwartz function), or one of them is a smooth function of temperate growth,
which multiplies every tempered distribution. The convolution `S ∗ T` of two tempered distributions
is, through the Fourier transform, the distribution whose Fourier transform is the product of
`𝓕S` and `𝓕T`, when that product is genuine. These are the products and convolutions of
[BDKDE04, §§4–5] "in the classical sense": the paper's genuine convolutions have Fourier transforms
that are products of locally integrable functions or of a polynomial with a distribution.

Clifford-valued kernels enter through their components, so the products come in finite sums
`∑ᵢ Pᵢ · Qᵢ` (the scalar part of a Clifford product of two vector-valued distributions is
`−∑ᵢ PᵢQᵢ`).

* `IsFunctionDist T g` — `T` is the function `g`: `⟨T, φ⟩ = ∫ g φ`, `g φ` integrable, for every
  Schwartz `φ`; `IsFunctionDist.locallyIntegrable`, `IsFunctionDist.ae_eq` — such a `g` is locally
  integrable and unique almost everywhere;
* `IsTemperedProductSum P Q R` — `R = ∑ᵢ Pᵢ · Qᵢ` as a genuine product; `IsTemperedProduct`,
  `IsTemperedConvolutionSum`, `IsTemperedConvolution`;
* `IsTemperedProductSum.unique`, `IsTemperedProductSum.symm` — the product is unique and
  commutative; `IsTemperedConvolutionSum.lineDerivOp_left` — `∂_v(S ∗ T) = (∂_v S) ∗ T` for a
  genuine convolution;
* `IsTemperedProductSum.smul_left`, `IsTemperedConvolution.smul_right`, … — scaling either factor;
* `temperedConvolve_eq_integral_of_isFunctionDist`,
  `temperedConvolve_eq_fourierInv_of_isFunctionDist` — `T ∗ f = ∫ g(· − u) f(u) du` for `T = g`, and `K ∗ f = 𝓕⁻[σ 𝓕f]` for `𝓕K = σ`.

Clifford-free.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter Topology Module
open scoped ContDiff SchwartzMap FourierTransform InnerProductSpace LineDeriv

namespace ClassicalAnalysis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-! ## Distributions given by functions -/

/-- **The tempered distribution `T` is the function `g`**: for every Schwartz `φ`, `g φ` is
integrable and `⟨T, φ⟩ = ∫ g φ`. -/
def IsFunctionDist (T : 𝓢'(V, ℂ)) (g : V → ℂ) : Prop :=
  ∀ φ : 𝓢(V, ℂ), Integrable (fun x => g x * φ x) ∧ T φ = ∫ x, g x * φ x

theorem IsFunctionDist.integrable {T : 𝓢'(V, ℂ)} {g : V → ℂ} (h : IsFunctionDist T g)
    (φ : 𝓢(V, ℂ)) : Integrable (fun x => g x * φ x) := (h φ).1

theorem IsFunctionDist.apply {T : 𝓢'(V, ℂ)} {g : V → ℂ} (h : IsFunctionDist T g)
    (φ : 𝓢(V, ℂ)) : T φ = ∫ x, g x * φ x := (h φ).2

/-- A tempered distribution whose Fourier transform is the function `g` acts on `φ` as
`∫ g 𝓕⁻φ`. -/
theorem apply_eq_integral_fourierInv {T : 𝓢'(V, ℂ)} {g : V → ℂ} (h : IsFunctionDist (𝓕 T) g)
    (φ : 𝓢(V, ℂ)) : T φ = ∫ ξ, g ξ * (𝓕⁻ φ) ξ := by
  rw [← h.apply, ← TemperedDistribution.fourierInv_apply, FourierTransform.fourierInv_fourier_eq]

theorem IsFunctionDist.congr_ae {T : 𝓢'(V, ℂ)} {g g' : V → ℂ} (h : IsFunctionDist T g)
    (hg : g =ᵐ[volume] g') : IsFunctionDist T g' := fun φ => by
  have he : (fun x => g x * φ x) =ᵐ[volume] fun x => g' x * φ x := by
    filter_upwards [hg] with x hx; rw [hx]
  exact ⟨(h.integrable φ).congr he, (h.apply φ).trans (integral_congr_ae he)⟩

theorem IsFunctionDist.smul {T : 𝓢'(V, ℂ)} {g : V → ℂ} (h : IsFunctionDist T g) (c : ℂ) :
    IsFunctionDist (c • T) (fun x => c * g x) := fun φ => by
  refine ⟨by simpa only [mul_assoc] using (h.integrable φ).const_mul c, ?_⟩
  rw [smul_apply, h.apply φ, smul_eq_mul, ← integral_const_mul]
  simp only [mul_assoc]

theorem IsFunctionDist.add {T T' : 𝓢'(V, ℂ)} {g g' : V → ℂ} (h : IsFunctionDist T g)
    (h' : IsFunctionDist T' g') : IsFunctionDist (T + T') (fun x => g x + g' x) := fun φ => by
  refine ⟨((h.integrable φ).add (h'.integrable φ)).congr
    (Eventually.of_forall fun x => by simp only [Pi.add_apply]; ring), ?_⟩
  rw [add_apply, h.apply φ, h'.apply φ, ← integral_add (h.integrable φ) (h'.integrable φ)]
  simp only [add_mul]

theorem IsFunctionDist.sum {ι : Type*} (s : Finset ι) {T : ι → 𝓢'(V, ℂ)} {g : ι → V → ℂ}
    (h : ∀ i ∈ s, IsFunctionDist (T i) (g i)) :
    IsFunctionDist (∑ i ∈ s, T i) (fun x => ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro φ
    simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 := (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    simpa only [Finset.sum_insert ha] using h1

omit [MeasurableSpace V] [BorelSpace V] in
/-- The smooth bump about `c`, equal to `1` on the ball of radius `1/2`. -/
theorem bumpSchwartz_eq_one {c x : V} (hx : x ∈ Metric.ball c (1 / 2)) :
    bumpSchwartz V c x = 1 := by
  rw [bumpSchwartz_apply, (halfUnitBump c).one_of_mem_closedBall
    (Metric.ball_subset_closedBall (by simpa [halfUnitBump] using hx)), Complex.ofReal_one]

/-- A function integrable against every Schwartz function is locally integrable. -/
theorem locallyIntegrable_of_forall_integrable_mul {g : V → ℂ}
    (h : ∀ φ : 𝓢(V, ℂ), Integrable (fun x => g x * φ x)) : LocallyIntegrable g volume := by
  intro x0
  refine ⟨Metric.ball x0 (1 / 2), Metric.ball_mem_nhds x0 (by norm_num), ?_⟩
  refine ((h (bumpSchwartz V x0)).integrableOn).congr_fun (fun x hx => ?_) measurableSet_ball
  simp only
  rw [bumpSchwartz_eq_one hx, mul_one]

theorem IsFunctionDist.locallyIntegrable {T : 𝓢'(V, ℂ)} {g : V → ℂ} (h : IsFunctionDist T g) :
    LocallyIntegrable g volume :=
  locallyIntegrable_of_forall_integrable_mul h.integrable

/-- **The function of a function distribution is unique almost everywhere.** -/
theorem IsFunctionDist.ae_eq {T : 𝓢'(V, ℂ)} {g g' : V → ℂ} (h : IsFunctionDist T g)
    (h' : IsFunctionDist T g') : g =ᵐ[volume] g' := by
  refine ae_eq_of_integral_contDiff_smul_eq h.locallyIntegrable h'.locallyIntegrable
    fun φ hφ hcs => ?_
  have e1 := h.apply (realTestSchwartz hφ hcs)
  have e2 := h'.apply (realTestSchwartz hφ hcs)
  simp only [realTestSchwartz_apply] at e1 e2
  have : ∫ x, g x * (φ x : ℂ) = ∫ x, g' x * (φ x : ℂ) := e1.symm.trans e2
  simpa only [Complex.real_smul, mul_comm] using this

/-- Two continuous functions equal almost everywhere are equal. -/
theorem eq_of_ae_eq_of_continuous {g g' : V → ℂ} (hg : Continuous g) (hg' : Continuous g')
    (h : g =ᵐ[volume] g') : g = g' :=
  (Continuous.ae_eq_iff_eq volume hg hg').1 h

/-- A smooth function of temperate growth is the distribution it defines. -/
theorem isFunctionDist_of_hasTemperateGrowth {g : V → ℂ} (hg : g.HasTemperateGrowth) :
    IsFunctionDist (hg.toTemperedDistribution volume) g := fun φ => by
  have hi : Integrable (fun x => g x * φ x) :=
    ((SchwartzMap.smulLeftCLM ℂ g φ).integrable (μ := volume)).congr (Eventually.of_forall
      fun x => by rw [SchwartzMap.smulLeftCLM_apply_apply hg, smul_eq_mul])
  refine ⟨hi, ?_⟩
  change ∫ x, φ x • g x = _
  simp only [smul_eq_mul, mul_comm]

/-- `𝓕δ = 1` as a function. -/
theorem isFunctionDist_fourier_delta_zero :
    IsFunctionDist (𝓕 (TemperedDistribution.delta (0 : V))) fun _ => 1 := by
  rw [TemperedDistribution.fourier_delta_zero]
  refine fun φ => ⟨by simpa using φ.integrable, ?_⟩
  simp only [one_mul]
  rfl

/-- The constant function `1` is the tempered distribution `∫ ·`. -/
theorem isFunctionDist_volume_one :
    IsFunctionDist (volume.toTemperedDistribution : 𝓢'(V, ℂ)) (fun _ => 1) := fun φ => by
  refine ⟨by simpa only [one_mul] using φ.integrable (μ := volume), ?_⟩
  change ∫ x, φ x = _
  simp only [one_mul]

/-- Two tempered distributions whose Fourier transforms are the same function are equal. -/
theorem eq_of_isFunctionDist_fourier {T T' : 𝓢'(V, ℂ)} {g : V → ℂ} (h : IsFunctionDist (𝓕 T) g)
    (h' : IsFunctionDist (𝓕 T') g) : T = T' := by
  ext φ
  rw [apply_eq_integral_fourierInv h, apply_eq_integral_fourierInv h']

/-- `|x| g φ` is integrable when `g` is a function distribution, from `|x| ≤ 1 + |x|²`. -/
theorem integrable_norm_mul_of_isFunctionDist {T : 𝓢'(V, ℂ)} {g : V → ℂ} (h : IsFunctionDist T g)
    (φ : 𝓢(V, ℂ)) : Integrable (fun x => ((‖x‖ : ℝ) : ℂ) * (g x * φ x)) := by
  have hw : (fun x : V => ((1 + ‖x‖ ^ 2 : ℝ) : ℂ)).HasTemperateGrowth :=
    (Complex.ofRealCLM.hasTemperateGrowth).comp
      ((Function.HasTemperateGrowth.const 1).add (Function.hasTemperateGrowth_norm_sq V))
  refine (h.integrable (SchwartzMap.smulLeftCLM ℂ (fun x : V => ((1 + ‖x‖ ^ 2 : ℝ) : ℂ)) φ)).mono
    ((Complex.continuous_ofReal.comp continuous_norm).aestronglyMeasurable.mul
      (h.integrable φ).aestronglyMeasurable) (Filter.Eventually.of_forall fun x => ?_)
  rw [SchwartzMap.smulLeftCLM_apply_apply hw, smul_eq_mul, norm_mul, norm_mul, norm_mul, norm_mul,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_norm,
    abs_of_pos (by positivity)]
  have h1 : ‖x‖ ≤ 1 + ‖x‖ ^ 2 := by nlinarith [sq_nonneg (‖x‖ - 1)]
  have h0 := mul_nonneg (norm_nonneg (g x)) (norm_nonneg (φ x))
  nlinarith [mul_le_mul_of_nonneg_right h1 h0]

/-- `T · g` for a function distribution `T = f` and `g` of temperate growth is the function
`f g`. -/
theorem IsFunctionDist.smulLeftCLM {T : 𝓢'(V, ℂ)} {f g : V → ℂ} (h : IsFunctionDist T f)
    (hg : g.HasTemperateGrowth) :
    IsFunctionDist (TemperedDistribution.smulLeftCLM ℂ g T) (fun x => g x * f x) := fun φ => by
  have e : ∀ x, f x * SchwartzMap.smulLeftCLM ℂ g φ x = g x * f x * φ x := fun x => by
    rw [SchwartzMap.smulLeftCLM_apply_apply hg, smul_eq_mul]; ring
  refine ⟨?_, ?_⟩
  · simpa only [e] using h.integrable (SchwartzMap.smulLeftCLM ℂ g φ)
  · rw [TemperedDistribution.smulLeftCLM_apply_apply, h.apply]
    simp only [e]

/-! ## Genuine products and convolutions -/

/-- **`R = ∑ᵢ Pᵢ · Qᵢ` as a genuine product of tempered distributions**: either all `Pᵢ`, `Qᵢ` are
functions `pᵢ`, `qᵢ` with `pᵢqᵢ` integrable against every Schwartz function and `R` is the function
`∑ᵢ pᵢqᵢ`, or all `Pᵢ` (or all `Qᵢ`) are smooth functions of temperate growth, multiplying the
other factor. -/
def IsTemperedProductSum {ι : Type*} [Fintype ι] (P Q : ι → 𝓢'(V, ℂ)) (R : 𝓢'(V, ℂ)) : Prop :=
  (∃ p q : ι → V → ℂ, (∀ i, IsFunctionDist (P i) (p i)) ∧ (∀ i, IsFunctionDist (Q i) (q i)) ∧
      (∀ i (φ : 𝓢(V, ℂ)), Integrable (fun x => p i x * q i x * φ x)) ∧
      IsFunctionDist R (fun x => ∑ i, p i x * q i x)) ∨
  (∃ p : ι → V → ℂ, (∀ i, (p i).HasTemperateGrowth ∧ IsFunctionDist (P i) (p i)) ∧
      R = ∑ i, TemperedDistribution.smulLeftCLM ℂ (p i) (Q i)) ∨
  (∃ q : ι → V → ℂ, (∀ i, (q i).HasTemperateGrowth ∧ IsFunctionDist (Q i) (q i)) ∧
      R = ∑ i, TemperedDistribution.smulLeftCLM ℂ (q i) (P i))

/-- **`R = P · Q` as a genuine product of tempered distributions.** -/
def IsTemperedProduct (P Q R : 𝓢'(V, ℂ)) : Prop :=
  IsTemperedProductSum (ι := Unit) (fun _ => P) (fun _ => Q) R

/-- **`W = ∑ᵢ Sᵢ ∗ Tᵢ` as a genuine convolution**: `𝓕W = ∑ᵢ 𝓕Sᵢ · 𝓕Tᵢ`, a genuine product. -/
def IsTemperedConvolutionSum {ι : Type*} [Fintype ι] (S T : ι → 𝓢'(V, ℂ)) (W : 𝓢'(V, ℂ)) :
    Prop :=
  IsTemperedProductSum (fun i => 𝓕 (S i)) (fun i => 𝓕 (T i)) (𝓕 W)

/-- **`W = S ∗ T` as a genuine convolution of tempered distributions**: `𝓕W = 𝓕S · 𝓕T`. -/
def IsTemperedConvolution (S T W : 𝓢'(V, ℂ)) : Prop :=
  IsTemperedProduct (𝓕 S) (𝓕 T) (𝓕 W)

theorem isTemperedConvolution_iff_sum (S T W : 𝓢'(V, ℂ)) :
    IsTemperedConvolution S T W ↔
      IsTemperedConvolutionSum (ι := Unit) (fun _ => S) (fun _ => T) W := Iff.rfl

/-- **The product is commutative.** -/
theorem IsTemperedProductSum.symm {ι : Type*} [Fintype ι] {P Q : ι → 𝓢'(V, ℂ)}
    {R : 𝓢'(V, ℂ)} (h : IsTemperedProductSum P Q R) : IsTemperedProductSum Q P R := by
  rcases h with ⟨p, q, hp, hq, hi, hR⟩ | ⟨p, hp, hR⟩ | ⟨q, hq, hR⟩
  · refine Or.inl ⟨q, p, hq, hp, fun i φ => by simpa only [mul_comm (q i _)] using hi i φ, ?_⟩
    simpa only [mul_comm (q _ _)] using hR
  · exact Or.inr (Or.inr ⟨p, hp, hR⟩)
  · exact Or.inr (Or.inl ⟨q, hq, hR⟩)

theorem IsTemperedProduct.symm {P Q R : 𝓢'(V, ℂ)} (h : IsTemperedProduct P Q R) :
    IsTemperedProduct Q P R := IsTemperedProductSum.symm h

theorem IsTemperedConvolutionSum.symm {ι : Type*} [Fintype ι] {S T : ι → 𝓢'(V, ℂ)}
    {W : 𝓢'(V, ℂ)} (h : IsTemperedConvolutionSum S T W) : IsTemperedConvolutionSum T S W :=
  IsTemperedProductSum.symm h

theorem IsTemperedConvolution.symm {S T W : 𝓢'(V, ℂ)} (h : IsTemperedConvolution S T W) :
    IsTemperedConvolution T S W := IsTemperedProductSum.symm h

/-- The function product: `∑ᵢ pᵢqᵢ` tested against `φ`. -/
theorem integral_sum_mul_eq {ι : Type*} [Fintype ι] {p q : ι → V → ℂ}
    (hi : ∀ i (φ : 𝓢(V, ℂ)), Integrable (fun x => p i x * q i x * φ x)) (φ : 𝓢(V, ℂ)) :
    ∫ x, (∑ i, p i x * q i x) * φ x = ∑ i, ∫ x, p i x * q i x * φ x := by
  rw [← integral_finsetSum _ fun i _ => hi i φ]
  simp only [Finset.sum_mul]

/-- `⟨∑ᵢ Qᵢ · pᵢ, φ⟩ = ∫ ∑ᵢ pᵢqᵢ φ` when `Qᵢ` are the functions `qᵢ`. -/
theorem sum_smulLeftCLM_apply_of_isFunctionDist {ι : Type*} [Fintype ι] {p q : ι → V → ℂ}
    {Q : ι → 𝓢'(V, ℂ)} (hp : ∀ i, (p i).HasTemperateGrowth) (hq : ∀ i, IsFunctionDist (Q i) (q i))
    (φ : 𝓢(V, ℂ)) :
    (∑ i, TemperedDistribution.smulLeftCLM ℂ (p i) (Q i)) φ =
      ∑ i, ∫ x, p i x * q i x * φ x := by
  rw [sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [((hq i).smulLeftCLM (hp i)).apply]

/-- **The genuine product is unique.** -/
theorem IsTemperedProductSum.unique {ι : Type*} [Fintype ι] {P Q : ι → 𝓢'(V, ℂ)}
    {R R' : 𝓢'(V, ℂ)} (h : IsTemperedProductSum P Q R) (h' : IsTemperedProductSum P Q R') :
    R = R' := by
  -- both functions: `R φ = ∑ᵢ ∫ pᵢ qᵢ φ` for any function representatives
  have key : ∀ {p q p' q' : ι → V → ℂ}, (∀ i, IsFunctionDist (P i) (p i)) →
      (∀ i, IsFunctionDist (Q i) (q i)) → (∀ i, IsFunctionDist (P i) (p' i)) →
      (∀ i, IsFunctionDist (Q i) (q' i)) → ∀ i (φ : 𝓢(V, ℂ)),
      ∫ x, p i x * q i x * φ x = ∫ x, p' i x * q' i x * φ x := by
    intro p q p' q' hp hq hp' hq' i φ
    refine integral_congr_ae ?_
    filter_upwards [(hp i).ae_eq (hp' i), (hq i).ae_eq (hq' i)] with x h1 h2
    rw [h1, h2]
  -- the value of a product with a function representation
  have val : ∀ {R : 𝓢'(V, ℂ)}, IsTemperedProductSum P Q R → ∀ {p q : ι → V → ℂ},
      (∀ i, IsFunctionDist (P i) (p i)) → (∀ i, IsFunctionDist (Q i) (q i)) →
      ∀ φ : 𝓢(V, ℂ), R φ = ∑ i, ∫ x, p i x * q i x * φ x := by
    intro R h p q hp hq φ
    rcases h with ⟨p', q', hp', hq', hi', hR⟩ | ⟨p', hp', hR⟩ | ⟨q', hq', hR⟩
    · rw [hR.apply, integral_sum_mul_eq hi']
      exact Finset.sum_congr rfl fun i _ => key hp' hq' hp hq i φ
    · rw [hR, sum_smulLeftCLM_apply_of_isFunctionDist (fun i => (hp' i).1) hq]
      exact Finset.sum_congr rfl fun i _ => key (fun i => (hp' i).2) hq hp hq i φ
    · rw [hR, sum_smulLeftCLM_apply_of_isFunctionDist (fun i => (hq' i).1) hp]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show (fun x => q' i x * p i x * φ x) = fun x => p i x * q' i x * φ x from
        funext fun x => by ring]
      exact key hp (fun i => (hq' i).2) hp hq i φ
  have h'' := h'
  rcases h with ⟨p, q, hp, hq, hi, hR⟩ | ⟨p, hp, hR⟩ | ⟨q, hq, hR⟩
  · ext φ
    rw [val h' hp hq φ, hR.apply, integral_sum_mul_eq hi]
  · rcases h' with ⟨p', q', hp', hq', -, -⟩ | ⟨p', hp', hR'⟩ | ⟨q', hq', hR'⟩
    · ext φ
      rw [val (Or.inr (Or.inl ⟨p, hp, hR⟩)) hp' hq' φ, val h'' hp' hq' φ]
    · rw [hR, hR']
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [eq_of_ae_eq_of_continuous (hp i).1.1.continuous (hp' i).1.1.continuous
        ((hp i).2.ae_eq (hp' i).2)]
    · ext φ
      rw [val (Or.inr (Or.inl ⟨p, hp, hR⟩)) (fun i => (hp i).2) (fun i => (hq' i).2) φ,
        val (Or.inr (Or.inr ⟨q', hq', hR'⟩)) (fun i => (hp i).2) (fun i => (hq' i).2) φ]
  · rcases h' with ⟨p', q', hp', hq', -, -⟩ | ⟨p', hp', hR'⟩ | ⟨q', hq', hR'⟩
    · ext φ
      rw [val (Or.inr (Or.inr ⟨q, hq, hR⟩)) hp' hq' φ, val h'' hp' hq' φ]
    · ext φ
      rw [val (Or.inr (Or.inr ⟨q, hq, hR⟩)) (fun i => (hp' i).2) (fun i => (hq i).2) φ,
        val (Or.inr (Or.inl ⟨p', hp', hR'⟩)) (fun i => (hp' i).2) (fun i => (hq i).2) φ]
    · rw [hR, hR']
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [eq_of_ae_eq_of_continuous (hq i).1.1.continuous (hq' i).1.1.continuous
        ((hq i).2.ae_eq (hq' i).2)]

theorem IsTemperedProduct.unique {P Q R R' : 𝓢'(V, ℂ)} (h : IsTemperedProduct P Q R)
    (h' : IsTemperedProduct P Q R') : R = R' := IsTemperedProductSum.unique h h'

/-- **The genuine convolution is unique.** -/
theorem IsTemperedConvolutionSum.unique {ι : Type*} [Fintype ι] {S T : ι → 𝓢'(V, ℂ)}
    {W W' : 𝓢'(V, ℂ)} (h : IsTemperedConvolutionSum S T W) (h' : IsTemperedConvolutionSum S T W') :
    W = W' :=
  tempered_eq_of_fourier_eq (IsTemperedProductSum.unique h h')

theorem IsTemperedConvolution.unique {S T W W' : 𝓢'(V, ℂ)} (h : IsTemperedConvolution S T W)
    (h' : IsTemperedConvolution S T W') : W = W' :=
  IsTemperedConvolutionSum.unique (ι := Unit) h h'

/-- A genuine product of functions. -/
theorem isTemperedProductSum_of_functions {ι : Type*} [Fintype ι] {P Q : ι → 𝓢'(V, ℂ)}
    {R : 𝓢'(V, ℂ)} {p q : ι → V → ℂ} (hp : ∀ i, IsFunctionDist (P i) (p i))
    (hq : ∀ i, IsFunctionDist (Q i) (q i))
    (hi : ∀ i (φ : 𝓢(V, ℂ)), Integrable (fun x => p i x * q i x * φ x))
    (hR : IsFunctionDist R (fun x => ∑ i, p i x * q i x)) : IsTemperedProductSum P Q R :=
  Or.inl ⟨p, q, hp, hq, hi, hR⟩

/-- A genuine product with a smooth left factor of temperate growth. -/
theorem isTemperedProductSum_of_temperate_left {ι : Type*} [Fintype ι] {P Q : ι → 𝓢'(V, ℂ)}
    {p : ι → V → ℂ} (hp : ∀ i, (p i).HasTemperateGrowth) (hP : ∀ i, IsFunctionDist (P i) (p i)) :
    IsTemperedProductSum P Q (∑ i, TemperedDistribution.smulLeftCLM ℂ (p i) (Q i)) :=
  Or.inr (Or.inl ⟨p, fun i => ⟨hp i, hP i⟩, rfl⟩)

theorem isTemperedProduct_of_functions {P Q R : 𝓢'(V, ℂ)} {p q : V → ℂ}
    (hp : IsFunctionDist P p) (hq : IsFunctionDist Q q)
    (hi : ∀ φ : 𝓢(V, ℂ), Integrable (fun x => p x * q x * φ x))
    (hR : IsFunctionDist R (fun x => p x * q x)) : IsTemperedProduct P Q R :=
  Or.inl ⟨fun _ => p, fun _ => q, fun _ => hp, fun _ => hq, fun _ => hi, by simpa using hR⟩

theorem isTemperedProduct_of_temperate_left {P Q : 𝓢'(V, ℂ)} {p : V → ℂ}
    (hp : p.HasTemperateGrowth) (hP : IsFunctionDist P p) :
    IsTemperedProduct P Q (TemperedDistribution.smulLeftCLM ℂ p Q) :=
  Or.inr (Or.inl ⟨fun _ => p, fun _ => ⟨hp, hP⟩, by simp⟩)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem smulLeftCLM_const_mul (c : ℂ) {g : V → ℂ} (hg : g.HasTemperateGrowth) (T : 𝓢'(V, ℂ)) :
    TemperedDistribution.smulLeftCLM ℂ (fun x => c * g x) T =
      c • TemperedDistribution.smulLeftCLM ℂ g T := by
  rw [show (fun x => c * g x) = c • g from rfl, TemperedDistribution.smulLeftCLM_smul hg]; rfl

/-! ## Scaling genuine products and convolutions -/

/-- Scaling the left factor of a genuine product. -/
theorem IsTemperedProductSum.smul_left {ι : Type*} [Fintype ι] {P Q : ι → 𝓢'(V, ℂ)}
    {R : 𝓢'(V, ℂ)} (h : IsTemperedProductSum P Q R) (c : ℂ) :
    IsTemperedProductSum (fun i => c • P i) Q (c • R) := by
  rcases h with ⟨p, q, hp, hq, hi, hR⟩ | ⟨p, hp, hR⟩ | ⟨q, hq, hR⟩
  · refine Or.inl ⟨fun i x => c * p i x, q, fun i => (hp i).smul c, hq, fun i φ => ?_, ?_⟩
    · exact ((hi i φ).const_mul c).congr (Eventually.of_forall fun x => by simp only; ring)
    · refine (hR.smul c).congr_ae (Eventually.of_forall fun x => ?_)
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
  · refine Or.inr (Or.inl ⟨fun i x => c * p i x, fun i => ⟨(Function.HasTemperateGrowth.const
      c).mul (hp i).1, (hp i).2.smul c⟩, ?_⟩)
    rw [hR, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => (smulLeftCLM_const_mul c (hp i).1 _).symm
  · refine Or.inr (Or.inr ⟨q, hq, ?_⟩)
    rw [hR, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => (map_smul _ c _).symm

theorem IsTemperedProductSum.smul_right {ι : Type*} [Fintype ι] {P Q : ι → 𝓢'(V, ℂ)}
    {R : 𝓢'(V, ℂ)} (h : IsTemperedProductSum P Q R) (c : ℂ) :
    IsTemperedProductSum P (fun i => c • Q i) (c • R) :=
  (h.symm.smul_left c).symm

theorem IsTemperedProduct.smul_left {P Q R : 𝓢'(V, ℂ)} (h : IsTemperedProduct P Q R) (c : ℂ) :
    IsTemperedProduct (c • P) Q (c • R) := IsTemperedProductSum.smul_left h c

theorem IsTemperedProduct.smul_right {P Q R : 𝓢'(V, ℂ)} (h : IsTemperedProduct P Q R) (c : ℂ) :
    IsTemperedProduct P (c • Q) (c • R) := IsTemperedProductSum.smul_right h c

theorem IsTemperedConvolution.smul_left {S T W : 𝓢'(V, ℂ)} (h : IsTemperedConvolution S T W)
    (c : ℂ) : IsTemperedConvolution (c • S) T (c • W) := by
  unfold IsTemperedConvolution at h ⊢
  rw [FourierTransform.fourier_smul, FourierTransform.fourier_smul]
  exact h.smul_left c

theorem IsTemperedConvolution.smul_right {S T W : 𝓢'(V, ℂ)} (h : IsTemperedConvolution S T W)
    (c : ℂ) : IsTemperedConvolution S (c • T) (c • W) :=
  (h.symm.smul_left c).symm

theorem IsTemperedConvolutionSum.smul_left {ι : Type*} [Fintype ι] {S T : ι → 𝓢'(V, ℂ)}
    {W : 𝓢'(V, ℂ)} (h : IsTemperedConvolutionSum S T W) (c : ℂ) :
    IsTemperedConvolutionSum (fun i => c • S i) T (c • W) := by
  unfold IsTemperedConvolutionSum at h ⊢
  simp only [FourierTransform.fourier_smul]
  exact h.smul_left c

theorem IsTemperedConvolutionSum.smul_right {ι : Type*} [Fintype ι] {S T : ι → 𝓢'(V, ℂ)}
    {W : 𝓢'(V, ℂ)} (h : IsTemperedConvolutionSum S T W) (c : ℂ) :
    IsTemperedConvolutionSum S (fun i => c • T i) (c • W) :=
  (h.symm.smul_left c).symm

/-! ## The derivation rule for genuine convolutions -/

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- `⟨x, v⟩` as a complex function of temperate growth. -/
theorem hasTemperateGrowth_inner_const (v : V) (c : ℂ) :
    (fun x : V => c * ((⟪x, v⟫_ℝ : ℝ) : ℂ)).HasTemperateGrowth :=
  (Function.HasTemperateGrowth.const c).mul (hasTemperateGrowth_ofReal_inner v)

/-- `𝓕(∂_v S) = 2πi⟨ξ, v⟩ 𝓕S`, as a product with a smooth multiplier. -/
theorem fourier_lineDerivOp_eq_smulLeftCLM (v : V) (S : 𝓢'(V, ℂ)) :
    𝓕 (∂_{v} S) = TemperedDistribution.smulLeftCLM ℂ
      (fun x : V => (2 * π * Complex.I) * ((⟪x, v⟫_ℝ : ℝ) : ℂ)) (𝓕 S) := by
  rw [fourier_lineDerivOp_eq_innerCoordMul,
    smulLeftCLM_const_mul _ (hasTemperateGrowth_ofReal_inner v)]

/-- Multiplying a function distribution by a smooth function of temperate growth. -/
theorem IsTemperedProductSum.smulLeftCLM_left {ι : Type*} [Fintype ι] {P Q : ι → 𝓢'(V, ℂ)}
    {R : 𝓢'(V, ℂ)} (h : IsTemperedProductSum P Q R) {g : V → ℂ} (hg : g.HasTemperateGrowth) :
    IsTemperedProductSum (fun i => TemperedDistribution.smulLeftCLM ℂ g (P i)) Q
      (TemperedDistribution.smulLeftCLM ℂ g R) := by
  rcases h with ⟨p, q, hp, hq, hi, hR⟩ | ⟨p, hp, hR⟩ | ⟨q, hq, hR⟩
  · refine Or.inl ⟨fun i x => g x * p i x, q, fun i => (hp i).smulLeftCLM hg, hq, fun i φ => ?_, ?_⟩
    · have := hi i (SchwartzMap.smulLeftCLM ℂ g φ)
      simp only [SchwartzMap.smulLeftCLM_apply_apply hg, smul_eq_mul] at this
      exact this.congr (Eventually.of_forall fun x => by ring)
    · have := hR.smulLeftCLM hg
      refine this.congr_ae (Eventually.of_forall fun x => ?_)
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
  · refine Or.inr (Or.inl ⟨fun i x => g x * p i x, fun i => ⟨hg.mul (hp i).1,
      (hp i).2.smulLeftCLM hg⟩, ?_⟩)
    rw [hR, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [TemperedDistribution.smulLeftCLM_smulLeftCLM_apply (hp i).1 hg]
    congr 2
    funext x
    simp only [Pi.mul_apply]; ring
  · refine Or.inr (Or.inr ⟨q, hq, ?_⟩)
    rw [hR, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [TemperedDistribution.smulLeftCLM_smulLeftCLM_apply hg (hq i).1,
      TemperedDistribution.smulLeftCLM_smulLeftCLM_apply (hq i).1 hg, mul_comm]

/-- **The derivation rule for a genuine convolution**: `∂_v(∑ᵢ Sᵢ ∗ Tᵢ) = ∑ᵢ (∂_v Sᵢ) ∗ Tᵢ`. -/
theorem IsTemperedConvolutionSum.lineDerivOp_left {ι : Type*} [Fintype ι] {S T : ι → 𝓢'(V, ℂ)}
    {W : 𝓢'(V, ℂ)} (h : IsTemperedConvolutionSum S T W) (v : V) :
    IsTemperedConvolutionSum (fun i => ∂_{v} (S i)) T (∂_{v} W) := by
  have := IsTemperedProductSum.smulLeftCLM_left h (hasTemperateGrowth_inner_const v
    (2 * π * Complex.I))
  unfold IsTemperedConvolutionSum
  simp only [fourier_lineDerivOp_eq_smulLeftCLM]
  exact this

/-- **The derivation rule for a genuine convolution**: `∂_v(∑ᵢ Sᵢ ∗ Tᵢ) = ∑ᵢ Sᵢ ∗ (∂_v Tᵢ)`. -/
theorem IsTemperedConvolutionSum.lineDerivOp_right {ι : Type*} [Fintype ι] {S T : ι → 𝓢'(V, ℂ)}
    {W : 𝓢'(V, ℂ)} (h : IsTemperedConvolutionSum S T W) (v : V) :
    IsTemperedConvolutionSum S (fun i => ∂_{v} (T i)) (∂_{v} W) :=
  (h.symm.lineDerivOp_left v).symm

theorem IsTemperedConvolution.lineDerivOp_left {S T W : 𝓢'(V, ℂ)}
    (h : IsTemperedConvolution S T W) (v : V) :
    IsTemperedConvolution (∂_{v} S) T (∂_{v} W) :=
  IsTemperedConvolutionSum.lineDerivOp_left (ι := Unit) h v

theorem IsTemperedConvolution.lineDerivOp_right {S T W : 𝓢'(V, ℂ)}
    (h : IsTemperedConvolution S T W) (v : V) :
    IsTemperedConvolution S (∂_{v} T) (∂_{v} W) :=
  IsTemperedConvolutionSum.lineDerivOp_right (ι := Unit) h v

/-! ## Convolutions with Schwartz functions -/

/-- `T ∗ f` for a function distribution `T = g`: `(T ∗ f)(y) = ∫ g(y − u) f(u) du`. -/
theorem temperedConvolve_eq_integral_of_isFunctionDist {T : 𝓢'(V, ℂ)} {g : V → ℂ}
    (h : IsFunctionDist T g) (f : 𝓢(V, ℂ)) (y : V) :
    temperedConvolve T f y = ∫ u, g (y - u) * f u := by
  rw [temperedConvolve, h.apply]
  simp_rw [schwartzReflectTranslate_apply]
  have := integral_sub_left_eq_self (fun z : V => g z * f (y - z)) volume y
  simp only [sub_sub_cancel] at this
  exact this.symm

/-- **`K ∗ f = 𝓕⁻[σ 𝓕f]`** for a tempered `K` with `𝓕K` the function `σ`. -/
theorem temperedConvolve_eq_fourierInv_of_isFunctionDist {K : 𝓢'(V, ℂ)} {σ : V → ℂ}
    (h : IsFunctionDist (𝓕 K) σ) (f : 𝓢(V, ℂ)) (y : V) :
    temperedConvolve K f y = 𝓕⁻ (fun ξ => σ ξ * 𝓕 f ξ) y := by
  have e : K (schwartzReflectTranslate V y f) = 𝓕 K (𝓕⁻ (schwartzReflectTranslate V y f)) := by
    rw [TemperedDistribution.fourier_apply, FourierTransform.fourier_fourierInv_eq]
  rw [temperedConvolve, e, h.apply, Real.fourierInv_eq']
  simp_rw [fourierInv_schwartzReflectTranslate]
  congr 1; funext ξ
  rw [smul_eq_mul, real_inner_comm]; ring

end ClassicalAnalysis
