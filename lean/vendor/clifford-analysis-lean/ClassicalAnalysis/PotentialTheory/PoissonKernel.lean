/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# The Poisson kernel is harmonic; differentiation under the integral

Clifford-free statements behind `Harmonic/PoissonHarmonic.lean`, on a finite-dimensional real
inner product space `E`, proved once and offered to mathlib as they stand (`plan.md` §4, M2).

* **The Laplacian is the trace of the derivative of the gradient**
  (`laplacian_eq_sum_inner_of_hasFDerivAt`): if `∇f = v` near `x` and `v` has derivative `Dv` at
  `x`, then `Δf(x) = ∑ᵢ ⟪Dv bᵢ, bᵢ⟫` for an orthonormal basis `b`.
* **The Poisson kernel is harmonic off its pole** (`laplacian_poissonKernelFun_eq_zero`):
  `Δₓ [(1 − ‖x‖²) ‖x − ω‖^{−d}] = 0` for `‖ω‖ = 1`, `x ≠ ω`, `d = dim E`.  The gradient is
  `s₁ x + s₂ (x − ω)` with `s₁ = −2q^{−d/2}`, `s₂ = −d(1 − ‖x‖²)q^{−d/2−1}`, `q = ‖x − ω‖²`
  (`hasFDerivAt_poissonKernelFun`), the Hessian is explicit (`hasFDerivAt_poissonKernelGrad`),
  and its trace is `2d q^{−d/2−1} ((1 − ‖x‖²) + 2⟨x, x − ω⟩ − q) = 0`
  (`sum_inner_poissonKernelHess_eq_zero`); the gradient and Hessian are jointly continuous in
  `(x, ω)` off the diagonal.
* **Differentiation and continuity under the integral** over a compact parameter space with a
  finite measure (`hasFDerivAt_integral_of_continuousOn`,
  `continuousAt_integral_of_continuousOn`): a jointly continuous derivative is dominated on a
  compact neighbourhood, so mathlib's `hasFDerivAt_integral_of_dominated_of_fderiv_le` applies.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Laplacian InnerProductSpace

namespace ClassicalAnalysis

/-! ## The Laplacian through the gradient -/

section Gradient

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `∑ᵢ ⟪(c.smulRight z) bᵢ, bᵢ⟫ = c z` for an orthonormal basis `b`. -/
theorem sum_inner_smulRight (b : OrthonormalBasis ι ℝ E) (c : E →L[ℝ] ℝ) (z : E) :
    ∑ i, inner ℝ ((c.smulRight z) (b i)) (b i) = c z := by
  have hz : z = ∑ i, inner ℝ (b i) z • b i := (b.sum_repr' z).symm
  conv_rhs => rw [hz]
  simp only [ContinuousLinearMap.smulRight_apply, inner_smul_left, map_sum, map_smul,
    smul_eq_mul, RCLike.conj_to_real]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_comm]
  ring

/-- `∑ᵢ ⟪(a • id) bᵢ, bᵢ⟫ = a · #ι` for an orthonormal basis `b`. -/
theorem sum_inner_smul_id (b : OrthonormalBasis ι ℝ E) (a : ℝ) :
    ∑ i, inner ℝ ((a • ContinuousLinearMap.id ℝ E) (b i)) (b i) = a * Fintype.card ι := by
  simp [inner_smul_left, b.orthonormal.1, mul_comm]

variable [FiniteDimensional ℝ E]

/-- **The Laplacian is the trace of the derivative of the gradient**: if `∇f = v` near `x` and
`v` has derivative `Dv` at `x`, then `Δf(x) = ∑ᵢ ⟪Dv bᵢ, bᵢ⟫`. -/
theorem laplacian_eq_sum_inner_of_hasFDerivAt {f : E → ℝ} {v : E → E} {Dv : E →L[ℝ] E} {x : E}
    (h1 : ∀ᶠ y in 𝓝 x, HasFDerivAt f (innerSL ℝ (v y)) y) (h2 : HasFDerivAt v Dv x)
    (b : OrthonormalBasis ι ℝ E) :
    Δ f x = ∑ i, inner ℝ (Dv (b i)) (b i) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f b]
  have hfd : fderiv ℝ f =ᶠ[𝓝 x] fun y => innerSL ℝ (v y) := h1.mono fun y hy => hy.fderiv
  have hd : HasFDerivAt (fun y => innerSL ℝ (v y)) ((innerSL ℝ).comp Dv) x :=
    (innerSL ℝ).hasFDerivAt.comp x h2
  have h2f : fderiv ℝ (fderiv ℝ f) x = (innerSL ℝ).comp Dv :=
    (hd.congr_of_eventuallyEq hfd).fderiv
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_two_apply]
  simp [h2f]

end Gradient

/-! ## The kernel, its gradient and its Hessian -/

section Kernel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The unnormalized Poisson kernel `(1 − ‖x‖²) (‖x − ω‖²)^{−d/2}`. -/
def poissonKernelFun (d : ℝ) (ω x : E) : ℝ := (1 - ‖x‖ ^ 2) * (‖x - ω‖ ^ 2) ^ (-d / 2)

/-- Its gradient `s₁ x + s₂ (x − ω)`. -/
def poissonKernelGrad (d : ℝ) (ω x : E) : E :=
  (-2 * (‖x - ω‖ ^ 2) ^ (-d / 2)) • x +
    (-d * (1 - ‖x‖ ^ 2) * (‖x - ω‖ ^ 2) ^ (-d / 2 - 1)) • (x - ω)

/-- Its Hessian, the derivative of the gradient. -/
def poissonKernelHess (d : ℝ) (ω x : E) : E →L[ℝ] E :=
  (-2 * (‖x - ω‖ ^ 2) ^ (-d / 2)) • ContinuousLinearMap.id ℝ E +
    ((-2 * (-d / 2 * (‖x - ω‖ ^ 2) ^ (-d / 2 - 1) * 2)) • innerSL ℝ (x - ω)).smulRight x +
      ((-d * (1 - ‖x‖ ^ 2) * (‖x - ω‖ ^ 2) ^ (-d / 2 - 1)) • ContinuousLinearMap.id ℝ E +
        ((-d * (1 - ‖x‖ ^ 2) * ((-d / 2 - 1) * (‖x - ω‖ ^ 2) ^ (-d / 2 - 1 - 1) * 2)) •
            innerSL ℝ (x - ω) +
          ((‖x - ω‖ ^ 2) ^ (-d / 2 - 1) * (2 * d)) • innerSL ℝ x).smulRight (x - ω))

omit [InnerProductSpace ℝ E] in
theorem norm_sub_sq_pos {ω x : E} (hx : x ≠ ω) : 0 < ‖x - ω‖ ^ 2 := by
  have : 0 < ‖x - ω‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
  positivity

theorem hasFDerivAt_norm_sub_sq (ω x : E) :
    HasFDerivAt (fun y : E => ‖y - ω‖ ^ 2) (2 • (innerSL ℝ (x - ω))) x := by
  have h := (hasFDerivAt_id x).sub_const ω |>.norm_sq
  simpa using h

theorem hasFDerivAt_one_sub_norm_sq (x : E) :
    HasFDerivAt (fun y : E => 1 - ‖y‖ ^ 2) (-(2 • innerSL ℝ x)) x := by
  have h := (hasFDerivAt_id x).norm_sq.const_sub 1
  simpa using h

/-- **The gradient of the kernel**, off the pole. -/
theorem hasFDerivAt_poissonKernelFun (d : ℝ) {ω x : E} (hx : x ≠ ω) :
    HasFDerivAt (poissonKernelFun d ω) (innerSL ℝ (poissonKernelGrad d ω x)) x := by
  have hB := (hasFDerivAt_norm_sub_sq ω x).rpow_const (p := -d / 2)
    (Or.inl (norm_sub_sq_pos hx).ne')
  show HasFDerivAt (fun y => (1 - ‖y‖ ^ 2) * (‖y - ω‖ ^ 2) ^ (-d / 2)) _ x
  refine ((hasFDerivAt_one_sub_norm_sq x).mul hB).congr_fderiv ?_
  ext h
  simp [poissonKernelGrad]
  ring

/-- **The Hessian of the kernel**, off the pole. -/
theorem hasFDerivAt_poissonKernelGrad (d : ℝ) {ω x : E} (hx : x ≠ ω) :
    HasFDerivAt (poissonKernelGrad d ω) (poissonKernelHess d ω x) x := by
  have hq := (norm_sub_sq_pos hx).ne'
  have hQ := hasFDerivAt_norm_sub_sq ω x
  have hs1 := (hQ.rpow_const (p := -d / 2) (Or.inl hq)).const_mul (-2)
  have hs2 := ((hasFDerivAt_one_sub_norm_sq x).const_mul (-d)).mul
    (hQ.rpow_const (p := -d / 2 - 1) (Or.inl hq))
  have hv := (hs1.smul (hasFDerivAt_id x)).add (hs2.smul ((hasFDerivAt_id x).sub_const ω))
  refine (hv.congr_of_eventuallyEq (f₁ := poissonKernelGrad d ω)
    (Eventually.of_forall fun y => by simp [poissonKernelGrad, mul_assoc])).congr_fderiv ?_
  ext h
  simp [poissonKernelHess]
  ring_nf

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- **The trace of the Hessian vanishes**: for `‖ω‖ = 1`, `x ≠ ω` and `d` the number of vectors of
an orthonormal basis, `d = dim E`. -/
theorem sum_inner_poissonKernelHess_eq_zero {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {d : ℝ} (hι : (Fintype.card ι : ℝ) = d) {ω x : E} (hω : ‖ω‖ = 1) (hx : x ≠ ω) :
    ∑ i, inner ℝ (poissonKernelHess d ω x (b i)) (b i) = 0 := by
  have hq0 := norm_sub_sq_pos hx
  simp only [poissonKernelHess, add_apply, inner_add_left, Finset.sum_add_distrib]
  rw [sum_inner_smul_id, sum_inner_smulRight, sum_inner_smul_id, sum_inner_smulRight, hι]
  simp [inner_sub_right, real_inner_comm ω x]
  have hω2 : ‖ω‖ ^ 2 = 1 := by rw [hω]; norm_num
  have hQ' : ‖x - ω‖ ^ 2 = ‖x‖ ^ 2 - 2 * inner ℝ ω x + 1 := by
    rw [norm_sub_sq_real, real_inner_comm, hω]; ring
  have hv : (‖x - ω‖ ^ 2) ^ (-d / 2) =
      (‖x - ω‖ ^ 2) ^ (-d / 2 - 1) * ‖x - ω‖ ^ 2 := by
    rw [← Real.rpow_add_one hq0.ne']; ring_nf
  have hu : (‖x - ω‖ ^ 2) ^ (-d / 2 - 1 - 1) * ‖x - ω‖ ^ 2 = (‖x - ω‖ ^ 2) ^ (-d / 2 - 1) := by
    rw [← Real.rpow_add_one hq0.ne']; ring_nf
  rw [hω2, hv]
  set T := (‖x - ω‖ ^ 2) ^ (-d / 2 - 1)
  set U := (‖x - ω‖ ^ 2) ^ (-d / 2 - 1 - 1)
  linear_combination (-2 * d * (1 - ‖x‖ ^ 2) * (-d / 2 - 1)) * hu +
    (2 * d * (1 - ‖x‖ ^ 2) * (-d / 2 - 1) * U - 2 * d * T) * hQ'

/-- **The Poisson kernel is harmonic off its pole**:
`Δₓ [(1 − ‖x‖²) ‖x − ω‖^{−d}] = 0` for `‖ω‖ = 1`, `x ≠ ω`, `d = dim E`. -/
theorem laplacian_poissonKernelFun_eq_zero {ω x : E} (hω : ‖ω‖ = 1) (hx : x ≠ ω) :
    Δ (poissonKernelFun (Module.finrank ℝ E) ω) x = 0 := by
  have hev : ∀ᶠ y in 𝓝 x, HasFDerivAt (poissonKernelFun (Module.finrank ℝ E) ω)
      (innerSL ℝ (poissonKernelGrad (Module.finrank ℝ E) ω y)) y := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact hasFDerivAt_poissonKernelFun _ hy
  rw [laplacian_eq_sum_inner_of_hasFDerivAt hev (hasFDerivAt_poissonKernelGrad _ hx)
    (stdOrthonormalBasis ℝ E)]
  exact sum_inner_poissonKernelHess_eq_zero _ (by simp) hω hx

end Kernel

/-! ## Continuity of the gradient and the Hessian off the diagonal -/

section Continuity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
theorem continuousAt_norm_sub_sq_rpow (a : ℝ) {p : E × E} (hp : p.1 ≠ p.2) :
    ContinuousAt (fun q : E × E => (‖q.1 - q.2‖ ^ 2) ^ a) p :=
  ((continuous_fst.sub continuous_snd).norm.pow 2).continuousAt.rpow_const
    (Or.inl (norm_sub_sq_pos hp).ne')

omit [InnerProductSpace ℝ E] in
/-- The kernel is jointly continuous in `(x, ω)` off the diagonal. -/
theorem continuousOn_poissonKernelFun (d : ℝ) :
    ContinuousOn (fun p : E × E => poissonKernelFun d p.2 p.1) {p | p.1 ≠ p.2} := by
  intro p hp
  refine ContinuousAt.continuousWithinAt ?_
  have hA : ContinuousAt (fun q : E × E => 1 - ‖q.1‖ ^ 2) p := by fun_prop
  exact hA.mul (continuousAt_norm_sub_sq_rpow _ hp)

/-- The gradient of the kernel is jointly continuous in `(x, ω)` off the diagonal. -/
theorem continuousOn_poissonKernelGrad (d : ℝ) :
    ContinuousOn (fun p : E × E => poissonKernelGrad d p.2 p.1) {p | p.1 ≠ p.2} := by
  intro p hp
  refine ContinuousAt.continuousWithinAt ?_
  have r1 := continuousAt_norm_sub_sq_rpow (-d / 2) hp
  have r2 := continuousAt_norm_sub_sq_rpow (-d / 2 - 1) hp
  have hA : ContinuousAt (fun q : E × E => 1 - ‖q.1‖ ^ 2) p := by fun_prop
  have hxw : ContinuousAt (fun q : E × E => q.1 - q.2) p := by fun_prop
  have t1 : ContinuousAt (fun q : E × E => (-2 * (‖q.1 - q.2‖ ^ 2) ^ (-d / 2)) • q.1) p :=
    (continuousAt_const.mul r1).smul continuousAt_fst
  have t2 : ContinuousAt (fun q : E × E =>
      (-d * (1 - ‖q.1‖ ^ 2) * (‖q.1 - q.2‖ ^ 2) ^ (-d / 2 - 1)) • (q.1 - q.2)) p :=
    ((continuousAt_const.mul hA).mul r2).smul hxw
  exact t1.add t2

/-- The Hessian of the kernel is jointly continuous in `(x, ω)` off the diagonal. -/
theorem continuousOn_poissonKernelHess (d : ℝ) :
    ContinuousOn (fun p : E × E => poissonKernelHess d p.2 p.1) {p | p.1 ≠ p.2} := by
  intro p hp
  refine ContinuousAt.continuousWithinAt ?_
  have hsr : ∀ {c : E × E → E →L[ℝ] ℝ} {z : E × E → E}, ContinuousAt c p → ContinuousAt z p →
      ContinuousAt (fun q => (c q).smulRight (z q)) p := fun hc hz =>
    (ContinuousLinearMap.smulRightL ℝ E E).continuous₂.continuousAt.comp (hc.prodMk hz)
  have hin : ∀ {z : E × E → E}, ContinuousAt z p → ContinuousAt (fun q => innerSL ℝ (z q)) p :=
    fun hz => (innerSL ℝ).continuous.continuousAt.comp hz
  have r1 := continuousAt_norm_sub_sq_rpow (-d / 2) hp
  have r2 := continuousAt_norm_sub_sq_rpow (-d / 2 - 1) hp
  have r3 := continuousAt_norm_sub_sq_rpow (-d / 2 - 1 - 1) hp
  have hA : ContinuousAt (fun q : E × E => 1 - ‖q.1‖ ^ 2) p := by fun_prop
  have hx : ContinuousAt (fun q : E × E => q.1) p := continuousAt_fst
  have hxw : ContinuousAt (fun q : E × E => q.1 - q.2) p := by fun_prop
  have t1 : ContinuousAt (fun q : E × E =>
      (-2 * (‖q.1 - q.2‖ ^ 2) ^ (-d / 2)) • ContinuousLinearMap.id ℝ E) p :=
    (continuousAt_const.mul r1).smul continuousAt_const
  have t2 : ContinuousAt (fun q : E × E =>
      ((-2 * (-d / 2 * (‖q.1 - q.2‖ ^ 2) ^ (-d / 2 - 1) * 2)) • innerSL ℝ (q.1 - q.2)).smulRight
        q.1) p :=
    hsr ((continuousAt_const.mul ((continuousAt_const.mul r2).mul continuousAt_const)).smul
      (hin hxw)) hx
  have t3 : ContinuousAt (fun q : E × E =>
      (-d * (1 - ‖q.1‖ ^ 2) * (‖q.1 - q.2‖ ^ 2) ^ (-d / 2 - 1)) • ContinuousLinearMap.id ℝ E) p :=
    ((continuousAt_const.mul hA).mul r2).smul continuousAt_const
  have t4 : ContinuousAt (fun q : E × E =>
      ((-d * (1 - ‖q.1‖ ^ 2) * ((-d / 2 - 1) * (‖q.1 - q.2‖ ^ 2) ^ (-d / 2 - 1 - 1) * 2)) •
          innerSL ℝ (q.1 - q.2) +
        ((‖q.1 - q.2‖ ^ 2) ^ (-d / 2 - 1) * (2 * d)) • innerSL ℝ q.1).smulRight (q.1 - q.2)) p :=
    hsr ((((continuousAt_const.mul hA).mul ((continuousAt_const.mul r3).mul
      continuousAt_const)).smul (hin hxw)).add ((r2.mul continuousAt_const).smul (hin hx))) hxw
  exact (t1.add t2).add (t3.add t4)

end Continuity

/-! ## Differentiating under the integral over a compact parameter space -/

section Parametric

variable {α H G : Type*} [TopologicalSpace α] [CompactSpace α] [MeasurableSpace α]
  [OpensMeasurableSpace α] [SecondCountableTopology α] {μ : Measure α} [IsFiniteMeasure μ]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [ProperSpace H]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **Differentiation under the integral**: over a compact parameter space with a finite
measure, if `F x` is continuous for `x ∈ U` open and its derivative `F' x a` in `x` is jointly
continuous on `U × α`, then `∫ F x` has derivative `∫ F' x`. -/
theorem hasFDerivAt_integral_of_continuousOn {F : H → α → G} {F' : H → α → H →L[ℝ] G}
    {U : Set H} (hU : IsOpen U) (hF : ∀ x ∈ U, Continuous (F x))
    (hF' : ContinuousOn (fun p : H × α => F' p.1 p.2) (U ×ˢ Set.univ))
    (hd : ∀ x ∈ U, ∀ a, HasFDerivAt (F · a) (F' x a) x) {x₀ : H} (hx₀ : x₀ ∈ U) :
    HasFDerivAt (fun x => ∫ a, F x a ∂μ) (∫ a, F' x₀ a ∂μ) x₀ := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU x₀ hx₀
  have hsub : Metric.closedBall x₀ (ε / 2) ⊆ U :=
    (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball
  have hK : IsCompact (Metric.closedBall x₀ (ε / 2) ×ˢ (Set.univ : Set α)) :=
    (isCompact_closedBall _ _).prod isCompact_univ
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hF'.mono (Set.prod_mono hsub subset_rfl))
  have hslice : Continuous (F' x₀) :=
    hF'.comp_continuous (continuous_const.prodMk continuous_id) fun a => ⟨hx₀, trivial⟩
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (s := Metric.ball x₀ (ε / 2))
    (bound := fun _ => C) (Metric.ball_mem_nhds x₀ (half_pos hε)) ?_ ?_
    hslice.aestronglyMeasurable ?_ (integrable_const C) ?_
  · filter_upwards [hU.mem_nhds hx₀] with x hx
    exact (hF x hx).aestronglyMeasurable
  · exact (hF x₀ hx₀).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · exact Eventually.of_forall fun a x hx =>
      hC (x, a) ⟨Metric.ball_subset_closedBall hx, trivial⟩
  · exact Eventually.of_forall fun a x hx => hd x (hsub (Metric.ball_subset_closedBall hx)) a

omit [NormedSpace ℝ H] in
/-- **Continuity under the integral**: over a compact parameter space with a finite measure, a
function jointly continuous on `U × α`, `U` open, integrates to a function continuous on `U`. -/
theorem continuousAt_integral_of_continuousOn {F : H → α → G} {U : Set H} (hU : IsOpen U)
    (hF : ContinuousOn (fun p : H × α => F p.1 p.2) (U ×ˢ Set.univ)) {x₀ : H} (hx₀ : x₀ ∈ U) :
    ContinuousAt (fun x => ∫ a, F x a ∂μ) x₀ := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU x₀ hx₀
  have hsub : Metric.closedBall x₀ (ε / 2) ⊆ U :=
    (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball
  have hK : IsCompact (Metric.closedBall x₀ (ε / 2) ×ˢ (Set.univ : Set α)) :=
    (isCompact_closedBall _ _).prod isCompact_univ
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hF.mono (Set.prod_mono hsub subset_rfl))
  refine continuousAt_of_dominated (bound := fun _ => C) ?_ ?_ (integrable_const C) ?_
  · filter_upwards [hU.mem_nhds hx₀] with x hx
    exact (hF.comp_continuous (continuous_const.prodMk continuous_id)
      fun a => ⟨hx, trivial⟩).aestronglyMeasurable
  · filter_upwards [Metric.closedBall_mem_nhds x₀ (half_pos hε)] with x hx
    exact Eventually.of_forall fun a => hC (x, a) ⟨hx, trivial⟩
  · refine Eventually.of_forall fun a => ?_
    have h1 : ContinuousAt (fun p : H × α => F p.1 p.2) (x₀, a) :=
      hF.continuousAt (prod_mem_nhds (hU.mem_nhds hx₀) univ_mem)
    exact h1.comp (f := fun x : H => (x, a)) (continuous_id.prodMk continuous_const).continuousAt

end Parametric

end ClassicalAnalysis
