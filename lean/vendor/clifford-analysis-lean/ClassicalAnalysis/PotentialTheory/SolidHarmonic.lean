/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Analysis.Distribution.TemperateGrowth
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import ClassicalAnalysis.Calculus.IteratedFDerivSymmetric

/-!
# Solid harmonics and homogeneous functions

On a finite-dimensional real inner product space `V`, a solid harmonic of degree `p` is a smooth
`Q : V → ℝ` with `Q(tx) = tᵖQ(x)` for every real `t` and `ΔQ = 0` (`IsSolidHarmonic`). The
homogeneity lemmas hold for functions with values in any real normed space:

* `eq_const_of_homogeneous_zero`, `eq_iteratedFDeriv_of_homogeneous`, `fderiv_homogeneous` (the
  derivative of a homogeneous function is homogeneous of one degree less),
  `fderiv_apply_self_of_homogeneous` (Euler's identity `Df(x)x = p f(x)`),
  `exists_norm_le_of_homogeneous` (`‖f(x)‖ ≤ C|x|ᵖ`), `hasTemperateGrowth_of_homogeneous`;
* `dirDeriv`, `dirDeriv_comm`, `laplacian_eq_sum_dirDeriv` — directional derivatives and the
  Laplacian in an orthonormal basis;
* `IsSolidHarmonic.euler`, `IsSolidHarmonic.sum_inner_mul_dirDeriv` (Euler),
  `IsSolidHarmonic.exists_abs_le`, `IsSolidHarmonic.dirDeriv_solid` (`∂_vQ` is a solid harmonic of
  degree `p − 1`).

The Fourier spectra of `|x|^s Q` are in `ClassicalAnalysis/Fourier/SolidHarmonicFourier.lean`; the
vector-valued harmonic homogeneous functions of the Gaussian moments
(`ClassicalAnalysis/Gaussian/GaussianHarmonicMoments.lean`) are related to these by
`IsSolidHarmonic.isHarmonicHomogeneous`. Clifford-free.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Module
open scoped InnerProductSpace Laplacian ContDiff

namespace ClassicalAnalysis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-! ## Solid harmonics -/

/-- The directional derivative `∂_v f = Df(·) v` of a real function. -/
def dirDeriv (v : V) (f : V → ℝ) : V → ℝ := fun x => fderiv ℝ f x v

/-- **A solid harmonic of degree `p`** on `V`: smooth, homogeneous of degree `p` for every real `t`
(`Q(tx) = tᵖQ(x)`, as a homogeneous polynomial is), and harmonic, `ΔQ = 0`. -/
structure IsSolidHarmonic (p : ℕ) (Q : V → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ Q
  homogeneous : ∀ (t : ℝ) x, Q (t • x) = t ^ p * Q x
  harmonic : Δ Q = 0

section Homogeneous

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [FiniteDimensional ℝ V] in
/-- A function homogeneous of degree `0` for every real `t` is constant. -/
theorem eq_const_of_homogeneous_zero {f : V → F} (hf : ∀ (t : ℝ) x, f (t • x) = t ^ 0 • f x)
    (x : V) : f x = f 0 := by
  have := hf 0 x
  rw [zero_smul, pow_zero, one_smul] at this
  exact this.symm

/-- A smooth homogeneous function of degree `p` is its `p`-th Taylor term:
`Q(x) = (1/p!) DᵖQ(0)(x, …, x)`. -/
theorem eq_iteratedFDeriv_of_homogeneous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℕ} {Q : E → ℝ} (hQ : ContDiff ℝ ∞ Q) (hh : ∀ (t : ℝ) x, Q (t • x) = t ^ p * Q x)
    (x : E) : Q x = (p.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ p Q 0 (fun _ => x) := by
  set L : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight x
  have hg : (Q ∘ L) = fun t => Q x * t ^ p := funext fun t => by
    simp [L, hh, mul_comm]
  have h1 := L.iteratedFDeriv_comp_right hQ 0 (i := p) (by exact_mod_cast le_top)
  have h2 : iteratedDeriv p (Q ∘ L) 0 = iteratedFDeriv ℝ p Q 0 (fun _ => x) := by
    rw [iteratedDeriv_eq_iteratedFDeriv, h1]
    simp [L]
  have h3 : iteratedDeriv p (fun t : ℝ => Q x * t ^ p) 0 = Q x * p.factorial := by
    rw [iteratedDeriv_const_mul _ (contDiffAt_id.pow p), iteratedDeriv_eq_iterate,
      iter_deriv_pow]
    simp only [Nat.sub_self, pow_zero, mul_one]
    congr 1
    rw [← Finset.prod_range_reflect]
    have : ∀ i ∈ Finset.range p, ((p : ℝ) - ((p - 1 - i : ℕ) : ℝ)) = ((i + 1 : ℕ) : ℝ) :=
      fun i hi => by
        have := Finset.mem_range.1 hi
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    rw [Finset.prod_congr rfl this, ← Nat.cast_prod, Finset.prod_range_add_one_eq_factorial]
  rw [← h2, hg, h3]
  have : (p.factorial : ℝ) ≠ 0 := by exact_mod_cast p.factorial_ne_zero
  field_simp

omit [FiniteDimensional ℝ V] in
/-- **The derivative of a homogeneous function is homogeneous** of one degree less: for `f` of class
`C¹`, `f(tx) = tᵖ⁺¹f(x)` for every real `t`, `Df(tx) = tᵖ Df(x)`. -/
theorem fderiv_homogeneous {p : ℕ} {f : V → F} (hf : ContDiff ℝ 1 f)
    (hh : ∀ (t : ℝ) x, f (t • x) = t ^ (p + 1) • f x) (t : ℝ) (x : V) :
    fderiv ℝ f (t • x) = t ^ p • fderiv ℝ f x := by
  have hd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have key : ∀ t : ℝ, t ≠ 0 → fderiv ℝ f (t • x) = t ^ p • fderiv ℝ f x := by
    intro t ht
    have h1 : HasFDerivAt (fun y => f (t • y)) ((fderiv ℝ f (t • x)).comp (t • ContinuousLinearMap.id ℝ V)) x :=
      (hd (t • x)).hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul t)
    have h2 : HasFDerivAt (fun y => f (t • y)) (t ^ (p + 1) • fderiv ℝ f x) x := by
      have := ((hd x).hasFDerivAt).const_smul (t ^ (p + 1))
      exact this.congr_of_eventuallyEq (Eventually.of_forall fun y => hh t y)
    have h3 := h1.unique h2
    ext v
    have := congrArg (fun L => L v) h3
    simp only [ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply] at this
    rw [map_smul, pow_succ', mul_smul] at this
    rw [smul_apply]
    exact smul_right_injective F ht this
  rcases eq_or_ne t 0 with rfl | ht
  · have hc : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by norm_num)
    have hl : Tendsto (fun t : ℝ => fderiv ℝ f (t • x)) (𝓝[≠] 0) (𝓝 (fderiv ℝ f ((0 : ℝ) • x))) :=
      ((hc.comp (continuous_id.smul continuous_const)).tendsto 0).mono_left nhdsWithin_le_nhds
    have hr : Tendsto (fun t : ℝ => t ^ p • fderiv ℝ f x) (𝓝[≠] 0)
        (𝓝 ((0 : ℝ) ^ p • fderiv ℝ f x)) :=
      (((continuous_pow p).smul continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique hl (hr.congr' (by
      filter_upwards [self_mem_nhdsWithin] with t ht using (key t ht).symm))
  · exact key t ht

omit [FiniteDimensional ℝ V] in
/-- **Euler's identity** `Df(x)x = p f(x)` for a differentiable `f` homogeneous of degree `p`. -/
theorem fderiv_apply_self_of_homogeneous {p : ℕ} {f : V → F} (hf : Differentiable ℝ f)
    (hh : ∀ (t : ℝ) x, f (t • x) = t ^ p • f x) (x : V) : fderiv ℝ f x x = (p : ℝ) • f x := by
  have h1 : HasDerivAt (fun t : ℝ => f (t • x)) (fderiv ℝ f ((1 : ℝ) • x) ((1 : ℝ) • x)) 1 :=
    (hf _).hasFDerivAt.comp_hasDerivAt (1 : ℝ) ((hasDerivAt_id (1 : ℝ)).smul_const x)
  have h2 : HasDerivAt (fun t : ℝ => f (t • x)) (((p : ℝ) * 1 ^ (p - 1)) • f x) 1 := by
    simp_rw [hh _ x]
    exact (hasDerivAt_pow p (1 : ℝ)).smul_const (f x)
  simpa using h1.unique h2

/-- A continuous function homogeneous of degree `p` is bounded by `C|x|ᵖ`. -/
theorem exists_norm_le_of_homogeneous {p : ℕ} {f : V → F} (hc : Continuous f)
    (hh : ∀ (t : ℝ) x, f (t • x) = t ^ p • f x) : ∃ C, 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C * ‖x‖ ^ p := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : V) 1).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · have h0 := hh 0 0
    rw [smul_zero] at h0
    rw [h0, norm_smul, norm_zero, norm_pow, norm_zero, mul_comm]
    exact mul_le_mul_of_nonneg_right ((hC 0 (by simp)).trans (le_max_left _ _)) (by positivity)
  · have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
    have hu : ‖x‖⁻¹ • x ∈ Metric.closedBall (0 : V) 1 := by
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    have := hh ‖x‖ (‖x‖⁻¹ • x)
    rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul] at this
    rw [this, norm_smul, norm_pow, norm_norm, mul_comm]
    exact mul_le_mul_of_nonneg_right ((hC _ hu).trans (le_max_left _ _)) (by positivity)

universe u w in
/-- The induction behind `hasTemperateGrowth_of_homogeneous`, in the universe of the derivatives. -/
theorem hasTemperateGrowth_of_homogeneous_max_univ {V : Type u} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] : ∀ (p : ℕ) {F : Type (max u w)}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : V → F}, ContDiff ℝ ∞ f →
    (∀ (t : ℝ) x, f (t • x) = t ^ p • f x) → f.HasTemperateGrowth
  | 0, F, _, _, f, _, hh => by
    have : f = fun _ => f 0 := funext (eq_const_of_homogeneous_zero hh)
    rw [this]
    exact Function.HasTemperateGrowth.const _
  | p + 1, F, _, _, f, hf, hh => by
    have hD := hasTemperateGrowth_of_homogeneous_max_univ p (F := V →L[ℝ] F)
      (hf.fderiv_right (m := ∞) (by simp)) (fderiv_homogeneous (hf.of_le (by simp)) hh)
    obtain ⟨C, hC0, hC⟩ := exists_norm_le_of_homogeneous hf.continuous hh
    refine Function.HasTemperateGrowth.of_fderiv hD (hf.differentiable (by simp)) (k := p + 1)
      (C := C) fun x => (hC x).trans ?_
    gcongr
    linarith [norm_nonneg x]

/-- **A smooth homogeneous function has temperate growth**: its derivatives are homogeneous, hence
of polynomial growth. -/
theorem hasTemperateGrowth_of_homogeneous {p : ℕ} {f : V → F} (hf : ContDiff ℝ ∞ f)
    (hh : ∀ (t : ℝ) x, f (t • x) = t ^ p • f x) : f.HasTemperateGrowth := by
  let e : ULift.{u_1} F ≃L[ℝ] F := ContinuousLinearEquiv.ulift
  have h := hasTemperateGrowth_of_homogeneous_max_univ.{u_1, u_2} p (F := ULift.{u_1} F)
    (f := fun x => e.symm (f x)) (e.symm.contDiff.comp hf) fun t x => by
      simp only [hh t x, map_smul]
  have : f = fun x => e (e.symm (f x)) := funext fun x => by simp
  rw [this]
  exact e.hasTemperateGrowth.comp h

end Homogeneous

namespace IsSolidHarmonic

variable {p : ℕ} {Q : V → ℝ} (hQ : IsSolidHarmonic p Q)
include hQ

theorem differentiable : Differentiable ℝ Q := hQ.contDiff.differentiable (by simp)

theorem homogeneous_smul (t : ℝ) (x : V) : Q (t • x) = t ^ p • Q x := hQ.homogeneous t x

/-- `|Q(x)| ≤ C|x|ᵖ`. -/
theorem exists_abs_le : ∃ C, 0 ≤ C ∧ ∀ x, |Q x| ≤ C * ‖x‖ ^ p :=
  exists_norm_le_of_homogeneous hQ.contDiff.continuous hQ.homogeneous_smul

/-- **Euler's identity** `DQ(x)x = pQ(x)`. -/
theorem euler (x : V) : fderiv ℝ Q x x = p * Q x := by
  simpa [smul_eq_mul] using fderiv_apply_self_of_homogeneous hQ.differentiable hQ.homogeneous_smul x

/-- **Euler's identity in an orthonormal basis**: `∑ᵢ ⟨x, bᵢ⟩ ∂_{bᵢ}Q(x) = pQ(x)`. -/
theorem sum_inner_mul_dirDeriv {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) (x : V) :
    ∑ i, ⟪x, b i⟫_ℝ * dirDeriv (b i) Q x = p * Q x := by
  have hx : fderiv ℝ Q x x = fderiv ℝ Q x (∑ i, ⟪b i, x⟫_ℝ • b i) := by rw [b.sum_repr' x]
  rw [← hQ.euler x, hx, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, real_inner_comm]
  rfl

theorem contDiff_dirDeriv (v : V) : ContDiff ℝ ∞ (dirDeriv v Q) :=
  (hQ.contDiff.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem hasTemperateGrowth_ofReal : (fun x : V => (Q x : ℂ)).HasTemperateGrowth :=
  hasTemperateGrowth_of_homogeneous (p := p) (Complex.ofRealCLM.contDiff.comp hQ.contDiff) fun t x => by
    simp only [hQ.homogeneous t x, Complex.real_smul]
    push_cast; ring

end IsSolidHarmonic

omit [FiniteDimensional ℝ V] in
/-- The second directional derivative is the second derivative: `∂_u∂_vf(x) = D²f(x)uv`. -/
theorem dirDeriv_dirDeriv_eq {f : V → ℝ} (hf : ContDiff ℝ 2 f) (u v x : V) :
    dirDeriv u (dirDeriv v f) x = fderiv ℝ (fderiv ℝ f) x u v := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x
  show fderiv ℝ (fun y => fderiv ℝ f y v) x u = _
  rw [fderiv_clm_apply hd (differentiableAt_const v)]
  simp

omit [FiniteDimensional ℝ V] in
/-- **Schwarz's theorem**: `∂_u∂_vf = ∂_v∂_uf` for `f` of class `C²`. -/
theorem dirDeriv_comm {f : V → ℝ} (hf : ContDiff ℝ 2 f) (u v : V) :
    dirDeriv u (dirDeriv v f) = dirDeriv v (dirDeriv u f) := by
  funext x
  exact fderiv_fderiv_apply_comm hf le_rfl x v u

/-- `Δf = ∑ᵢ ∂_{bᵢ}∂_{bᵢ}f` in an orthonormal basis. -/
theorem laplacian_eq_sum_dirDeriv {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) {f : V → ℝ}
    (hf : ContDiff ℝ 2 f) (x : V) : Δ f x = ∑ i, dirDeriv (b i) (dirDeriv (b i) f) x := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f b]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_two_apply, dirDeriv_dirDeriv_eq hf]
  rfl

namespace IsSolidHarmonic

variable {p : ℕ} {Q : V → ℝ} (hQ : IsSolidHarmonic p Q)
include hQ

/-- `∑ᵢ ∂_{bᵢ}∂_{bᵢ}Q = 0`. -/
theorem sum_dirDeriv_dirDeriv {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) (x : V) :
    ∑ i, dirDeriv (b i) (dirDeriv (b i) Q) x = 0 := by
  rw [← laplacian_eq_sum_dirDeriv b (hQ.contDiff.of_le (by simp)), hQ.harmonic]
  rfl

/-- **`∂_vQ` is a solid harmonic of degree `p − 1`.** -/
theorem dirDeriv_solid (v : V) : IsSolidHarmonic (p - 1) (dirDeriv v Q) where
  contDiff := hQ.contDiff_dirDeriv v
  homogeneous t x := by
    rcases p with _ | p
    · have hc : Q = fun _ => Q 0 := funext (eq_const_of_homogeneous_zero hQ.homogeneous_smul)
      rw [hc]
      simp [ClassicalAnalysis.dirDeriv]
    · have h := fderiv_homogeneous (hQ.contDiff.of_le (by simp)) hQ.homogeneous_smul t x
      simp only [ClassicalAnalysis.dirDeriv, h, Nat.add_sub_cancel, smul_apply,
        smul_eq_mul]
  harmonic := by
    have h2 : ContDiff ℝ ∞ (ClassicalAnalysis.dirDeriv v Q) := hQ.contDiff_dirDeriv v
    funext x
    set b := stdOrthonormalBasis ℝ V
    rw [laplacian_eq_sum_dirDeriv b (h2.of_le (by simp))]
    have hcomm : ∀ i, ClassicalAnalysis.dirDeriv (b i) (ClassicalAnalysis.dirDeriv (b i)
        (ClassicalAnalysis.dirDeriv v Q)) = ClassicalAnalysis.dirDeriv v
          (ClassicalAnalysis.dirDeriv (b i) (ClassicalAnalysis.dirDeriv (b i) Q)) := fun i => by
      rw [dirDeriv_comm (hQ.contDiff.of_le (by simp)) (b i) v,
        dirDeriv_comm ((hQ.contDiff_dirDeriv (b i)).of_le (by simp)) (b i) v]
    simp only [hcomm]
    have hdiff : ∀ i, DifferentiableAt ℝ (ClassicalAnalysis.dirDeriv (b i)
        (ClassicalAnalysis.dirDeriv (b i) Q)) x := fun i =>
      ((((hQ.contDiff_dirDeriv (b i))).fderiv_right (m := ∞) (by simp)).clm_apply
        contDiff_const).differentiable (by simp) x
    set g := fun i => ClassicalAnalysis.dirDeriv (b i) (ClassicalAnalysis.dirDeriv (b i) Q)
    have hsum : (∑ i, g i) = 0 := funext fun y => by
      rw [Finset.sum_apply]; exact hQ.sum_dirDeriv_dirDeriv b y
    have hf := fderiv_sum (u := Finset.univ) (A := g) (x := x) (fun i _ => hdiff i)
    rw [hsum] at hf
    have h0 : ∑ i, ClassicalAnalysis.dirDeriv v (g i) x = (∑ i, fderiv ℝ (g i) x) v := by
      rw [sum_apply]; rfl
    rw [h0, ← hf]
    simp

end IsSolidHarmonic

end ClassicalAnalysis
