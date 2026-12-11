/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DistributionTheory.TestTranslates
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution

/-!
# A distribution commutes with the integral of the translates of a test function

For a real distribution `T` on an open `Ω`, `a` continuous with compact support and `h` smooth with
compact support such that the translates `h(· − y)`, `y ∈ supp a`, are test functions in `Ω`,
`⟨T, ∫ a(y) h(· − y) dy⟩ = ∫ a(y) ⟨T, h(· − y)⟩ dy` (`apply_eq_integral_mul_apply`) [Sch66, VI §3,
p. 157; BP82, proof of Theorem 3.6, p. 229], the integrand being integrable.

## The argument

* `Dʲ(a ⋆ h) = a ⋆ Dʲh` (`iteratedFDeriv_integral_mul_sub`), from mathlib's derivative of a
  convolution with a `C¹` function of compact support.
* `T` has finite order `N` on the compact set `L = supp a + supp h`
  (`exists_bound_of_continuous`), so on the test functions supported in `L` it factors through
  `J ψ = (Dʲψ)_{j ≤ N}` with values in the Banach space `∏_{j ≤ N} BC(E, Lʲ(E; ℝ))`; by Hahn–Banach
  it is `g ∘ J` for a continuous linear functional `g`.
* `y ↦ a(y) J(h(· − y))` is continuous with compact support, hence Bochner integrable, with
  integral `J(a ⋆ h)`, evaluated pointwise; so `T(a ⋆ h) = g(∫ a J h(· − y)) = ∫ a(y) T(h(· − y))`.
## Shrunken sets and mollified tests

The open set `Ω_ε` of the points with a ball of radius greater than `ε` in `Ω` (`shrinkOpens`),
exhausting `Ω` along `ε = 1/(N + 1)` (`exists_subset_shrinkOpens`, `shrinkIndex`); the reflected
and translated test functions `x ↦ h(y − x)`, `x ↦ ⟨S, φ(· + x)⟩` on `Ω` (`reflectTest`,
`translateTestOn`); and, for the mollifications `ρⱼ ⋆ a` of a continuous `a` with compact support,
`∂ᵥ(ρ ⋆ g) = ρ ⋆ ∂ᵥg` (`fderiv_convolution_apply`) and `∫ B(ρⱼ ⋆ a, b) → ∫ B(a, b)`
(`tendsto_integral_convolution_bilin`) [BP82, proof of Theorem 3.6].
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric TopologicalSpace MeasureTheory
open scoped Distributions ContDiff Pointwise Convolution BoundedContinuousFunction

namespace ClassicalAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **`Dʲ(a ⋆ h) = a ⋆ Dʲh`** for `a` locally integrable and `h` smooth with compact support. -/
theorem iteratedFDeriv_integral_mul_sub {a : E → ℝ} (ha : LocallyIntegrable a μ) {h : E → ℝ}
    (hh : ContDiff ℝ ∞ h) (hhc : HasCompactSupport h) (j : ℕ) :
    iteratedFDeriv ℝ j (fun x => ∫ t, a t * h (x - t) ∂μ) =
      fun x => ∫ t, a t • iteratedFDeriv ℝ j h (x - t) ∂μ := by
  induction j with
  | zero =>
    funext x
    have hcomm := (continuousMultilinearCurryFin0 ℝ E ℝ).symm.toLinearIsometry.integral_comp_comm
      (μ := μ) (fun t => a t * h (x - t))
    simp only [LinearIsometryEquiv.coe_toLinearIsometry] at hcomm
    rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply, ← hcomm]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    show (continuousMultilinearCurryFin0 ℝ E ℝ).symm (a t * h (x - t)) =
      a t • (continuousMultilinearCurryFin0 ℝ E ℝ).symm (h (x - t))
    rw [← smul_eq_mul, LinearIsometryEquiv.map_smul]
  | succ j ih =>
    funext x
    rw [iteratedFDeriv_succ_eq_comp_left, ih]
    simp only [Function.comp_apply]
    have hD := (hhc.iteratedFDeriv (n := j) (𝕜 := ℝ)).hasFDerivAt_convolution_right
      (ContinuousLinearMap.lsmul ℝ ℝ) ha
      (hh.iteratedFDeriv_right (i := j) (m := 1) (by exact_mod_cast le_top)) x
    have hconv : (a ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] iteratedFDeriv ℝ j h) =
        fun x => ∫ t, a t • iteratedFDeriv ℝ j h (x - t) ∂μ := by
      funext y
      rfl
    rw [hconv] at hD
    have hcomm := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => E) ℝ).symm
      |>.toLinearIsometry.integral_comp_comm (μ := μ)
      (fun t => (ContinuousLinearMap.lsmul ℝ ℝ).precompR E (a t)
        (fderiv ℝ (iteratedFDeriv ℝ j h) (x - t)))
    simp only [LinearIsometryEquiv.coe_toLinearIsometry] at hcomm
    rw [hD.fderiv]
    erw [← hcomm]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only
    rw [show iteratedFDeriv ℝ (j + 1) h (x - t) =
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => E) ℝ).symm
        (fderiv ℝ (iteratedFDeriv ℝ j h) (x - t)) from by rw [iteratedFDeriv_succ_eq_comp_left]; rfl,
      ← LinearIsometryEquiv.map_smul]
    congr 1

/-- **A functional dominated by a linear map into a normed space factors through it**, by
Hahn–Banach: if `‖T ψ‖ ≤ C ‖J ψ‖` then `T = g ∘ J` for a continuous linear `g`. -/
theorem exists_continuousLinearMap_comp_eq {D B : Type*} [AddCommGroup D] [Module ℝ D]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (J : D →ₗ[ℝ] B) (T : D →ₗ[ℝ] ℝ) (C : ℝ)
    (hT : ∀ ψ, ‖T ψ‖ ≤ C * ‖J ψ‖) : ∃ g : B →L[ℝ] ℝ, ∀ ψ, g (J ψ) = T ψ := by
  have hker : LinearMap.ker J ≤ LinearMap.ker T := fun ψ hψ => by
    rw [LinearMap.mem_ker] at hψ ⊢
    have := hT ψ
    rw [hψ, norm_zero, mul_zero] at this
    exact norm_le_zero_iff.1 this
  let e : (D ⧸ LinearMap.ker J) ≃ₗ[ℝ] LinearMap.range J := LinearMap.quotKerEquivRange J
  let q : (D ⧸ LinearMap.ker J) →ₗ[ℝ] ℝ := (LinearMap.ker J).liftQ T hker
  let f₀ : LinearMap.range J →ₗ[ℝ] ℝ := q ∘ₗ (e.symm : LinearMap.range J →ₗ[ℝ] _)
  have hf₀ : ∀ ψ, f₀ ⟨J ψ, LinearMap.mem_range_self J ψ⟩ = T ψ := by
    intro ψ
    have : e.symm ⟨J ψ, LinearMap.mem_range_self J ψ⟩ = Submodule.Quotient.mk ψ := by
      rw [LinearEquiv.symm_apply_eq]; rfl
    show q (e.symm _) = _
    rw [this]
    rfl
  let f₁ : LinearMap.range J →L[ℝ] ℝ := f₀.mkContinuous C fun v => by
    obtain ⟨_, ψ, rfl⟩ := v
    rw [hf₀]
    exact hT ψ
  obtain ⟨g, hg, -⟩ := exists_extension_norm_eq (LinearMap.range J) f₁
  refine ⟨g, fun ψ => ?_⟩
  rw [show J ψ = ((⟨J ψ, LinearMap.mem_range_self J ψ⟩ : LinearMap.range J) : B) from rfl, hg]
  exact hf₀ ψ

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem integrable_smul_of_continuous [IsFiniteMeasureOnCompacts μ]
    {B : Type*} [NormedAddCommGroup B]
    [NormedSpace ℝ B] {a : E → ℝ} (ha : Continuous a) (hac : HasCompactSupport a) {W : E → B}
    (hW : Continuous W) : Integrable (fun y => a y • W y) μ :=
  (ha.smul hW).integrable_of_hasCompactSupport (hac.smul_right (f' := W))

/-- The jets of order `≤ N`: bounded families `(Dʲψ(x))_{j ≤ N, x ∈ E}`, in `ℓ^∞`. -/
abbrev JetSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (N : ℕ) :=
  lp (fun p : Σ _ : Fin (N + 1), E =>
    ContinuousMultilinearMap ℝ (fun _ : Fin (p.1 : ℕ) => E) ℝ) (⊤ : ENNReal)

/-- A family of continuous multilinear maps bounded by `C` as a jet. -/
def toJet {N : ℕ} (F : (j : ℕ) → E → ContinuousMultilinearMap ℝ (fun _ : Fin j => E) ℝ)
    (hF : ∃ C, ∀ j ≤ N, ∀ x, ‖F j x‖ ≤ C) : JetSpace E N :=
  ⟨fun p => F p.1 p.2, (memℓp_infty (f := fun p : Σ _ : Fin (N + 1), E => F p.1 p.2) (by
    obtain ⟨C, hC⟩ := hF
    exact ⟨C, by rintro _ ⟨p, rfl⟩; exact hC p.1 (Nat.lt_succ_iff.1 p.1.2) p.2⟩) :
      Memℓp _ (⊤ : ENNReal))⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
@[simp]
theorem toJet_apply {N : ℕ} (F : (j : ℕ) → E → ContinuousMultilinearMap ℝ (fun _ : Fin j => E) ℝ)
    (hF : ∃ C, ∀ j ≤ N, ∀ x, ‖F j x‖ ≤ C) (p : Σ _ : Fin (N + 1), E) :
    toJet F hF p = F p.1 p.2 := rfl

variable {Ω : Opens E}

/-- **A distribution commutes with the integral of the translates of a test function**:
`⟨T, ∫ a(y) h(· − y) dy⟩ = ∫ a(y) ⟨T, h(· − y)⟩ dy`. -/
theorem apply_eq_integral_mul_apply (T : 𝓓'(Ω, ℝ)) {a : E → ℝ} (ha : Continuous a)
    (hac : HasCompactSupport a) {h : E → ℝ} (hh : ContDiff ℝ ∞ h) (hhc : HasCompactSupport h)
    (Ψ : E → 𝓓(Ω, ℝ)) (hΨ : ∀ y ∈ tsupport a, ∀ x, Ψ y x = h (x - y)) (Φ : 𝓓(Ω, ℝ))
    (hΦ : ∀ x, Φ x = ∫ y, a y * h (x - y) ∂μ) :
    Integrable (fun y => a y * T (Ψ y)) μ ∧ T Φ = ∫ y, a y * T (Ψ y) ∂μ := by
  set K := tsupport a
  have hK : IsCompact K := hac.isCompact
  set L := K + tsupport h
  have hL : IsCompact L := hK.add hhc.isCompact
  -- the translates are supported in `L ⊆ Ω`
  have htr : ∀ y, tsupport (fun x => h (x - y)) = (· - y) ⁻¹' tsupport h := fun y =>
    tsupport_comp_eq_preimage h (Homeomorph.subRight y)
  have hLΩ : L ⊆ Ω := by
    rintro z ⟨y, hy, w, hw, rfl⟩
    have h1 : tsupport (Ψ y) = tsupport (fun x => h (x - y)) := by
      congr 1; funext x; exact hΨ y hy x
    refine (Ψ y).tsupport_subset ?_
    rw [h1, htr]
    simpa [add_sub_cancel_right, add_comm] using hw
  have hsuppL : ∀ y ∈ K, Function.support (fun x => h (x - y)) ⊆ L := fun y hy x hx => by
    have hx' : x - y ∈ tsupport h := subset_tsupport _ (by simpa using hx)
    exact ⟨y, hy, x - y, hx', add_sub_cancel y x⟩
  obtain ⟨N, C, hC0, hC⟩ := exists_bound_of_continuous (T : 𝓓(Ω, ℝ) →ₗ[ℝ] ℝ) T.continuous hL hLΩ
  let L' : Compacts E := ⟨L, hL⟩
  have hL' : (L' : Set E) ⊆ Ω := hLΩ
  -- the Banach space of the derivatives of order `≤ N`
  have hψb : ∀ ψ : 𝓓_{L'}(E, ℝ), ∃ C, ∀ j ≤ N, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ C := fun ψ =>
    ⟨∑ j ∈ Finset.range (N + 1), ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ L' j ψ, fun j hj x =>
      (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℝ).trans
        (Finset.single_le_sum (f := fun j => ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ L' j ψ)
          (fun _ _ => apply_nonneg _ _) (Finset.mem_range.2 (Nat.lt_succ_of_le hj)))⟩
  let J : 𝓓_{L'}(E, ℝ) →ₗ[ℝ] JetSpace E N :=
    { toFun := fun ψ => toJet (fun j => iteratedFDeriv ℝ j ψ) (hψb ψ)
      map_add' := fun ψ₁ ψ₂ => by
        ext q : 2
        simp only [toJet_apply, lp.coeFn_add, Pi.add_apply]
        exact iteratedFDeriv_add_apply
          (ψ₁.contDiff.of_le (m := (q.1 : ℕ)) (by exact_mod_cast le_top)).contDiffAt
          (ψ₂.contDiff.of_le (m := (q.1 : ℕ)) (by exact_mod_cast le_top)).contDiffAt
      map_smul' := fun c ψ => by
        ext q : 2
        simp only [toJet_apply, lp.coeFn_smul, Pi.smul_apply, RingHom.id_apply]
        exact iteratedFDeriv_const_smul_apply
          (ψ.contDiff.of_le (m := (q.1 : ℕ)) (by exact_mod_cast le_top)).contDiffAt }
  have hJ : ∀ ψ : 𝓓_{L'}(E, ℝ), ∀ q : Σ _ : Fin (N + 1), E,
      J ψ q = iteratedFDeriv ℝ q.1 ψ q.2 := fun _ _ => rfl
  let T' : 𝓓_{L'}(E, ℝ) →ₗ[ℝ] ℝ :=
    (T : 𝓓(Ω, ℝ) →ₗ[ℝ] ℝ) ∘ₗ (TestFunction.ofSupportedInCLM ℝ hL').toLinearMap
  have hT'J : ∀ ψ, ‖T' ψ‖ ≤ C * ‖J ψ‖ := by
    intro ψ
    refine hC (TestFunction.ofSupportedIn hL' ψ) (fun x hx => ψ.tsupport_subset hx) ‖J ψ‖
      (norm_nonneg _) fun j hj x => ?_
    have h1 : iteratedFDeriv ℝ j (TestFunction.ofSupportedIn hL' ψ) x =
        J ψ ⟨⟨j, Nat.lt_succ_of_le hj⟩, x⟩ := by
      rw [hJ]; rfl
    rw [h1]
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero (J ψ) _
  -- `T` factors through `J`, and extends by Hahn–Banach
  obtain ⟨g, hgJ⟩ := exists_continuousLinearMap_comp_eq (B := JetSpace E N) J T' C hT'J
  -- the translates in `JetSpace E N`
  have hbd : ∀ j : ℕ, ∃ M, ∀ z, ‖iteratedFDeriv ℝ j h z‖ ≤ M := fun j =>
    (hh.continuous_iteratedFDeriv (m := j) (by exact_mod_cast le_top)).bounded_above_of_compact_support
      (hhc.iteratedFDeriv j)
  have hhb : ∃ C, ∀ j ≤ N, ∀ z, ‖iteratedFDeriv ℝ j h z‖ ≤ C := by
    choose M hM using hbd
    exact ⟨∑ j ∈ Finset.range (N + 1), |M j|, fun j hj z => (hM j z).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun j => |M j|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hj))))⟩
  let W : E → JetSpace E N := fun y => toJet (fun j z => iteratedFDeriv ℝ j h (z - y))
    (by obtain ⟨C, hC⟩ := hhb; exact ⟨C, fun j hj z => hC j hj _⟩)
  have hW : ∀ y (q : Σ _ : Fin (N + 1), E), W y q = iteratedFDeriv ℝ q.1 h (q.2 - y) :=
    fun _ _ => rfl
  have hWc : Continuous W := by
    have huc : UniformContinuous (fun z (j : Fin (N + 1)) => iteratedFDeriv ℝ j h z) :=
      uniformContinuous_pi.2 fun j => (hhc.iteratedFDeriv j).uniformContinuous_of_continuous
        (hh.continuous_iteratedFDeriv (m := j) (by exact_mod_cast le_top))
    refine Metric.continuous_iff.2 fun y ε hε => ?_
    obtain ⟨δ, hδ, hδε⟩ := Metric.uniformContinuous_iff.1 huc (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun y' hy' => ?_⟩
    rw [dist_eq_norm]
    refine lt_of_le_of_lt (lp.norm_le_of_forall_le (half_pos hε).le fun q => ?_) (half_lt_self hε)
    rw [lp.coeFn_sub, Pi.sub_apply, hW, hW, ← dist_eq_norm]
    refine ((dist_le_pi_dist _ _ q.1).trans (hδε ?_).le)
    rw [dist_eq_norm, sub_sub_sub_cancel_left, ← dist_eq_norm, dist_comm]
    exact hy'
  let V : E → JetSpace E N := fun y => a y • W y
  have hVi : Integrable V μ := integrable_smul_of_continuous (B := JetSpace E N) ha hac hWc
  -- `Φ` in `𝓓_L`
  have hΦsupp : Function.support Φ ⊆ L := by
    intro x hx
    by_contra hxL
    refine hx ?_
    rw [hΦ]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ K
    · have : h (x - y) = 0 := image_eq_zero_of_notMem_tsupport fun hxy =>
        hxL ⟨y, hy, x - y, hxy, add_sub_cancel y x⟩
      simp [this]
    · simp [image_eq_zero_of_notMem_tsupport hy]
  let Φ' : 𝓓_{L'}(E, ℝ) := ContDiffMapSupportedIn.of_support_subset Φ.contDiff hΦsupp
  have hΦ' : T Φ = T' Φ' := by
    show T Φ = T (TestFunction.ofSupportedIn hL' Φ')
    congr 1
  -- `∫ V = J Φ`
  have hconv := iteratedFDeriv_integral_mul_sub (μ := μ) (ha.locallyIntegrable) hh hhc
  have hΦfun : (Φ : E → ℝ) = fun x => ∫ y, a y * h (x - y) ∂μ := funext hΦ
  have hint : ∫ y, V y ∂μ = J Φ' := by
    ext q : 2
    have h1 : (∫ y, V y ∂μ) q = ∫ y, V y q ∂μ := by
      exact ((lp.evalCLM ℝ _ (⊤ : ENNReal) q).integral_comp_comm hVi).symm
    rw [h1, hJ]
    show _ = iteratedFDeriv ℝ q.1 (Φ : E → ℝ) q.2
    rw [hΦfun, congrFun (hconv q.1) q.2]
    rfl
  have hpt : ∀ y, g (V y) = a y * T (Ψ y) := by
    intro y
    simp only [V, map_smul, smul_eq_mul]
    by_cases hy : y ∈ K
    · congr 1
      let ψy : 𝓓_{L'}(E, ℝ) := ContDiffMapSupportedIn.of_support_subset
        (hh.comp (contDiff_id.sub contDiff_const)) (hsuppL y hy)
      have hWy : W y = J ψy := by
        ext q : 2
        rw [hW, hJ]
        show _ = iteratedFDeriv ℝ q.1 (fun x => h (x - y)) q.2
        rw [iteratedFDeriv_comp_sub]
      rw [hWy, hgJ]
      show T (TestFunction.ofSupportedIn hL' ψy) = T (Ψ y)
      congr 1
      ext x
      exact (hΨ y hy x).symm
    · simp [image_eq_zero_of_notMem_tsupport hy]
  refine ⟨(g.integrable_comp hVi).congr (Eventually.of_forall hpt), ?_⟩
  rw [hΦ', ← hgJ, ← hint, ← ContinuousLinearMap.integral_comp_comm _ hVi]
  exact integral_congr_ae (Eventually.of_forall hpt)

end ClassicalAnalysis

/-! ## The shrunken open set and the reflected test functions -/

namespace ClassicalAnalysis

section Shrink

variable {E : Type*} [NormedAddCommGroup E]

/-- **`Ω_ε = {x ∈ Ω : d(x, ∁Ω) > ε}`** [BP82, 3.2, p. 226], as the points with a ball of radius
greater than `ε` in `Ω`. -/
def shrinkOpens (Ω : Opens E) (ε : ℝ) : Opens E where
  carrier := {y | ∃ δ > ε, ball y δ ⊆ Ω}
  is_open' := by
    rw [Metric.isOpen_iff]
    rintro y ⟨δ, hδ, hball⟩
    refine ⟨(δ - ε) / 2, by linarith, fun z hz => ⟨(δ + ε) / 2, by linarith, ?_⟩⟩
    refine (ball_subset_ball' ?_).trans hball
    rw [mem_ball] at hz
    linarith

theorem mem_shrinkOpens {Ω : Opens E} {ε : ℝ} {y : E} :
    y ∈ shrinkOpens Ω ε ↔ ∃ δ > ε, ball y δ ⊆ Ω := Iff.rfl

theorem closedBall_subset_of_mem_shrinkOpens {Ω : Opens E} {ε : ℝ} {y : E}
    (hy : y ∈ shrinkOpens Ω ε) : closedBall y ε ⊆ Ω := by
  obtain ⟨δ, hδ, hball⟩ := hy
  exact (closedBall_subset_ball hδ).trans hball

theorem shrinkOpens_subset {Ω : Opens E} {ε : ℝ} (hε : 0 ≤ ε) :
    (shrinkOpens Ω ε : Set E) ⊆ Ω := fun _ hy =>
  closedBall_subset_of_mem_shrinkOpens hy (mem_closedBall_self hε)

theorem shrinkOpens_anti {Ω : Opens E} {ε ε' : ℝ} (h : ε ≤ ε') :
    (shrinkOpens Ω ε' : Set E) ⊆ shrinkOpens Ω ε := fun _ ⟨δ, hδ, hball⟩ =>
  ⟨δ, h.trans_lt hδ, hball⟩

/-- A point within `ε` of `Ω_ε` lies in `Ω`. -/
theorem sub_mem_of_mem_shrinkOpens {Ω : Opens E} {ε : ℝ} {y z : E} (hy : y ∈ shrinkOpens Ω ε)
    (hz : ‖z‖ ≤ ε) : y - z ∈ Ω :=
  closedBall_subset_of_mem_shrinkOpens hy (by simpa [dist_eq_norm] using hz)

/-- **A compact subset of `Ω` lies in some `Ω_{1/(N+1)}`.** -/
theorem exists_subset_shrinkOpens {Ω : Opens E} {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ N : ℕ, K ⊆ shrinkOpens Ω (1 / (N + 1)) := by
  have hcover : K ⊆ ⋃ N : ℕ, (shrinkOpens Ω (1 / (N + 1)) : Set E) := by
    intro y hy
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 Ω.isOpen y (hKΩ hy)
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr
    exact mem_iUnion.2 ⟨N, r, hN, hball⟩
  exact hK.elim_directed_cover _ (fun N => (shrinkOpens Ω _).isOpen) hcover
    (Monotone.directed_le fun N M h => shrinkOpens_anti (one_div_le_one_div_of_le
      (by positivity) (by exact_mod_cast Nat.add_le_add_right h 1)))

/-- `N(y)`, the least `N` with `y ∈ Ω_{1/(N+1)}` (`0` off `Ω`). -/
def shrinkIndex (Ω : Opens E) (y : E) : ℕ := by
  classical
  exact if h : ∃ N : ℕ, y ∈ shrinkOpens Ω (1 / (N + 1)) then Nat.find h else 0

theorem exists_mem_shrinkOpens {Ω : Opens E} {y : E} (hy : y ∈ Ω) :
    ∃ N : ℕ, y ∈ shrinkOpens Ω (1 / (N + 1)) := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 Ω.isOpen y hy
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr
  exact ⟨N, r, hN, hball⟩

theorem mem_shrinkOpens_shrinkIndex {Ω : Opens E} {y : E} (hy : y ∈ Ω) :
    y ∈ shrinkOpens Ω (1 / (shrinkIndex Ω y + 1)) := by
  classical
  have h := exists_mem_shrinkOpens hy
  unfold shrinkIndex
  split_ifs
  exact Nat.find_spec h

theorem shrinkIndex_le {Ω : Opens E} {y : E} {M : ℕ} (hy : y ∈ shrinkOpens Ω (1 / (M + 1))) :
    shrinkIndex Ω y ≤ M := by
  classical
  have h : ∃ N : ℕ, y ∈ shrinkOpens Ω (1 / (N + 1)) := ⟨M, hy⟩
  unfold shrinkIndex
  split_ifs
  exact Nat.find_min' h hy

/-- `Ω_ε` has its closure inside `Ω`. -/
theorem closure_shrinkOpens_subset {Ω : Opens E} {ε : ℝ} (hε : 0 < ε) :
    closure (shrinkOpens Ω ε : Set E) ⊆ Ω := by
  intro y hy
  obtain ⟨y', hy', hyy'⟩ := Metric.mem_closure_iff.1 hy (ε / 2) (half_pos hε)
  obtain ⟨δ, hδ, hball⟩ := mem_shrinkOpens.1 hy'
  exact hball (by rw [mem_ball]; linarith)

variable [NormedSpace ℝ E]

/-- **`x ↦ h(y − x)` as a test function on `Ω`**, when `y − supp h ⊆ Ω`; `0` otherwise. -/
def reflectTest (Ω : Opens E) {h : E → ℝ} (hh : ContDiff ℝ ∞ h) (hhc : HasCompactSupport h)
    (y : E) : 𝓓(Ω, ℝ) := by
  classical
  exact if hy : ∀ x, y - x ∈ tsupport h → x ∈ Ω then
    ⟨fun x => h (y - x), hh.comp (contDiff_const.sub contDiff_id),
      hhc.comp_homeomorph (Homeomorph.subLeft y), fun x hx =>
        hy x (tsupport_comp_subset_preimage h (continuous_const.sub continuous_id) hx)⟩
  else 0

theorem reflectTest_apply (Ω : Opens E) {h : E → ℝ} (hh : ContDiff ℝ ∞ h)
    (hhc : HasCompactSupport h) {y : E} (hy : ∀ x, y - x ∈ tsupport h → x ∈ Ω) (x : E) :
    reflectTest Ω hh hhc y x = h (y - x) := by
  rw [reflectTest]
  split_ifs
  rfl

/-- A test function on `Ω` supported in `Ω'` as one on `Ω'`. -/
def testRestrict {Ω Ω' : Opens E} (φ : 𝓓(Ω, ℝ)) (h : tsupport φ ⊆ Ω') : 𝓓(Ω', ℝ) :=
  ⟨φ, φ.contDiff, φ.hasCompactSupport, h⟩

@[simp]
theorem testRestrict_apply {Ω Ω' : Opens E} (φ : 𝓓(Ω, ℝ)) (h : tsupport φ ⊆ Ω') (x : E) :
    testRestrict φ h x = φ x := rfl

variable [FiniteDimensional ℝ E]

/-- **`x ↦ ⟨S, φ(· + x)⟩` as a test function on `Ω`**, for `S` with compact support and
`supp φ − supp S ⊆ Ω`. -/
def translateTestOn {Ω : Opens E} (S : 𝓓'((⊤ : Opens E), ℝ))
    (hS : IsCompact (Distribution.dsupport S)) (φ : 𝓓((⊤ : Opens E), ℝ))
    (hΩ : tsupport φ - Distribution.dsupport S ⊆ Ω) : 𝓓(Ω, ℝ) :=
  have h : tsupport (translateApply (S : 𝓓((⊤ : Opens E), ℝ) →ₗ[ℝ] ℝ) φ) ⊆
      tsupport φ - Distribution.dsupport S :=
    closure_minimal (support_translateApply_subset (S : 𝓓((⊤ : Opens E), ℝ) →ₗ[ℝ] ℝ) φ)
      (isCompact_sub φ.hasCompactSupport hS).isClosed
  ⟨translateApply (S : 𝓓((⊤ : Opens E), ℝ) →ₗ[ℝ] ℝ) φ, contDiff_translateApply _ S.continuous φ,
    (isCompact_sub φ.hasCompactSupport hS).of_isClosed_subset (isClosed_tsupport _) h, h.trans hΩ⟩

@[simp]
theorem translateTestOn_apply {Ω : Opens E} (S : 𝓓'((⊤ : Opens E), ℝ))
    (hS : IsCompact (Distribution.dsupport S)) (φ : 𝓓((⊤ : Opens E), ℝ))
    (hΩ : tsupport φ - Distribution.dsupport S ⊆ Ω) (x : E) :
    translateTestOn S hS φ hΩ x = S (testTranslate x φ) := rfl

end Shrink

/-! ## Mollified test functions -/

section Mollify

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace F] {μ : Measure E} [μ.IsAddHaarMeasure]

omit [CompleteSpace F] in
/-- **`∂ᵥ(ρ ⋆ g) = ρ ⋆ ∂ᵥg`** for `g` of class `C¹` with compact support. -/
theorem fderiv_convolution_apply {ρ : E → ℝ} (hρ : LocallyIntegrable ρ μ) {g : E → F}
    (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) (x v : E) :
    fderiv ℝ (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g) x v =
      (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] fun y => fderiv ℝ g y v) x := by
  have hi : Integrable (fun t => ((ContinuousLinearMap.lsmul ℝ ℝ).precompR E (ρ t))
      (fderiv ℝ g (x - t))) μ :=
    HasCompactSupport.convolutionExists_right _ (hgc.fderiv ℝ) hρ
      (hg.continuous_fderiv one_ne_zero) x
  rw [(hgc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hρ hg x).fderiv,
    convolution_def, convolution_def, ContinuousLinearMap.integral_apply hi]
  rfl

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- A continuous linear map commutes with the convolution. -/
theorem map_convolution {ρ : E → ℝ} {g : E → F} {F' : Type*} [NormedAddCommGroup F']
    [NormedSpace ℝ F'] [CompleteSpace F'] (T : F →L[ℝ] F') {x : E}
    (h : ConvolutionExistsAt ρ g x (ContinuousLinearMap.lsmul ℝ ℝ) μ) :
    T ((ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g) x) =
      (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] fun y => T (g y)) x := by
  rw [convolution_def, convolution_def, ← T.integral_comp_comm h]
  simp

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [CompleteSpace F]
  [μ.IsAddHaarMeasure] in
/-- The convolution of a finite sum. -/
theorem convolution_finsetSum {ι : Type*} (s : Finset ι) {ρ : E → ℝ} {g : ι → E → F} {x : E}
    (h : ∀ i ∈ s, ConvolutionExistsAt ρ (g i) x (ContinuousLinearMap.lsmul ℝ ℝ) μ) :
    (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] fun y => ∑ i ∈ s, g i y) x =
      ∑ i ∈ s, (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g i) x := by
  simp only [convolution_def, map_sum]
  exact integral_finsetSum s h

/-- **Mollified test functions converge in the pairing**: for `a` continuous with compact support,
`b` integrable on a set `K` containing the `δ`-neighbourhood of `supp a`, and bumps `ρⱼ` of radii
at most `δ` tending to `0`, `∫ B(ρⱼ ⋆ a, b) → ∫ B(a, b)`. -/
theorem tendsto_integral_convolution_bilin {F' G' : Type*} [NormedAddCommGroup F']
    [NormedSpace ℝ F'] [NormedAddCommGroup G'] [NormedSpace ℝ G'] {a : E → F}
    (ha : Continuous a) (hac : HasCompactSupport a) {b : E → F'} {K : Set E}
    (hK : MeasurableSet K) (hb : IntegrableOn b K μ) {δ : ℝ}
    (hKa : Metric.cthickening δ (tsupport a) ⊆ K) (B : F →L[ℝ] F' →L[ℝ] G')
    (ρ : ℕ → ContDiffBump (0 : E)) (hρ : Tendsto (fun j => (ρ j).rOut) atTop (𝓝 0))
    (hρδ : ∀ j, (ρ j).rOut ≤ δ) :
    Tendsto (fun j => ∫ x, B (((ρ j).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] a) x) (b x) ∂μ)
      atTop (𝓝 (∫ x, B (a x) (b x) ∂μ)) := by
  set c := fun j => (ρ j).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] a
  set bK := K.indicator b
  have hbK : Integrable bK μ := (integrable_indicator_iff hK).2 hb
  have hsupp : ∀ j x, x ∉ K → c j x = 0 := by
    intro j x hx
    by_contra hne
    obtain ⟨t, ht, y, hy, rfl⟩ := support_convolution_subset _ hne
    rw [(ρ j).support_normed_eq, mem_ball_zero_iff] at ht
    refine hx (hKa (Metric.mem_cthickening_of_dist_le _ y δ _ (subset_tsupport _ hy) ?_))
    rw [dist_eq_norm, add_sub_cancel_right]
    exact ht.le.trans (hρδ j)
  have hasupp : ∀ x, x ∉ K → a x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport
    fun h => hx (hKa (Metric.self_subset_cthickening _ h))
  have hK1 : ∀ j, ∫ x, B (c j x) (b x) ∂μ = ∫ x, B (c j x) (bK x) ∂μ := fun j =>
    integral_congr_ae (.of_forall fun x => by
      by_cases hx : x ∈ K
      · simp [bK, Set.indicator_of_mem hx]
      · simp [hsupp j x hx])
  have hK2 : ∫ x, B (a x) (b x) ∂μ = ∫ x, B (a x) (bK x) ∂μ :=
    integral_congr_ae (.of_forall fun x => by
      by_cases hx : x ∈ K
      · simp [bK, Set.indicator_of_mem hx]
      · simp [hasupp x hx])
  show Tendsto (fun j => ∫ x, B (c j x) (b x) ∂μ) atTop _
  simp_rw [hK1, hK2]
  obtain ⟨C, hC⟩ := ha.bounded_above_of_compact_support hac
  have hcb : ∀ j x, ‖c j x‖ ≤ 3 * C := by
    intro j x
    have hd := (ρ j).dist_normed_convolution_le (μ := μ) (x₀ := x) (ε := 2 * C)
      ha.aestronglyMeasurable fun y _ => (dist_le_norm_add_norm _ _).trans (by
        linarith [hC y, hC x])
    rw [dist_eq_norm] at hd
    calc ‖c j x‖ = ‖(c j x - a x) + a x‖ := by rw [sub_add_cancel]
      _ ≤ ‖c j x - a x‖ + ‖a x‖ := norm_add_le _ _
      _ ≤ 2 * C + C := add_le_add hd (hC x)
      _ = 3 * C := by ring
  refine tendsto_integral_of_dominated_convergence (fun x => ‖B‖ * (3 * C) * ‖bK x‖) (fun j => ?_)
    (hbK.norm.const_mul _) (fun j => .of_forall fun x => ?_) (.of_forall fun x => ?_)
  · exact B.aestronglyMeasurable_comp₂
      (((ρ j).hasCompactSupport_normed.continuous_convolution_left _ (ρ j).continuous_normed
        ha.locallyIntegrable).aestronglyMeasurable) hbK.aestronglyMeasurable
  · calc ‖B (c j x) (bK x)‖ ≤ ‖B‖ * ‖c j x‖ * ‖bK x‖ := B.le_opNorm₂ _ _
      _ ≤ ‖B‖ * (3 * C) * ‖bK x‖ := by gcongr; exact hcb j x
  · exact ((B.continuous₂.tendsto _).comp ((ContDiffBump.convolution_tendsto_right_of_continuous
      hρ ha x).prodMk_nhds tendsto_const_nhds))

end Mollify

end ClassicalAnalysis
