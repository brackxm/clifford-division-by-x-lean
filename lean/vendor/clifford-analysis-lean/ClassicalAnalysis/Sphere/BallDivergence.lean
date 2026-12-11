/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Sphere.Polar
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# The divergence theorem on balls

For `F : ℝⁿ → L(ℝⁿ, V)` of class `C¹` on an open set containing the closed ball of centre `c` and
radius `R`, `div F = ∑ᵢ ∂ᵢF eᵢ` (`ballDiv`),

`∫_{|x − c|<R} div F dx = R^{n−1} ∫_{S^{n−1}} F(c + Rω) ω dσ(ω)`

(`integral_ball_ballDiv`, `integral_ball_ballDiv_center`), and on annuli
`∫_{R₁<|x − c|<R₂} div F = R₂^{n−1} ∫ F(c + R₂ω) ω dσ − R₁^{n−1} ∫ F(c + R₁ω) ω dσ`
(`integral_annulus_ballDiv`, `integral_annulus_ballDiv_center`). mathlib's divergence theorem is for boxes;
no Stokes theorem on manifolds with boundary is used. The proof compares derivatives in the radius:

* the flux `J(r) = r^{n−1} ∫ F(rω) ω dσ` (`sphereFlux`) has derivative `r^{n−1} ∫ div F(rω) dσ`
  (`hasDerivAt_sphereFlux`), because `|x|² div F = ∑ᵢⱼ Dhᵢⱼ(x)(xⱼ eᵢ − xᵢ eⱼ) + (n − 1) F(x) x + DF(x)(x)(x)`
  with `hᵢⱼ(y) = yⱼ F(y) eᵢ` (`sq_norm_smul_ballDiv`), and the angular terms integrate to zero over
  every sphere (`integral_fderiv_angularField_eq_zero`): `σ` is invariant under the rotations in the
  coordinate planes (`planeRotationIsometry`), and differentiating that invariance at the identity gives it;
* the volume integral `∫_{|x|<r} div F` is `∫₀^r s^{n−1} ∫ div F(sω) dσ ds` by polar coordinates
  (`integral_eq_integral_Ioi_sphere`);

and both vanish at `r = 0` (`sphereFlux_zero`; for `n = 1` by the symmetry `ω ↦ −ω`).

On a ball with a hole, `∫_{B(c, R) ∖ B(z₀, ε)} div F = R^{N−1} ∫ F(c + Rω) ω dσ − ε^{N−1} ∫ F(z₀ +
εω) ω dσ` for `F` of class `C¹` off `z₀` (`integral_ball_sdiff_ball_ballDiv`, from
`CliffordAnalysis/FunctionTheory/CK/CKBochnerMartinelliFormula.lean`, 2026-12-02).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric MeasureTheory

namespace ClassicalAnalysis

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-! ## Planar rotations -/

/-- The rotation by `t` in the coordinate plane `(i, j)`, `x ↦ x + a eᵢ + b eⱼ` with
`xᵢ + a = cos t xᵢ − sin t xⱼ`, `xⱼ + b = sin t xᵢ + cos t xⱼ`. -/
def planeRotationLinear (i j : Fin n) (t : ℝ) : 𝔼 →ₗ[ℝ] 𝔼 where
  toFun x := x + ((Real.cos t - 1) * x i - Real.sin t * x j) • EuclideanSpace.single i 1 +
    (Real.sin t * x i + (Real.cos t - 1) * x j) • EuclideanSpace.single j 1
  map_add' x y := by simp only [PiLp.add_apply]; module
  map_smul' c x := by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; module

theorem planeRotationLinear_apply (i j : Fin n) (t : ℝ) (x : 𝔼) :
    planeRotationLinear i j t x = x + ((Real.cos t - 1) * x i - Real.sin t * x j) •
      EuclideanSpace.single i 1 + (Real.sin t * x i + (Real.cos t - 1) * x j) •
        EuclideanSpace.single j 1 := rfl

theorem norm_planeRotationLinear {i j : Fin n} (hij : i ≠ j) (t : ℝ) (x : 𝔼) :
    ‖planeRotationLinear i j t x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, planeRotationLinear_apply]
  have hii : inner ℝ (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ)) = 1 := by
    simp
  have hjj : inner ℝ (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) = 1 := by
    simp
  have hij' : inner ℝ (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) = 0 := by
    simp [EuclideanSpace.inner_single_left, hij.symm]
  have hji' : inner ℝ (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ)) = 0 := by
    simp [EuclideanSpace.inner_single_left, hij]
  have hxi : inner ℝ x (EuclideanSpace.single i (1 : ℝ)) = x i := by
    simp [EuclideanSpace.inner_single_right]
  have hxj : inner ℝ x (EuclideanSpace.single j (1 : ℝ)) = x j := by
    simp [EuclideanSpace.inner_single_right]
  have hix : inner ℝ (EuclideanSpace.single i (1 : ℝ)) x = x i := by
    simp [EuclideanSpace.inner_single_left]
  have hjx : inner ℝ (EuclideanSpace.single j (1 : ℝ)) x = x j := by
    simp [EuclideanSpace.inner_single_left]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hii, hjj,
    hij', hji', hxi, hxj, hix, hjx]
  linear_combination (x i ^ 2 + x j ^ 2) * Real.sin_sq_add_cos_sq t

/-- The planar rotation as a linear isometry equivalence. -/
def planeRotationIsometry {i j : Fin n} (hij : i ≠ j) (t : ℝ) : 𝔼 ≃ₗᵢ[ℝ] 𝔼 :=
  LinearIsometry.toLinearIsometryEquiv
    { toLinearMap := planeRotationLinear i j t, norm_map' := norm_planeRotationLinear hij t } rfl

theorem planeRotation_apply {i j : Fin n} (hij : i ≠ j) (t : ℝ) (x : 𝔼) :
    planeRotationIsometry hij t x = planeRotationLinear i j t x := rfl

/-- The generator of the rotations in the plane `(i, j)`: `x ↦ xᵢ eⱼ − xⱼ eᵢ`. -/
def angularField (i j : Fin n) (x : 𝔼) : 𝔼 :=
  x i • EuclideanSpace.single j 1 - x j • EuclideanSpace.single i 1

/-- The derivative in `t` of the planar rotation. -/
def planeRotationDeriv (i j : Fin n) (t : ℝ) (x : 𝔼) : 𝔼 :=
  (-Real.sin t * x i - Real.cos t * x j) • EuclideanSpace.single i 1 +
    (Real.cos t * x i - Real.sin t * x j) • EuclideanSpace.single j 1

theorem hasDerivAt_planeRotationLinear (i j : Fin n) (t : ℝ) (x : 𝔼) :
    HasDerivAt (fun t => planeRotationLinear i j t x) (planeRotationDeriv i j t x) t := by
  simp only [planeRotationLinear_apply, planeRotationDeriv]
  have hc := Real.hasDerivAt_cos t
  have hs := Real.hasDerivAt_sin t
  have h1 : HasDerivAt (fun t => (Real.cos t - 1) * x i - Real.sin t * x j)
      (-Real.sin t * x i - Real.cos t * x j) t := by
    have := ((hc.sub_const 1).mul_const (x i)).sub (hs.mul_const (x j))
    exact this
  have h2 : HasDerivAt (fun t => Real.sin t * x i + (Real.cos t - 1) * x j)
      (Real.cos t * x i - Real.sin t * x j) t := by
    have := (hs.mul_const (x i)).add ((hc.sub_const 1).mul_const (x j))
    exact this.congr_deriv (by ring)
  have := ((h1.smul_const (EuclideanSpace.single i (1 : ℝ))).add
    (h2.smul_const (EuclideanSpace.single j (1 : ℝ)))).const_add x
  convert this using 1
  funext s
  simp only [Pi.add_apply, add_assoc]

/-! ## Differentiation under the sphere integral -/

/-- **Differentiation under `∫_{S^{n−1}}`** for a kernel differentiable in `t` near `t₀` with
derivative jointly continuous on `[t₀ − δ, t₀ + δ] × S^{n−1}`. -/
theorem hasDerivAt_sphereIntegral {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {K K' : ℝ → unitSphere n → V} {t₀ δ : ℝ} (hδ : 0 < δ)
    (hK : ∀ t ∈ ball t₀ δ, Continuous (K t))
    (hK' : ContinuousOn (fun p : ℝ × unitSphere n => K' p.1 p.2) (closedBall t₀ δ ×ˢ univ))
    (hd : ∀ t ∈ ball t₀ δ, ∀ ω, HasDerivAt (fun t => K t ω) (K' t ω) t) :
    HasDerivAt (fun t => ∫ ω, K t ω ∂sphereMeasure n) (∫ ω, K' t₀ ω ∂sphereMeasure n) t₀ := by
  obtain ⟨C, hC⟩ := ((isCompact_closedBall t₀ δ).prod isCompact_univ).exists_bound_of_continuousOn hK'
  have hK't₀ : Continuous (K' t₀) :=
    hK'.comp_continuous (continuous_const.prodMk continuous_id)
      fun _ => ⟨mem_closedBall_self hδ.le, trivial⟩
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := sphereMeasure n) (bound := fun _ => C)
    (ball_mem_nhds t₀ hδ) ?_ (integrable_sphereMeasure_of_continuous (hK t₀ (mem_ball_self hδ)))
    hK't₀.aestronglyMeasurable ?_ (integrable_const C) ?_).2
  · filter_upwards [ball_mem_nhds t₀ hδ] with t ht using (hK t ht).aestronglyMeasurable
  · exact Eventually.of_forall fun ω t ht => hC (t, ω) ⟨ball_subset_closedBall ht, trivial⟩
  · exact Eventually.of_forall fun ω t ht => hd t ht ω

/-- **Continuity of `t ↦ ∫_{S^{n−1}} K(t, ω) dσ`** on an open set of parameters where `K` is jointly
continuous. -/
theorem continuousOn_sphereIntegral {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {K : ℝ → unitSphere n → V} {s : Set ℝ} (hs : IsOpen s)
    (hK : ContinuousOn (fun p : ℝ × unitSphere n => K p.1 p.2) (s ×ˢ univ)) :
    ContinuousOn (fun t => ∫ ω, K t ω ∂sphereMeasure n) s := by
  intro t₀ ht₀
  obtain ⟨ε, hε, hεs⟩ := Metric.isOpen_iff.1 hs t₀ ht₀
  have hsub : closedBall t₀ (ε / 2) ×ˢ (univ : Set (unitSphere n)) ⊆ s ×ˢ univ :=
    prod_mono ((closedBall_subset_ball (by linarith)).trans hεs) subset_rfl
  obtain ⟨C, hC⟩ := ((isCompact_closedBall t₀ (ε / 2)).prod isCompact_univ).exists_bound_of_continuousOn
    (hK.mono hsub)
  have hopen : IsOpen (s ×ˢ (univ : Set (unitSphere n))) := hs.prod isOpen_univ
  have hKt : ∀ t ∈ s, Continuous (K t) := fun t ht =>
    hK.comp_continuous (continuous_const.prodMk continuous_id) fun _ => ⟨ht, trivial⟩
  have hball : ball t₀ (ε / 2) ∈ 𝓝 t₀ := ball_mem_nhds t₀ (by linarith)
  refine (continuousAt_of_dominated (bound := fun _ => C) ?_ ?_ (integrable_const C) ?_).continuousWithinAt
  · filter_upwards [hball] with t ht
    exact (hKt t (hεs (ball_subset_ball (by linarith) ht))).aestronglyMeasurable
  · filter_upwards [hball] with t ht
    exact Eventually.of_forall fun ω => hC (t, ω) ⟨ball_subset_closedBall ht, trivial⟩
  · refine Eventually.of_forall fun ω => ?_
    have := (hK.continuousAt (hopen.mem_nhds ⟨ht₀, trivial⟩)).comp
      (f := fun t : ℝ => (t, ω)) (continuous_id.prodMk continuous_const).continuousAt
    exact this

/-! ## Angular derivatives integrate to zero -/

theorem continuous_planeRotationLinear (i j : Fin n) :
    Continuous fun p : ℝ × 𝔼 => planeRotationLinear i j p.1 p.2 := by
  simp only [planeRotationLinear_apply]
  fun_prop

theorem planeRotationLinear_zero (i j : Fin n) (x : 𝔼) : planeRotationLinear i j 0 x = x := by
  simp [planeRotationLinear_apply]

/-- **Angular derivatives integrate to zero over spheres**: for `h` of class `C¹` near the sphere
of radius `r`, `∫_{S^{n−1}} Dh(rω)(xᵢ eⱼ − xⱼ eᵢ)|_{x = rω} dσ(ω) = 0`, by the rotation invariance of
`σ` differentiated along the rotations in the plane `(i, j)`. -/
theorem integral_fderiv_angularField_eq_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {h : 𝔼 → V} {U : Set 𝔼} (hU : IsOpen U) (hh : ContDiffOn ℝ 1 h U) {r : ℝ}
    (hS : ∀ ω : unitSphere n, r • (ω : 𝔼) ∈ U) {i j : Fin n} (hij : i ≠ j) :
    ∫ ω, fderiv ℝ h (r • (ω : 𝔼)) (angularField i j (r • (ω : 𝔼))) ∂sphereMeasure n = 0 := by
  have hRS : ∀ t (ω : unitSphere n), planeRotationLinear i j t (r • (ω : 𝔼)) ∈ U := fun t ω => by
    have := hS (linearIsometrySphereHomeomorph (planeRotationIsometry hij t) ω)
    rwa [coe_linearIsometrySphereHomeomorph, planeRotation_apply, ← map_smul] at this
  have hdiff : ∀ x ∈ U, DifferentiableAt ℝ h x := fun x hx =>
    (hh.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
  have hDc : ContinuousOn (fderiv ℝ h) U := hh.continuousOn_fderiv_of_isOpen hU le_rfl
  -- the rotated integrals are constant
  have hconst : (fun t => ∫ ω, h (planeRotationLinear i j t (r • (ω : 𝔼))) ∂sphereMeasure n) =
      fun _ => ∫ ω, h (r • (ω : 𝔼)) ∂sphereMeasure n := by
    funext t
    have := integral_comp_linearIsometrySphereHomeomorph (planeRotationIsometry hij t)
      (fun ω : unitSphere n => h (r • (ω : 𝔼)))
    simp only [coe_linearIsometrySphereHomeomorph, planeRotation_apply] at this
    simpa only [map_smul] using this
  have hd := hasDerivAt_sphereIntegral (n := n) (K := fun t ω => h (planeRotationLinear i j t (r • (ω : 𝔼))))
    (K' := fun t ω => fderiv ℝ h (planeRotationLinear i j t (r • (ω : 𝔼))) (planeRotationDeriv i j t (r • (ω : 𝔼)))) (t₀ := 0) one_pos
    (fun t _ => ?_) ?_ (fun t _ ω => ?_)
  · rw [hconst] at hd
    have h0 := hd.unique (hasDerivAt_const (0 : ℝ) _)
    simpa [planeRotationDeriv, planeRotationLinear_zero, angularField, sub_eq_add_neg, add_comm] using h0
  · have hc : Continuous fun ω : unitSphere n => planeRotationLinear i j t (r • (ω : 𝔼)) :=
      (continuous_planeRotationLinear i j).comp (f := fun ω : unitSphere n => (t, r • (ω : 𝔼)))
        (by fun_prop)
    exact hh.continuousOn.comp_continuous hc (hRS t)
  · have hc : Continuous fun p : ℝ × unitSphere n => planeRotationLinear i j p.1 (r • (p.2 : 𝔼)) :=
      (continuous_planeRotationLinear i j).comp
        (f := fun p : ℝ × unitSphere n => (p.1, r • (p.2 : 𝔼))) (by fun_prop)
    have hc' : Continuous fun p : ℝ × unitSphere n => planeRotationDeriv i j p.1 (r • (p.2 : 𝔼)) := by
      simp only [planeRotationDeriv]
      fun_prop
    refine ContinuousOn.clm_apply ?_ hc'.continuousOn
    exact hDc.comp_continuous hc (fun p => hRS p.1 p.2) |>.continuousOn
  · exact (hdiff _ (hRS t ω)).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_planeRotationLinear i j t (r • (ω : 𝔼)))

/-! ## The divergence in polar form -/

section Divergence

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The divergence `∑ᵢ ∂ᵢ F(x) eᵢ` of `F : ℝⁿ → L(ℝⁿ, V)`. -/
def ballDiv (F : 𝔼 → 𝔼 →L[ℝ] V) (x : 𝔼) : V :=
  ∑ i, fderiv ℝ F x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)

theorem eq_sum_single (x : 𝔼) : x = ∑ i, x i • EuclideanSpace.single i (1 : ℝ) := by
  ext k
  simp [Pi.single_apply]

theorem angularField_apply (i j : Fin n) (x : 𝔼) (k : Fin n) :
    angularField i j x k = x i * (if k = j then 1 else 0) - x j * (if k = i then 1 else 0) := by
  simp [angularField]

theorem fderiv_coord_smul_apply {F : 𝔼 → 𝔼 →L[ℝ] V} {x : 𝔼} (hF : DifferentiableAt ℝ F x)
    (i j : Fin n) (v : 𝔼) :
    fderiv ℝ (fun y : 𝔼 => y j • F y (EuclideanSpace.single i 1)) x v =
      v j • F x (EuclideanSpace.single i 1) + x j • fderiv ℝ F x v (EuclideanSpace.single i 1) := by
  have hc : HasFDerivAt (fun y : 𝔼 => y j) (EuclideanSpace.proj j : 𝔼 →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj j : 𝔼 →L[ℝ] ℝ).hasFDerivAt
  have hf := hF.hasFDerivAt.clm_apply (hasFDerivAt_const (EuclideanSpace.single i (1 : ℝ)) x)
  have h : HasFDerivAt (fun y : 𝔼 => y j • F y (EuclideanSpace.single i 1)) _ x := hc.smul hf
  rw [h.fderiv]
  simp [add_comm]

/-- `hᵢⱼ(y) = yⱼ F(y) eᵢ`. -/
def coordSmul (F : 𝔼 → 𝔼 →L[ℝ] V) (i j : Fin n) (y : 𝔼) : V :=
  y j • F y (EuclideanSpace.single i 1)

/-- The angular part `∑ᵢⱼ Dhᵢⱼ(x)(xⱼ eᵢ − xᵢ eⱼ)` of `|x|² div F`. -/
def angularSum (F : 𝔼 → 𝔼 →L[ℝ] V) (x : 𝔼) : V :=
  ∑ i, ∑ j, fderiv ℝ (coordSmul F i j) x (angularField j i x)

/-- **The divergence in polar form**: `|x|² div F(x) = ∑ᵢⱼ Dhᵢⱼ(x)(xⱼ eᵢ − xᵢ eⱼ) + (n − 1) F(x) x + DF(x)(x)(x)`
with `hᵢⱼ(y) = yⱼ F(y) eᵢ` (`angularSum`). -/
theorem sq_norm_smul_ballDiv {F : 𝔼 → 𝔼 →L[ℝ] V} {x : 𝔼} (hF : DifferentiableAt ℝ F x) :
    ‖x‖ ^ 2 • ballDiv F x =
      angularSum F x + ((n : ℝ) - 1) • F x x + fderiv ℝ F x x x := by
  unfold angularSum coordSmul
  obtain ⟨A, hA⟩ : ∃ A, A = fderiv ℝ F x := ⟨_, rfl⟩
  set e : Fin n → 𝔼 := fun i => EuclideanSpace.single i 1 with he
  have hFx : F x x = ∑ i, x i • F x (e i) := by
    nth_rw 2 [eq_sum_single x]
    simp [he, map_sum, map_smul]
  have hAx : A x x = ∑ i, ∑ j, (x j * x i) • A (e i) (e j) := by
    conv_lhs => rw [eq_sum_single x]
    simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
      FunLike.coe_smul, Pi.smul_apply, Finset.smul_sum, smul_smul, he]
    rw [Finset.sum_comm]
  have hnorm : ‖x‖ ^ 2 = ∑ j, x j * x j := by
    rw [EuclideanSpace.norm_sq_eq]; simp [sq]
  simp only [fderiv_coord_smul_apply hF, ← hA, angularField_apply]
  simp only [angularField, map_sub, map_smul, FunLike.coe_sub, Pi.sub_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_sub, smul_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    sub_smul, mul_ite, mul_one, mul_zero, ite_smul, zero_smul]
  simp only [he] at hFx hAx
  set T := ∑ i, x i • F x (EuclideanSpace.single i 1) with hT
  have S1 : (∑ a, ∑ b : Fin n, if b = a then x b • F x (EuclideanSpace.single a 1) else 0) = T := by
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, hT]
  have S2 : (∑ a, ∑ _b : Fin n, if True then x a • F x (EuclideanSpace.single a 1) else 0) =
      (n : ℝ) • T := by
    simp only [ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hT, Finset.smul_sum,
      Nat.cast_smul_eq_nsmul]
  have S3 : (∑ a, ∑ b, (x b * x b) • A (EuclideanSpace.single a 1) (EuclideanSpace.single a 1)) =
      ‖x‖ ^ 2 • ballDiv F x := by
    rw [hnorm, ballDiv, ← hA, Finset.smul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [Finset.sum_smul]
  have S4 : (∑ a, ∑ b, (x b * x a) • A (EuclideanSpace.single b 1) (EuclideanSpace.single a 1)) =
      A x x := by
    rw [hAx, Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [mul_comm]
  rw [S1, S2, S3, S4, hFx]
  module

theorem contDiffOn_coordSmul {F : 𝔼 → 𝔼 →L[ℝ] V} {U : Set 𝔼} (hF : ContDiffOn ℝ 1 F U)
    (i j : Fin n) : ContDiffOn ℝ 1 (coordSmul F i j) U :=
  (EuclideanSpace.proj j : 𝔼 →L[ℝ] ℝ).contDiff.contDiffOn.smul (hF.clm_apply contDiffOn_const)

theorem angularField_self (i : Fin n) (x : 𝔼) : angularField i i x = 0 := by
  simp [angularField]

/-- **The angular part integrates to zero** over every sphere in the open set where `F` is `C¹`. -/
theorem integral_angularSum_eq_zero {F : 𝔼 → 𝔼 →L[ℝ] V} {U : Set 𝔼} (hU : IsOpen U)
    (hF : ContDiffOn ℝ 1 F U) {r : ℝ} (hS : ∀ ω : unitSphere n, r • (ω : 𝔼) ∈ U) :
    ∫ ω, angularSum F (r • (ω : 𝔼)) ∂sphereMeasure n = 0 := by
  have hc : ∀ i j, Continuous fun ω : unitSphere n =>
      fderiv ℝ (coordSmul F i j) (r • (ω : 𝔼)) (angularField j i (r • (ω : 𝔼))) := fun i j => by
    have hD := (contDiffOn_coordSmul hF i j).continuousOn_fderiv_of_isOpen hU le_rfl
    have hx : Continuous fun ω : unitSphere n => r • (ω : 𝔼) := by fun_prop
    refine (hD.comp_continuous hx hS).clm_apply ?_
    simp only [angularField]
    fun_prop
  simp only [angularSum]
  rw [integral_finsetSum _ fun i _ => integrable_sphereMeasure_of_continuous
    (continuous_finsetSum _ fun j _ => hc i j)]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => integrable_sphereMeasure_of_continuous (hc i j)]
  refine Finset.sum_eq_zero fun j _ => ?_
  rcases eq_or_ne j i with rfl | hji
  · simp [angularField_self]
  · exact integral_fderiv_angularField_eq_zero hU (contDiffOn_coordSmul hF i j) hS hji

/-- The derivative in `r` of `r^{n−1} F(rω) ω` in terms of the divergence and the angular part. -/
theorem flux_deriv_eq (hn : 0 < n) {F : 𝔼 → 𝔼 →L[ℝ] V} {r : ℝ} (hr : r ≠ 0) {ω : 𝔼} (hω : ‖ω‖ = 1)
    (hF : DifferentiableAt ℝ F (r • ω)) :
    ((n - 1 : ℕ) * r ^ (n - 1 - 1) : ℝ) • F (r • ω) ω + r ^ (n - 1) • fderiv ℝ F (r • ω) ω ω =
      r ^ (n - 1) • ballDiv F (r • ω) - (r ^ (n - 1) / r ^ 2) • angularSum F (r • ω) := by
  have h := sq_norm_smul_ballDiv hF
  rw [norm_smul, hω, mul_one, Real.norm_eq_abs, sq_abs] at h
  simp only [map_smul, FunLike.coe_smul, Pi.smul_apply] at h
  have h2 : ballDiv F (r • ω) = (r ^ 2)⁻¹ • (angularSum F (r • ω) +
      ((n : ℝ) - 1) • r • F (r • ω) ω + r • r • fderiv ℝ F (r • ω) ω ω) := by
    rw [← h, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hr), one_smul]
  rw [h2]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
  match_scalars <;> rcases k with _ | k <;>
    simp only [zero_tsub, Nat.cast_add, Nat.cast_one, Nat.cast_zero, pow_zero,
      add_tsub_cancel_right] <;> field_simp <;> ring

/-- The flux `r^{n−1} ∫_{S^{n−1}} F(rω) ω dσ(ω)` of `F` through the sphere of radius `r`. -/
def sphereFlux (F : 𝔼 → 𝔼 →L[ℝ] V) (r : ℝ) : V :=
  ∫ ω, r ^ (n - 1) • F (r • (ω : 𝔼)) ω ∂sphereMeasure n

theorem norm_smul_coe_unitSphere {t : ℝ} (ht : 0 ≤ t) (ω : unitSphere n) : ‖t • (ω : 𝔼)‖ = t := by
  rw [norm_smul, norm_coe_unitSphere, mul_one, Real.norm_of_nonneg ht]

/-- **The derivative of the flux**: `d/dr [r^{n−1} ∫ F(rω) ω dσ] = r^{n−1} ∫ div F(rω) dσ`, for `F` of
class `C¹` on an open set containing the shell `a ≤ |x| ≤ b`, `0 < a < r < b`. -/
theorem hasDerivAt_sphereFlux (hn : 0 < n) {F : 𝔼 → 𝔼 →L[ℝ] V} {U : Set 𝔼} (hU : IsOpen U)
    (hF : ContDiffOn ℝ 1 F U) {a b r : ℝ} (ha : 0 < a) (hr : r ∈ Ioo a b)
    (hab : ∀ x : 𝔼, ‖x‖ ∈ Icc a b → x ∈ U) :
    HasDerivAt (sphereFlux F) (r ^ (n - 1) • ∫ ω, ballDiv F (r • (ω : 𝔼)) ∂sphereMeasure n) r := by
  set δ := min (r - a) (b - r)
  have hδ : 0 < δ := lt_min (by linarith [hr.1]) (by linarith [hr.2])
  have hmem : ∀ t ∈ closedBall r δ, ∀ ω : unitSphere n, t • (ω : 𝔼) ∈ U := fun t ht ω => by
    rw [mem_closedBall, Real.dist_eq, abs_le] at ht
    have h1 : a ≤ t := by linarith [min_le_left (r - a) (b - r)]
    have h2 : t ≤ b := by linarith [min_le_right (r - a) (b - r)]
    exact hab _ (by rw [norm_smul_coe_unitSphere (by linarith)]; exact ⟨h1, h2⟩)
  have hdiff : ∀ x ∈ U, DifferentiableAt ℝ F x := fun x hx =>
    (hF.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
  have hDc : ContinuousOn (fderiv ℝ F) U := hF.continuousOn_fderiv_of_isOpen hU le_rfl
  have hd := hasDerivAt_sphereIntegral (n := n) (K := fun t ω => t ^ (n - 1) • F (t • (ω : 𝔼)) ω)
    (K' := fun t ω => ((n - 1 : ℕ) * t ^ (n - 1 - 1) : ℝ) • F (t • (ω : 𝔼)) ω +
      t ^ (n - 1) • fderiv ℝ F (t • (ω : 𝔼)) ω ω) (t₀ := r) hδ ?_ ?_ ?_
  · have hr0 : r ≠ 0 := by linarith [hr.1]
    have hS : ∀ ω : unitSphere n, r • (ω : 𝔼) ∈ U := hmem r (mem_closedBall_self hδ.le)
    have heq : ∀ ω : unitSphere n, ((n - 1 : ℕ) * r ^ (n - 1 - 1) : ℝ) • F (r • (ω : 𝔼)) ω +
        r ^ (n - 1) • fderiv ℝ F (r • (ω : 𝔼)) ω ω =
        r ^ (n - 1) • ballDiv F (r • (ω : 𝔼)) - (r ^ (n - 1) / r ^ 2) • angularSum F (r • (ω : 𝔼)) :=
      fun ω => flux_deriv_eq hn hr0 (norm_coe_unitSphere ω) (hdiff _ (hS ω))
    simp only [heq] at hd
    have hcdiv : Continuous fun ω : unitSphere n => ballDiv F (r • (ω : 𝔼)) := by
      have hx : Continuous fun ω : unitSphere n => r • (ω : 𝔼) := by fun_prop
      simp only [ballDiv]
      exact continuous_finsetSum _ fun i _ =>
        ((hDc.comp_continuous hx hS).clm_apply continuous_const).clm_apply continuous_const
    have hcang : Continuous fun ω : unitSphere n => angularSum F (r • (ω : 𝔼)) := by
      have hx : Continuous fun ω : unitSphere n => r • (ω : 𝔼) := by fun_prop
      simp only [angularSum]
      refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
      have hD := (contDiffOn_coordSmul hF i j).continuousOn_fderiv_of_isOpen hU le_rfl
      refine (hD.comp_continuous hx hS).clm_apply ?_
      simp only [angularField]
      fun_prop
    have hi : ∫ ω, (r ^ (n - 1) • ballDiv F (r • (ω : 𝔼)) -
        (r ^ (n - 1) / r ^ 2) • angularSum F (r • (ω : 𝔼))) ∂sphereMeasure n =
        r ^ (n - 1) • ∫ ω, ballDiv F (r • (ω : 𝔼)) ∂sphereMeasure n := by
      have h1 : Integrable (fun ω : unitSphere n => r ^ (n - 1) • ballDiv F (r • (ω : 𝔼)))
          (sphereMeasure n) := integrable_sphereMeasure_of_continuous (hcdiv.const_smul (r ^ (n - 1)))
      have h2 : Integrable (fun ω : unitSphere n => (r ^ (n - 1) / r ^ 2) • angularSum F (r • (ω : 𝔼)))
          (sphereMeasure n) :=
        integrable_sphereMeasure_of_continuous (hcang.const_smul (r ^ (n - 1) / r ^ 2))
      rw [integral_sub h1 h2, integral_smul, integral_smul, integral_angularSum_eq_zero hU hF hS,
        smul_zero, sub_zero]
    rw [hi] at hd
    exact hd
  · intro t ht
    have hx : Continuous fun ω : unitSphere n => t • (ω : 𝔼) := by fun_prop
    exact continuous_const.smul ((hF.continuousOn.comp_continuous hx
      (hmem t (ball_subset_closedBall ht))).clm_apply continuous_subtype_val)
  · have hx : Continuous fun p : ℝ × unitSphere n => p.1 • (p.2 : 𝔼) := by fun_prop
    have hxU : ∀ p ∈ closedBall r δ ×ˢ (univ : Set (unitSphere n)), p.1 • (p.2 : 𝔼) ∈ U :=
      fun p hp => hmem p.1 hp.1 p.2
    refine ContinuousOn.add ?_ ?_
    · refine ContinuousOn.smul (by fun_prop) ?_
      exact (hF.continuousOn.comp hx.continuousOn hxU).clm_apply (by fun_prop)
    · refine ContinuousOn.smul (by fun_prop) ?_
      exact ((hDc.comp hx.continuousOn hxU).clm_apply (by fun_prop)).clm_apply (by fun_prop)
  · intro t ht ω
    have hS := hmem t (ball_subset_closedBall ht) ω
    have h1 : HasDerivAt (fun t : ℝ => t ^ (n - 1)) ((n - 1 : ℕ) * t ^ (n - 1 - 1)) t :=
      hasDerivAt_pow (n - 1) t
    have h2 : HasDerivAt (fun t : ℝ => F (t • (ω : 𝔼))) (fderiv ℝ F (t • (ω : 𝔼)) ω) t := by
      have := (hdiff _ hS).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).smul_const (ω : 𝔼))
      rw [one_smul] at this
      exact this
    have h3 := h2.clm_apply (hasDerivAt_const t (ω : 𝔼))
    have := h1.smul h3
    convert this using 1
    simp only [zero_add, map_zero, add_comm]

theorem continuousOn_ballDiv {F : 𝔼 → 𝔼 →L[ℝ] V} {U : Set 𝔼} (hU : IsOpen U)
    (hF : ContDiffOn ℝ 1 F U) : ContinuousOn (ballDiv F) U := by
  have hDc : ContinuousOn (fderiv ℝ F) U := hF.continuousOn_fderiv_of_isOpen hU le_rfl
  unfold ballDiv
  exact continuousOn_finsetSum _ fun i _ =>
    (hDc.clm_apply continuousOn_const).clm_apply continuousOn_const

/-- **Polar coordinates on `ℝⁿ`**, in mathlib's model: `∫ g = ∫₀^∞ r^{n−1} ∫_{S^{n−1}} g(rω) dσ dr`. -/
theorem integral_eq_integral_Ioi_sphere (hn : 0 < n) {g : 𝔼 → V} (hg : Integrable g) :
    ∫ x, g x = ∫ r in Ioi (0 : ℝ), r ^ (n - 1) • ∫ ω, g (r • (ω : 𝔼)) ∂sphereMeasure n := by
  have hf : Integrable (g ∘ (euclideanSpaceEquiv n).symm) :=
    (measurePreserving_euclideanSpaceEquiv_symm.integrable_comp_emb
      (euclideanSpaceEquiv n).symm.toHomeomorph.measurableEmbedding).2 hg
  have h := integral_eq_integral_Ioi_integral_unitSphere hn hf
  rw [← integral_euclideanSpaceEquiv] at h
  simpa only [Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply, map_smul] using h

/-- `∫_{S^{n−1}} L ω dσ = 0` for `L` linear: `σ` is invariant under `ω ↦ −ω`. -/
theorem integral_sphere_clm_eq_zero (L : 𝔼 →L[ℝ] V) : ∫ ω, L (ω : 𝔼) ∂sphereMeasure n = 0 := by
  have h := integral_comp_linearIsometrySphereHomeomorph (LinearIsometryEquiv.neg ℝ (E := 𝔼))
    (fun ω : unitSphere n => L (ω : 𝔼))
  simp only [coe_linearIsometrySphereHomeomorph, LinearIsometryEquiv.coe_neg, map_neg,
    integral_neg] at h
  have h2 : (2 : ℝ) • ∫ ω, L (ω : 𝔼) ∂sphereMeasure n = 0 := by
    rw [two_smul]; nth_rewrite 1 [← h]; exact neg_add_cancel _
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-- The flux through the sphere of radius `0` vanishes. -/
theorem sphereFlux_zero (hn : 0 < n) (F : 𝔼 → 𝔼 →L[ℝ] V) : sphereFlux F 0 = 0 := by
  simp only [sphereFlux, zero_smul]
  rcases Nat.lt_or_ge 1 n with h | h
  · simp [zero_pow (by omega : n - 1 ≠ 0)]
  · obtain rfl : n = 1 := by omega
    simpa using integral_sphere_clm_eq_zero (n := 1) (F 0)

/-- **The divergence theorem on a ball** centred at `0`: for `F : ℝⁿ → L(ℝⁿ, V)` of class `C¹` on an
open set containing the closed ball of radius `R`,
`∫_{|x|<R} div F dx = R^{n−1} ∫_{S^{n−1}} F(Rω) ω dσ(ω)`. -/
theorem integral_ball_ballDiv [CompleteSpace V] (hn : 0 < n) {F : 𝔼 → 𝔼 →L[ℝ] V} {U : Set 𝔼} (hU : IsOpen U)
    (hF : ContDiffOn ℝ 1 F U) {R : ℝ} (hR : 0 < R) (hball : closedBall (0 : 𝔼) R ⊆ U) :
    ∫ x in ball (0 : 𝔼) R, ballDiv F x = sphereFlux F R := by
  obtain ⟨δ, hδ, hδU⟩ := (isCompact_closedBall (0 : 𝔼) R).exists_cthickening_subset_open hU hball
  rw [cthickening_closedBall hδ.le hR.le] at hδU
  have hmemU : ∀ t : ℝ, |t| < R + δ → ∀ ω : unitSphere n, t • (ω : 𝔼) ∈ U := fun t ht ω => by
    refine hδU (mem_closedBall_zero_iff.2 ?_)
    rw [norm_smul, norm_coe_unitSphere, mul_one, Real.norm_eq_abs]; linarith
  set s : Set ℝ := ball 0 (R + δ)
  have hs : IsOpen s := isOpen_ball
  have hsmem : ∀ t ∈ s, |t| < R + δ := fun t ht => by simpa [s, Real.dist_eq] using ht
  have hIcc : Icc 0 R ⊆ s := fun t ht => by
    simp only [s, mem_ball, Real.dist_eq, sub_zero]; rw [abs_of_nonneg ht.1]; linarith [ht.2]
  have hx : Continuous fun p : ℝ × unitSphere n => p.1 • (p.2 : 𝔼) := by fun_prop
  have hxU : ∀ p ∈ s ×ˢ (univ : Set (unitSphere n)), p.1 • (p.2 : 𝔼) ∈ U :=
    fun p hp => hmemU p.1 (hsmem p.1 hp.1) p.2
  -- the flux is continuous, and differentiable off `0`
  have hJc : ContinuousOn (sphereFlux F) s := by
    refine continuousOn_sphereIntegral hs ?_
    refine ContinuousOn.smul (by fun_prop) ?_
    exact (hF.continuousOn.comp hx.continuousOn hxU).clm_apply (by fun_prop)
  have hΦc : ContinuousOn (fun t => ∫ ω, ballDiv F (t • (ω : 𝔼)) ∂sphereMeasure n) s :=
    continuousOn_sphereIntegral hs ((continuousOn_ballDiv hU hF).comp hx.continuousOn hxU)
  have hJd : ∀ r ∈ Ioo 0 R, HasDerivAt (sphereFlux F)
      (r ^ (n - 1) • ∫ ω, ballDiv F (r • (ω : 𝔼)) ∂sphereMeasure n) r := fun r hr => by
    refine hasDerivAt_sphereFlux hn hU hF (a := r / 2) (b := (r + R + δ) / 2) (by linarith [hr.1])
      ⟨by linarith [hr.1], by linarith [hr.2]⟩ fun x hx => hδU ?_
    rw [mem_closedBall_zero_iff]; linarith [hx.2, hr.2]
  have hint : IntervalIntegrable (fun r : ℝ => r ^ (n - 1) •
      ∫ ω, ballDiv F (r • (ω : 𝔼)) ∂sphereMeasure n) volume 0 R := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hR.le]
    exact ((continuousOn_pow _).smul hΦc).mono hIcc
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR.le (hJc.mono hIcc) hJd hint
  rw [sphereFlux_zero hn, sub_zero] at hFTC
  rw [← hFTC]
  -- polar coordinates
  have hdivI : IntegrableOn (ballDiv F) (closedBall (0 : 𝔼) R) :=
    ((continuousOn_ballDiv hU hF).mono hball).integrableOn_compact (isCompact_closedBall _ _)
  rw [← integral_indicator measurableSet_ball, integral_eq_integral_Ioi_sphere hn
    ((integrable_indicator_iff measurableSet_ball).2 (hdivI.mono_set ball_subset_closedBall))]
  have hpt : ∀ r ∈ Ioi (0 : ℝ), r ^ (n - 1) • ∫ ω, (ball (0 : 𝔼) R).indicator (ballDiv F)
      (r • (ω : 𝔼)) ∂sphereMeasure n = (Iio R).indicator (fun r => r ^ (n - 1) •
        ∫ ω, ballDiv F (r • (ω : 𝔼)) ∂sphereMeasure n) r := fun r hr => by
    by_cases hrR : r < R
    · rw [indicator_of_mem (show r ∈ Iio R from hrR)]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun ω => indicator_of_mem ?_ _)
      rw [mem_ball_zero_iff, norm_smul_coe_unitSphere (le_of_lt hr)]; exact hrR
    · rw [indicator_of_notMem (show r ∉ Iio R from hrR)]
      rw [integral_eq_zero_of_ae (Eventually.of_forall fun ω => indicator_of_notMem ?_ _), smul_zero]
      rw [mem_ball_zero_iff, norm_smul_coe_unitSphere (le_of_lt hr)]; exact hrR
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, setIntegral_indicator measurableSet_Iio,
    Ioi_inter_Iio, intervalIntegral.integral_of_le hR.le, integral_Ioc_eq_integral_Ioo]

theorem ballDiv_comp_add (F : 𝔼 → 𝔼 →L[ℝ] V) (c y : 𝔼) :
    ballDiv (fun y => F (c + y)) y = ballDiv F (c + y) := by
  simp only [ballDiv, fderiv_comp_add_left]

/-- **The divergence theorem on a ball**: for `F : ℝⁿ → L(ℝⁿ, V)` of class `C¹` on an open set
containing the closed ball of centre `c` and radius `R`,
`∫_{|x − c|<R} div F dx = R^{n−1} ∫_{S^{n−1}} F(c + Rω) ω dσ(ω)`. -/
theorem integral_ball_ballDiv_center [CompleteSpace V] (hn : 0 < n) {F : 𝔼 → 𝔼 →L[ℝ] V} {U : Set 𝔼}
    (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F U) (c : 𝔼) {R : ℝ} (hR : 0 < R)
    (hball : closedBall c R ⊆ U) :
    ∫ x in ball c R, ballDiv F x = sphereFlux (fun y => F (c + y)) R := by
  have hU' : IsOpen ((c + ·) ⁻¹' U) := hU.preimage (continuous_const.add continuous_id)
  have hF' : ContDiffOn ℝ 1 (fun y => F (c + y)) ((c + ·) ⁻¹' U) :=
    hF.comp (contDiff_const.add contDiff_id).contDiffOn fun y hy => hy
  have hball' : closedBall (0 : 𝔼) R ⊆ (c + ·) ⁻¹' U := fun y hy => hball (by
    simpa [mem_closedBall, dist_eq_norm] using hy)
  rw [← integral_ball_ballDiv hn hU' hF' hR hball', ← integral_indicator measurableSet_ball,
    ← integral_indicator measurableSet_ball,
    ← integral_add_left_eq_self (μ := volume) (fun x : 𝔼 => (ball c R).indicator (ballDiv F) x) c]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [indicator, mem_ball, dist_eq_norm, sub_zero, add_sub_cancel_left, ballDiv_comp_add]

/-- An open set containing the closed shell `R₁ ≤ |x| ≤ R₂` contains a wider one. -/
theorem exists_shell_subset {U : Set 𝔼} (hU : IsOpen U) {R₁ R₂ : ℝ} (h1 : 0 < R₁) (h12 : R₁ ≤ R₂)
    (hann : ∀ x : 𝔼, ‖x‖ ∈ Icc R₁ R₂ → x ∈ U) :
    ∃ δ, 0 < δ ∧ δ < R₁ ∧ ∀ x : 𝔼, ‖x‖ ∈ Icc (R₁ - δ) (R₂ + δ) → x ∈ U := by
  set A : Set 𝔼 := {x | ‖x‖ ∈ Icc R₁ R₂}
  have hA : IsCompact A := Metric.isCompact_of_isClosed_isBounded
    (isClosed_Icc.preimage continuous_norm)
    ((Metric.isBounded_closedBall (x := (0 : 𝔼)) (r := R₂)).subset fun x hx => by
      simpa using hx.2)
  obtain ⟨δ₀, hδ₀, hsub⟩ := hA.exists_cthickening_subset_open hU hann
  refine ⟨min δ₀ (R₁ / 2), lt_min hδ₀ (by linarith), by
    linarith [min_le_right δ₀ (R₁ / 2)], fun x hx => hsub ?_⟩
  have hδ := min_le_left δ₀ (R₁ / 2)
  have hδ' := min_le_right δ₀ (R₁ / 2)
  have hx0 : 0 < ‖x‖ := by linarith [hx.1]
  set t := max R₁ (min ‖x‖ R₂)
  have ht : t ∈ Icc R₁ R₂ := ⟨le_max_left _ _, max_le h12 (min_le_right _ _)⟩
  have hy : (t / ‖x‖) • x ∈ A := by
    show ‖(t / ‖x‖) • x‖ ∈ Icc R₁ R₂
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith [ht.1]) hx0.le),
      div_mul_cancel₀ _ hx0.ne']
    exact ht
  refine Metric.mem_cthickening_of_dist_le x _ δ₀ A hy ?_
  rw [dist_eq_norm, show x - (t / ‖x‖) • x = (1 - t / ‖x‖) • x by module, norm_smul,
    Real.norm_eq_abs, show |1 - t / ‖x‖| * ‖x‖ = |‖x‖ - t| by
      rw [← abs_of_pos hx0, ← abs_mul, abs_of_pos hx0]; congr 1; field_simp]
  rw [abs_le]
  constructor
  · have : t ≤ max R₁ ‖x‖ := max_le_max le_rfl (min_le_left _ _)
    rcases le_total R₁ ‖x‖ with h | h
    · rw [max_eq_right h] at this; linarith
    · rw [max_eq_left h] at this; linarith [hx.1]
  · have : min ‖x‖ R₂ ≤ t := le_max_right _ _
    rcases le_total ‖x‖ R₂ with h | h
    · rw [min_eq_left h] at this; linarith
    · rw [min_eq_right h] at this; linarith [hx.2]

/-- **The divergence theorem on an annulus**: for `F` of class `C¹` on an open set containing the shell
`R₁ ≤ |x| ≤ R₂`, `0 < R₁ < R₂`, `∫_{R₁<|x|<R₂} div F = R₂^{n−1} ∫ F(R₂ω) ω dσ − R₁^{n−1} ∫ F(R₁ω) ω dσ`. -/
theorem integral_annulus_ballDiv [CompleteSpace V] (hn : 0 < n) {F : 𝔼 → 𝔼 →L[ℝ] V} {U : Set 𝔼}
    (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F U) {R₁ R₂ : ℝ} (h1 : 0 < R₁) (h12 : R₁ < R₂)
    (hann : ∀ x : 𝔼, ‖x‖ ∈ Icc R₁ R₂ → x ∈ U) :
    ∫ x in {x : 𝔼 | R₁ < ‖x‖ ∧ ‖x‖ < R₂}, ballDiv F x = sphereFlux F R₂ - sphereFlux F R₁ := by
  obtain ⟨δ, hδ, hδ1, hδU⟩ := exists_shell_subset hU h1 h12.le hann
  set s : Set ℝ := Ioo (R₁ - δ) (R₂ + δ)
  have hs : IsOpen s := isOpen_Ioo
  have hmemU : ∀ t ∈ s, ∀ ω : unitSphere n, t • (ω : 𝔼) ∈ U := fun t ht ω =>
    hδU _ (by rw [norm_smul_coe_unitSphere (by linarith [ht.1])]; exact ⟨ht.1.le, ht.2.le⟩)
  have hIcc : Icc R₁ R₂ ⊆ s := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hx : Continuous fun p : ℝ × unitSphere n => p.1 • (p.2 : 𝔼) := by fun_prop
  have hxU : ∀ p ∈ s ×ˢ (univ : Set (unitSphere n)), p.1 • (p.2 : 𝔼) ∈ U :=
    fun p hp => hmemU p.1 hp.1 p.2
  have hJc : ContinuousOn (sphereFlux F) s := by
    refine continuousOn_sphereIntegral hs ?_
    refine ContinuousOn.smul (by fun_prop) ?_
    exact (hF.continuousOn.comp hx.continuousOn hxU).clm_apply (by fun_prop)
  have hΦc : ContinuousOn (fun t => ∫ ω, ballDiv F (t • (ω : 𝔼)) ∂sphereMeasure n) s :=
    continuousOn_sphereIntegral hs ((continuousOn_ballDiv hU hF).comp hx.continuousOn hxU)
  have hJd : ∀ r ∈ Ioo R₁ R₂, HasDerivAt (sphereFlux F)
      (r ^ (n - 1) • ∫ ω, ballDiv F (r • (ω : 𝔼)) ∂sphereMeasure n) r := fun r hr =>
    hasDerivAt_sphereFlux hn hU hF (a := R₁ - δ) (b := R₂ + δ) (by linarith)
      ⟨by linarith [hr.1], by linarith [hr.2]⟩ hδU
  have hint : IntervalIntegrable (fun r : ℝ => r ^ (n - 1) •
      ∫ ω, ballDiv F (r • (ω : 𝔼)) ∂sphereMeasure n) volume R₁ R₂ := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le h12.le]
    exact ((continuousOn_pow _).smul hΦc).mono hIcc
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h12.le (hJc.mono hIcc) hJd hint
  rw [← hFTC]
  -- polar coordinates
  set A : Set 𝔼 := {x : 𝔼 | R₁ < ‖x‖ ∧ ‖x‖ < R₂}
  have hAm : MeasurableSet A :=
    (measurableSet_lt measurable_const measurable_norm).inter
      (measurableSet_lt measurable_norm measurable_const)
  have hAc : A ⊆ {x : 𝔼 | ‖x‖ ∈ Icc R₁ R₂} := fun x hx => ⟨hx.1.le, hx.2.le⟩
  have hKc : IsCompact {x : 𝔼 | ‖x‖ ∈ Icc R₁ R₂} := Metric.isCompact_of_isClosed_isBounded
    (isClosed_Icc.preimage continuous_norm)
    ((Metric.isBounded_closedBall (x := (0 : 𝔼)) (r := R₂)).subset fun x hx => by
      simpa using hx.2)
  have hdivI : IntegrableOn (ballDiv F) A :=
    (((continuousOn_ballDiv hU hF).mono
      fun x (hx : x ∈ {x : 𝔼 | ‖x‖ ∈ Icc R₁ R₂}) => hann x hx).integrableOn_compact
        hKc).mono_set hAc
  rw [← integral_indicator hAm, integral_eq_integral_Ioi_sphere hn
    ((integrable_indicator_iff hAm).2 hdivI)]
  have hpt : ∀ r ∈ Ioi (0 : ℝ), r ^ (n - 1) • ∫ ω, A.indicator (ballDiv F)
      (r • (ω : 𝔼)) ∂sphereMeasure n = (Ioo R₁ R₂).indicator (fun r => r ^ (n - 1) •
        ∫ ω, ballDiv F (r • (ω : 𝔼)) ∂sphereMeasure n) r := fun r hr => by
    by_cases hrR : r ∈ Ioo R₁ R₂
    · rw [indicator_of_mem hrR]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun ω => indicator_of_mem ?_ _)
      show R₁ < ‖r • (ω : 𝔼)‖ ∧ ‖r • (ω : 𝔼)‖ < R₂
      rw [norm_smul_coe_unitSphere (le_of_lt hr)]; exact hrR
    · rw [indicator_of_notMem hrR]
      rw [integral_eq_zero_of_ae (Eventually.of_forall fun ω => indicator_of_notMem ?_ _), smul_zero]
      show ¬ (R₁ < ‖r • (ω : 𝔼)‖ ∧ ‖r • (ω : 𝔼)‖ < R₂)
      rw [norm_smul_coe_unitSphere (le_of_lt hr)]; exact hrR
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, setIntegral_indicator measurableSet_Ioo,
    Ioi_inter_Ioo, max_eq_right h1.le, intervalIntegral.integral_of_le h12.le,
    integral_Ioc_eq_integral_Ioo]

/-- The divergence theorem on an annulus of centre `c`. -/
theorem integral_annulus_ballDiv_center [CompleteSpace V] (hn : 0 < n) {F : 𝔼 → 𝔼 →L[ℝ] V}
    {U : Set 𝔼} (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F U) (c : 𝔼) {R₁ R₂ : ℝ} (h1 : 0 < R₁)
    (h12 : R₁ < R₂) (hann : ∀ x : 𝔼, ‖x - c‖ ∈ Icc R₁ R₂ → x ∈ U) :
    ∫ x in {x : 𝔼 | R₁ < ‖x - c‖ ∧ ‖x - c‖ < R₂}, ballDiv F x =
      sphereFlux (fun y => F (c + y)) R₂ - sphereFlux (fun y => F (c + y)) R₁ := by
  have hU' : IsOpen ((c + ·) ⁻¹' U) := hU.preimage (continuous_const.add continuous_id)
  have hF' : ContDiffOn ℝ 1 (fun y => F (c + y)) ((c + ·) ⁻¹' U) :=
    hF.comp (contDiff_const.add contDiff_id).contDiffOn fun y hy => hy
  have hann' : ∀ y : 𝔼, ‖y‖ ∈ Icc R₁ R₂ → y ∈ (c + ·) ⁻¹' U := fun y hy =>
    hann _ (by simpa using hy)
  have hAm : ∀ c' : 𝔼, MeasurableSet {x : 𝔼 | R₁ < ‖x - c'‖ ∧ ‖x - c'‖ < R₂} := fun c' =>
    (measurableSet_lt measurable_const (measurable_norm.comp (measurable_id.sub measurable_const))).inter
      (measurableSet_lt (measurable_norm.comp (measurable_id.sub measurable_const)) measurable_const)
  rw [← integral_annulus_ballDiv hn hU' hF' h1 h12 hann', ← integral_indicator (hAm c)]
  have h0 : {x : 𝔼 | R₁ < ‖x‖ ∧ ‖x‖ < R₂} = {x : 𝔼 | R₁ < ‖x - 0‖ ∧ ‖x - 0‖ < R₂} := by simp
  rw [h0, ← integral_indicator (hAm 0),
    ← integral_add_left_eq_self (μ := volume)
      (fun x : 𝔼 => {x : 𝔼 | R₁ < ‖x - c‖ ∧ ‖x - c‖ < R₂}.indicator (ballDiv F) x) c]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [indicator, mem_ofPred_eq, sub_zero, add_sub_cancel_left, ballDiv_comp_add]

end Divergence

section SecondMoments

/-! ## The second moments of the sphere -/

/-- **`∫_{S^{m−1}} ω_α ω_β dσ = δ_{αβ} a_m/m`**, by the divergence theorem for `x ↦ x_α e_β` on the
unit ball. -/
theorem integral_sphere_coord_mul_coord (hn : 0 < n) (α β : Fin n) :
    ∫ w, (w : EuclideanSpace ℝ (Fin n)) α * (w : EuclideanSpace ℝ (Fin n)) β ∂sphereMeasure n =
      if α = β then sphereArea n / n else 0 := by
  set L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    (EuclideanSpace.proj α).smulRight (EuclideanSpace.proj β) with hL
  have hdiv : ∀ x, ballDiv (⇑L) x = if α = β then 1 else 0 := fun x => by
    rw [ballDiv, L.fderiv, hL]
    simp only [ContinuousLinearMap.smulRight_apply, FunLike.coe_smul, Pi.smul_apply,
      PiLp.proj_apply, PiLp.single_apply, smul_eq_mul]
    split_ifs with h
    · subst h; simp
    · exact Finset.sum_eq_zero fun i _ => by split_ifs <;> simp_all
  have h := integral_ball_ballDiv (V := ℝ) (F := ⇑L) hn isOpen_univ L.contDiff.contDiffOn
    zero_lt_one (subset_univ _)
  rw [setIntegral_congr_fun measurableSet_ball (fun x _ => hdiv x)] at h
  simp only [sphereFlux, one_pow, one_smul, hL, ContinuousLinearMap.smulRight_apply,
    FunLike.coe_smul, Pi.smul_apply, PiLp.proj_apply, smul_eq_mul, one_mul] at h
  rw [← h, setIntegral_const, smul_eq_mul]
  have hv : (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal = sphereArea n / n := by
    rw [sphereArea, measureReal_def, sphereMeasure_univ, ENNReal.toReal_mul]
    have : (0 : ℝ) < n := by exact_mod_cast hn
    simp only [ENNReal.toReal_natCast]
    field_simp
  rw [measureReal_def, hv]
  split_ifs <;> simp

end SecondMoments

end ClassicalAnalysis

namespace ClassicalAnalysis

variable {N : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-! ## A ball with a hole -/

/-- **The divergence theorem on a ball with a hole**: for `F` of class `C¹` off `z₀` near the
closed ball `B̄(c, R)`, and `B̄(z₀, ε) ⊆ B(c, R)`,
`∫_{B(c, R) ∖ B(z₀, ε)} div F = R^{N−1} ∫ F(c + Rω) ω dσ − ε^{N−1} ∫ F(z₀ + εω) ω dσ`: the
ball theorem twice, for `(1 − χ) F`, `χ` a bump equal to `1` near `z₀`. -/
theorem integral_ball_sdiff_ball_ballDiv (hN : 0 < N)
    {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) →L[ℝ] V}
    {U : Set (EuclideanSpace ℝ (Fin N))} (hU : IsOpen U) {z₀ : EuclideanSpace ℝ (Fin N)}
    (hF : ContDiffOn ℝ 1 F (U \ {z₀})) {c : EuclideanSpace ℝ (Fin N)} {R ε : ℝ} (hR : 0 < R)
    (hε : 0 < ε) (hball : closedBall c R ⊆ U) (hz : closedBall z₀ ε ⊆ ball c R) :
    ∫ x in ball c R \ ball z₀ ε, ballDiv F x =
      sphereFlux (fun y => F (c + y)) R - sphereFlux (fun y => F (z₀ + y)) ε := by
  let χ : ContDiffBump z₀ := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  set G : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) →L[ℝ] V := fun x => (1 - χ x) • F x
  have hFG : ∀ x, ε / 2 < dist x z₀ → G =ᶠ[𝓝 x] F := fun x hx => by
    filter_upwards [isOpen_lt continuous_const (continuous_id.dist continuous_const) |>.mem_nhds hx]
      with y hy
    have h0 : χ y = 0 := χ.zero_of_le_dist (show ε / 2 ≤ dist y z₀ from le_of_lt hy)
    simp only [G, h0, sub_zero, one_smul]
  have hG : ContDiffOn ℝ 1 G U := by
    intro x hx
    by_cases hx0 : x ∈ ball z₀ (ε / 4)
    · have hev : G =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [isOpen_ball.mem_nhds hx0] with y hy
        simp only [G, χ.one_of_mem_closedBall (ball_subset_closedBall hy), sub_self, zero_smul]
      exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt
    · have hxz : x ≠ z₀ := fun h => hx0 (h ▸ mem_ball_self (by positivity))
      have hxU : U \ {z₀} ∈ 𝓝 x := (hU.sdiff isClosed_singleton).mem_nhds ⟨hx, hxz⟩
      exact ((contDiffAt_const.sub χ.contDiffAt).smul (hF.contDiffAt hxU)).contDiffWithinAt
  have hzU : closedBall z₀ ε ⊆ U := hz.trans (ball_subset_closedBall.trans hball)
  have h1 := integral_ball_ballDiv_center hN hU hG c hR hball
  have h2 := integral_ball_ballDiv_center hN hU hG z₀ hε hzU
  have hint : IntegrableOn (ballDiv G) (ball c R) :=
    ((continuousOn_ballDiv hU hG).mono hball).integrableOn_compact (isCompact_closedBall c R)
      |>.mono_set ball_subset_closedBall
  have hsub : ball z₀ ε ⊆ ball c R := ball_subset_closedBall.trans hz
  have heq : ∫ x in ball c R \ ball z₀ ε, ballDiv F x = ∫ x in ball c R \ ball z₀ ε, ballDiv G x := by
    refine setIntegral_congr_fun (measurableSet_ball.diff measurableSet_ball) fun x hx => ?_
    have hd : ε / 2 < dist x z₀ := by
      have := hx.2; rw [mem_ball, not_lt] at this; linarith
    simp only [ballDiv, (hFG x hd).fderiv_eq]
  rw [heq, setIntegral_sdiff measurableSet_ball hint hsub, h1, h2]
  congr 1
  · refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    have hd : ε / 2 < dist (c + R • (u : EuclideanSpace ℝ (Fin N))) z₀ := by
      have hnot : c + R • (u : EuclideanSpace ℝ (Fin N)) ∉ closedBall z₀ ε := fun h => by
        have := hz h
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hR.le,
          norm_coe_unitSphere, mul_one] at this
        exact lt_irrefl _ this
      rw [mem_closedBall, not_le] at hnot
      linarith
    have h0 : χ (c + R • (u : EuclideanSpace ℝ (Fin N))) = 0 :=
      χ.zero_of_le_dist (show ε / 2 ≤ _ from hd.le)
    simp only [G, h0, sub_zero, one_smul]
  · refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    have hd : ε / 2 < dist (z₀ + ε • (u : EuclideanSpace ℝ (Fin N))) z₀ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε.le,
        norm_coe_unitSphere, mul_one]
      linarith
    have h0 : χ (z₀ + ε • (u : EuclideanSpace ℝ (Fin N))) = 0 :=
      χ.zero_of_le_dist (show ε / 2 ≤ _ from hd.le)
    simp only [G, h0, sub_zero, one_smul]

end ClassicalAnalysis
