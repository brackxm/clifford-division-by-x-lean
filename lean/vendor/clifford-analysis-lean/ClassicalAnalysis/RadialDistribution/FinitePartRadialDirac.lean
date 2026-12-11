/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.RadialDistribution.FinitePartRadial
public import ClassicalAnalysis.Sphere.BallDivergence
public import ClassicalAnalysis.RadialDistribution.HessianTraceCoordMul
public import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-!
# The Dirac operator on `T_λ` and `U_λ`, and the fundamental solutions

[BDKS05, Proposition 4.2 at `p = 0`, and the examples after it] (plan item 10, `F3`). With
`∂ = ∑ⱼ eⱼ ∂ⱼ` acting on distributions by `⟨∂ⱼT, φ⟩ = −⟨T, ∂ⱼφ⟩`, the source's

`∂ T_λ = λ U_{λ−1}`,  `∂ U_λ = −(λ + m − 1) T_{λ−1}`

are, in coordinates, `∂ⱼ T_λ = λ U_{λ−1,j}`, the scalar part `−∑ⱼ ∂ⱼ U_{λ,j} = −(λ + m − 1) T_{λ−1}`
and the bivector part `∂ⱼ U_{λ,k} − ∂ₖ U_{λ,j} = 0` (`eⱼeₖ = −eₖeⱼ`, `eⱼ² = −1`). Here
`∂ⱼφ = Dφ(·)(eⱼ)` (`coordDeriv`, `ClassicalAnalysis/RadialDistribution/HessianTraceCoordMul.lean`) and `λ` is real, written `s`:

* `hasDerivAt_sphereIntegralRadial` — `M′(r) = ∑ⱼ ∫ ωⱼ ∂ⱼφ(rω) dσ`, the source's
  `Σ⁰_0[φ∂]`-identity read the other way;
* `sphereIntegralRadialCoord_coordDeriv_comm` — `∫ ωₖ ∂ⱼφ(rω) dσ = ∫ ωⱼ ∂ₖφ(rω) dσ`, the angular
  derivatives integrating to zero (`integral_fderiv_angularField_eq_zero`);
* `mul_sphereIntegralRadial_coordDeriv` — for `r > 0`,
  `r ∫ ∂ⱼφ(rω) dσ = r (d/dr) ∫ ωⱼ φ(rω) dσ + (m − 1) ∫ ωⱼ φ(rω) dσ`, [BDKS05, Proposition 3.4 (ii)]
  at `p = 0` multiplied by `r`, from the derivative of the flux (`hasDerivAt_sphereFlux`);
* `neg_radialFinitePart_coordDeriv` — **`∂ⱼ T_s = s U_{s−1,j}`**:
  `−⟨T_s, ∂ⱼφ⟩ = s ⟨U_{s−1}, φ⟩ⱼ`;
* `neg_sum_radialFinitePartCoord_coordDeriv` — **the scalar part of `∂U_s = −(s + m − 1)T_{s−1}`**:
  `∑ⱼ ⟨U_s, ∂ⱼφ⟩ⱼ = −(s + m − 1) ⟨T_{s−1}, φ⟩`;
* `radialFinitePartCoord_coordDeriv_comm` — **its bivector part vanishes**:
  `⟨U_s, ∂ⱼφ⟩ₖ = ⟨U_s, ∂ₖφ⟩ⱼ`, for every `s`;
* `sum_radialFinitePartCoord_coordDeriv_one_sub` — **the fundamental solution of `∂`**:
  `∑ⱼ ⟨U_{1−m}, ∂ⱼφ⟩ⱼ = −a_m φ(0)`, with the bivector part above, `∂ U_{1−m} = −a_m δ`, so
  `−U_{1−m}/a_m = ω̄/(a_m r^{m−1})` is the fundamental solution of `∂`;
* `sum_radialFinitePart_coordDeriv_coordDeriv`, `radialFinitePart_hessianTrace` — **the
  fundamental solution of `Δ`**: `⟨T_{2−m}, Δφ⟩ = (2 − m) a_m φ(0)`, the source's
  `∂² T_{−m+2} = a_m (m − 2) δ`, with `Δ = hessianTrace`;
* `radialFinitePart_coord_mul` — `yⱼ T_s = U_{s+1,j}` for `s > −m`: `⟨T_s, xⱼφ⟩ = ⟨U_{s+1}, φ⟩ⱼ`.

Two printed forms fail: [BDKS05, Remark 5.5]'s `U_λ ∂ = (m − 1 − λ)T_{λ−1}` at `λ = 1`
(`exists_sum_radialFinitePartCoord_coordDeriv_ne_printed`), and [Bra24b, Example 1]'s `−2i` in the
Fourier images of `∂T_λ` and `2πi y F[T_λ]`, for `−m < λ < 0`
(`exists_radialFinitePartCoord_ne_printedFourierDirac`).

The rules hold for `s + m − 1` off `{0, −1, −2, …}`, the hypotheses of the derivative rule of
`ClassicalAnalysis/DistributionTheory/FinitePart.lean` (the source's `λ ≠ −m − 2l` excludes only the genuine poles; the
removable ones are not treated here).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace ClassicalAnalysis

variable {m : ℕ} {φ : EuclideanPoint m → ℝ}

theorem hasCompactSupport_coordDeriv (hcs : HasCompactSupport φ) (j : Fin m) :
    HasCompactSupport (coordDeriv j φ) :=
  hcs.fderiv_apply (𝕜 := ℝ) _

/-- `Dφ(x)(v) = ∑ⱼ vⱼ ∂ⱼφ(x)`. -/
theorem fderiv_apply_eq_sum_coordDeriv (φ : EuclideanPoint m → ℝ) (x v : EuclideanPoint m) :
    fderiv ℝ φ x v = ∑ j, v j * coordDeriv j φ x := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : Pi.single j (v j) = v j • (Pi.single j 1 : EuclideanPoint m) := by
    ext k
    by_cases h : k = j
    · subst h; simp
    · simp [h]
  rw [this, map_smul, smul_eq_mul, coordDeriv]

/-! ## The spherical means and the coordinate derivatives -/

/-- **The radial derivative of `M`**: `M′(r) = ∑ⱼ ∫ ωⱼ ∂ⱼφ(rω) dσ`. -/
theorem hasDerivAt_sphereIntegralRadial (hφ : ContDiff ℝ ∞ φ) (r : ℝ) :
    HasDerivAt (sphereIntegralRadial m φ)
      (∑ j, sphereIntegralRadialCoord m j (coordDeriv j φ) r) r := by
  have hd := hasDerivAt_sphereIntegral (n := m)
    (K := fun t w => φ (t • euclideanSpaceEquiv m w))
    (K' := fun t w => fderiv ℝ φ (t • euclideanSpaceEquiv m w) (euclideanSpaceEquiv m w))
    (t₀ := r) one_pos (fun t _ => by fun_prop) ?_ (fun t _ w => ?_)
  · have heq : ∀ w : unitSphere m, fderiv ℝ φ (r • euclideanSpaceEquiv m w)
        (euclideanSpaceEquiv m w) = ∑ j, (w : EuclideanSpace ℝ (Fin m)) j *
          coordDeriv j φ (r • euclideanSpaceEquiv m w) := fun w => by
      rw [fderiv_apply_eq_sum_coordDeriv]
      simp only [euclideanSpaceEquiv_apply_coord]
    simp only [heq] at hd
    rw [integral_finsetSum _ fun j _ => integrable_sphereMeasure_of_continuous (by
      have := (contDiff_coordDeriv hφ j).continuous
      fun_prop)] at hd
    exact hd
  · exact (Continuous.clm_apply ((hφ.continuous_fderiv (by simp)).comp (by fun_prop))
      (by fun_prop)).continuousOn
  · have := ((hφ.differentiable (by simp)) (t • euclideanSpaceEquiv m w)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).smul_const (euclideanSpaceEquiv m w))
    rw [one_smul] at this
    exact this

/-- **The scalar part of [BDKS05, Proposition 3.4 (iii)]** at `p = 0`:
`r ∑ⱼ ∫ ωⱼ ∂ⱼφ(rω) dσ = r (d/dr) ∫ φ(rω) dσ`. -/
theorem mul_sum_sphereIntegralRadialCoord_coordDeriv (hφ : ContDiff ℝ ∞ φ) (r : ℝ) :
    r * ∑ j, sphereIntegralRadialCoord m j (coordDeriv j φ) r =
      r * deriv (sphereIntegralRadial m φ) r := by
  rw [(hasDerivAt_sphereIntegralRadial hφ r).deriv]

/-- **The angular derivatives integrate to zero**: `∫ ωₖ ∂ⱼφ(rω) dσ = ∫ ωⱼ ∂ₖφ(rω) dσ`. -/
theorem sphereIntegralRadialCoord_coordDeriv_comm (hφ : ContDiff ℝ ∞ φ) (j k : Fin m) (r : ℝ) :
    sphereIntegralRadialCoord m k (coordDeriv j φ) r =
      sphereIntegralRadialCoord m j (coordDeriv k φ) r := by
  rcases eq_or_ne k j with rfl | hkj
  · rfl
  set ψ : EuclideanSpace ℝ (Fin m) → ℝ := fun y => φ (euclideanSpaceEquiv m y) with hψ
  have hψd : ContDiff ℝ ∞ ψ := hφ.comp (euclideanSpaceEquiv m).contDiff
  have hfd : ∀ y v, fderiv ℝ ψ y v = fderiv ℝ φ (euclideanSpaceEquiv m y) (euclideanSpaceEquiv m v) :=
    fun y v => by
      rw [hψ, fderiv_fun_comp y ((hφ.differentiable (by simp)) _)
        (euclideanSpaceEquiv m).differentiableAt]
      simp [ContinuousLinearEquiv.fderiv]
  have hz := integral_fderiv_angularField_eq_zero (n := m) (h := ψ) isOpen_univ
    (hψd.contDiffOn.of_le (by simp)) (r := r) (fun _ => mem_univ _) hkj
  have hpt : ∀ w : unitSphere m, fderiv ℝ ψ (r • (w : EuclideanSpace ℝ (Fin m)))
      (angularField k j (r • (w : EuclideanSpace ℝ (Fin m)))) =
      r * ((w : EuclideanSpace ℝ (Fin m)) k * coordDeriv j φ (r • euclideanSpaceEquiv m w) -
        (w : EuclideanSpace ℝ (Fin m)) j * coordDeriv k φ (r • euclideanSpaceEquiv m w)) :=
    fun w => by
      simp only [hfd, angularField, map_sub, map_smul, euclideanSpaceEquiv_single, PiLp.smul_apply,
        smul_eq_mul, coordDeriv]
      ring
  simp only [hpt] at hz
  have hi : ∀ (a b : Fin m), Integrable (fun w : unitSphere m =>
      (w : EuclideanSpace ℝ (Fin m)) a * coordDeriv b φ (r • euclideanSpaceEquiv m w))
      (sphereMeasure m) := fun a b => integrable_sphereMeasure_of_continuous (by
    have := (contDiff_coordDeriv hφ b).continuous
    fun_prop)
  rw [integral_const_mul, integral_sub (hi k j) (hi j k)] at hz
  rcases eq_or_ne r 0 with rfl | hr
  · -- at `r = 0` both are `∂φ(0) ∫ ω = 0`
    have h0 : ∀ a : Fin m, ∫ w : unitSphere m, (w : EuclideanSpace ℝ (Fin m)) a ∂sphereMeasure m = 0 :=
      fun a => integral_sphere_clm_eq_zero (EuclideanSpace.proj a)
    simp only [sphereIntegralRadialCoord, zero_smul, integral_mul_const, h0, zero_mul]
  · have := (mul_eq_zero.1 hz).resolve_left hr
    simpa [sphereIntegralRadialCoord, sub_eq_zero] using this

/-- **The flux identity**: for `r > 0`,
`r ∫ ∂ⱼφ(rω) dσ = r (d/dr) ∫ ωⱼ φ(rω) dσ + (m − 1) ∫ ωⱼ φ(rω) dσ` [BDKS05, Proposition 3.4 (ii)
at `p = 0`, times `r`]. -/
theorem mul_sphereIntegralRadial_coordDeriv (hm : 0 < m) (hφ : ContDiff ℝ ∞ φ) (j : Fin m)
    {r : ℝ} (hr : 0 < r) :
    r * sphereIntegralRadial m (coordDeriv j φ) r =
      r * deriv (sphereIntegralRadialCoord m j φ) r +
        ((m : ℝ) - 1) * sphereIntegralRadialCoord m j φ r := by
  set ψ : EuclideanSpace ℝ (Fin m) → ℝ := fun y => φ (euclideanSpaceEquiv m y) with hψ
  have hψd : ContDiff ℝ ∞ ψ := hφ.comp (euclideanSpaceEquiv m).contDiff
  set F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ :=
    fun y => ψ y • EuclideanSpace.proj j with hF
  have hFd : ContDiff ℝ ∞ F := hψd.smul contDiff_const
  have hdiv : ∀ x, ballDiv F x = coordDeriv j φ (euclideanSpaceEquiv m x) := fun x => by
    have hFx : HasFDerivAt F ((fderiv ℝ ψ x).smulRight (EuclideanSpace.proj j)) x :=
      ((hψd.differentiable (by simp)) x).hasFDerivAt.smul_const
        (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)
    rw [ballDiv, Finset.sum_eq_single j]
    · rw [hFx.fderiv]
      simp only [ContinuousLinearMap.smulRight_apply, coordDeriv, hψ]
      rw [fderiv_fun_comp x ((hφ.differentiable (by simp)) _)
        (euclideanSpaceEquiv m).differentiableAt]
      simp [euclideanSpaceEquiv_single, ContinuousLinearEquiv.fderiv]
    · intro i _ hij
      rw [hFx.fderiv]
      simp [hij]
    · simp
  have hflux := hasDerivAt_sphereFlux hm isOpen_univ (hFd.of_le (by simp)).contDiffOn
    (a := r / 2) (b := 2 * r) (half_pos hr) ⟨half_lt_self hr, by linarith⟩
    (fun _ _ => mem_univ _)
  have hfun : sphereFlux F = fun t => t ^ (m - 1) * sphereIntegralRadialCoord m j φ t := by
    funext t
    rw [sphereFlux, sphereIntegralRadialCoord, ← integral_const_mul]
    congr 1
    funext w
    show t ^ (m - 1) * (φ (euclideanSpaceEquiv m (t • (w : EuclideanSpace ℝ (Fin m)))) *
      (w : EuclideanSpace ℝ (Fin m)) j) = _
    rw [map_smul]
    ring
  simp only [hdiv, map_smul] at hflux
  rw [hfun] at hflux
  have hh : DifferentiableAt ℝ (sphereIntegralRadialCoord m j φ) r :=
    ((contDiff_sphereIntegralRadialCoord hφ j).differentiable (by simp)) r
  have h2 := (hasDerivAt_pow (m - 1) r).mul hh.hasDerivAt
  have heq := hflux.unique h2
  simp only [smul_eq_mul] at heq
  change r ^ (m - 1) * sphereIntegralRadial m (coordDeriv j φ) r = _ at heq
  have hcast : (m : ℝ) - 1 = ((m - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub hm]; simp
  rw [hcast]
  generalize m - 1 = k at heq ⊢
  rcases k with _ | k
  · simp at heq ⊢
    exact Or.inl heq
  · refine mul_left_cancel₀ (pow_ne_zero k hr.ne') ?_
    simp only [Nat.add_sub_cancel] at heq
    push_cast at heq ⊢
    linear_combination heq

/-! ## The Dirac operator on `T_s` and `U_s` -/

/-- The two strip indices of the derivative rule. -/
theorem finitePartIndex_pair {N : ℕ} {μ : ℝ} (h1 : -(N : ℝ) < μ) (h2 : N = 0 ∨ μ < -(N : ℝ) + 1) :
    finitePartIndex μ = N - 1 ∧ finitePartIndex (μ - 1) = N := by
  rcases h2 with h2 | h2
  · subst h2
    exact ⟨finitePartIndex_of_lt (by simp at h1; linarith),
      finitePartIndex_of_lt (by simp at h1; linarith)⟩
  · rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0
      exact ⟨finitePartIndex_of_lt (by simp at h1; linarith),
        finitePartIndex_of_lt (by simp at h1; linarith)⟩
    · refine ⟨finitePartIndex_of_strip ?_ ?_, finitePartIndex_of_strip (by linarith) (by linarith)⟩
      · rw [Nat.cast_sub h0]; push_cast; linarith
      · rw [Nat.cast_sub h0]; push_cast; linarith

variable (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
include hφ hcs

/-- **`∂ⱼ T_s = s U_{s−1,j}`** [BDKS05, Proposition 4.2 (i) at `p = 0`]:
`−⟨T_s, ∂ⱼφ⟩ = s ⟨U_{s−1}, φ⟩ⱼ`, for `−N < s + m − 1 < −N + 1` (or `N = 0`, `s + m − 1 > 0`). -/
theorem neg_radialFinitePart_coordDeriv (j : Fin m) {N : ℕ} {s : ℝ}
    (h1 : -(N : ℝ) < s + m - 1) (h2 : N = 0 ∨ s + m - 1 < -(N : ℝ) + 1) :
    -radialFinitePart m s (coordDeriv j φ) = s * radialFinitePartCoord m j (s - 1) φ := by
  have hm : 0 < m := Nat.pos_of_ne_zero fun h => by subst h; exact Fin.elim0 j
  obtain ⟨hi1, hi2⟩ := finitePartIndex_pair h1 h2
  set μ := s + (m : ℝ) - 1 with hμ
  set h := sphereIntegralRadialCoord m j φ with hh
  have hhd : ContDiff ℝ ∞ h := contDiff_sphereIntegralRadialCoord hφ j
  have hhc : HasCompactSupport h := hasCompactSupport_sphereIntegralRadialCoord hcs j
  have hdd : ContDiff ℝ ∞ (deriv h) := (contDiff_infty_iff_deriv.1 hhd).2
  set g := sphereIntegralRadial m (coordDeriv j φ) with hg
  have hgd : ContDiff ℝ ∞ g := contDiff_sphereIntegralRadial (contDiff_coordDeriv hφ j)
  have hstrip1 : -(N : ℝ) - 1 < μ - 1 := by linarith
  have hstrip2 : N = 0 ∨ μ - 1 < -(N : ℝ) := h2.imp id fun h => by linarith
  have hU : radialFinitePartCoord m j (s - 1) φ = finitePart N (μ - 1) h := by
    rw [radialFinitePartCoord, show s - 1 + (m : ℝ) - 1 = μ - 1 by rw [hμ]; ring, hi2]
  have hT : radialFinitePart m s (coordDeriv j φ) = finitePart (N - 1) μ g := by
    rw [radialFinitePart, ← hμ, hi1]
  -- `⟨Fp r^μ, g⟩ = ⟨Fp r^{μ−1}, r g⟩ = ⟨Fp r^{μ−1}, r h′ + (m − 1) h⟩`
  have step1 : finitePart (N - 1) μ g = finitePart N (μ - 1) (fun x => x * g x) := by
    rw [finitePart_mul_id hgd, sub_add_cancel]
  have step2 : finitePart N (μ - 1) (fun x => x * g x) =
      finitePart N (μ - 1) (fun x => x * deriv h x + ((m : ℝ) - 1) * h x) :=
    finitePart_congr_Ioi (contDiff_id.mul hgd) ((contDiff_id.mul hdd).add (contDiff_const.mul hhd))
      (fun x hx => mul_sphereIntegralRadial_coordDeriv hm hφ j hx) N (μ - 1)
  have hxd : ContDiff ℝ ∞ (fun x => x * deriv h x) := contDiff_id.mul hdd
  have hch : ContDiff ℝ ∞ (fun x => ((m : ℝ) - 1) * h x) := contDiff_const.mul hhd
  have step3 : finitePart N (μ - 1) (fun x => x * deriv h x + ((m : ℝ) - 1) * h x) =
      finitePart (N - 1) μ (deriv h) + ((m : ℝ) - 1) * finitePart N (μ - 1) h := by
    rw [finitePart_add hxd (hhc.deriv.mul_left) hch hhc.mul_left hstrip1 hstrip2,
      finitePart_mul_id hdd, sub_add_cancel, finitePart_const_mul hhd]
  have step4 := finitePart_deriv hhd hhc (N := N) (μ := μ) h1 h2
  rw [hT, hU, step1, step2, step3]
  linear_combination step4

/-- **The scalar part of `∂U_s = −(s + m − 1) T_{s−1}`** [BDKS05, Proposition 4.2 (ii) at
`p = 0`]: `∑ⱼ ⟨U_s, ∂ⱼφ⟩ⱼ = −(s + m − 1) ⟨T_{s−1}, φ⟩`, for `−N < s + m − 1 < −N + 1` (or
`N = 0`, `s + m − 1 > 0`). -/
theorem neg_sum_radialFinitePartCoord_coordDeriv {N : ℕ} {s : ℝ}
    (h1 : -(N : ℝ) < s + m - 1) (h2 : N = 0 ∨ s + m - 1 < -(N : ℝ) + 1) :
    ∑ j, radialFinitePartCoord m j s (coordDeriv j φ) = -((s + m - 1) * radialFinitePart m (s - 1) φ) := by
  obtain ⟨hi1, hi2⟩ := finitePartIndex_pair h1 h2
  set μ := s + (m : ℝ) - 1 with hμ
  have hMd : ContDiff ℝ ∞ (sphereIntegralRadial m φ) := contDiff_sphereIntegralRadial hφ
  have hMc : HasCompactSupport (sphereIntegralRadial m φ) := hasCompactSupport_sphereIntegralRadial hcs
  have hsum : (fun r => ∑ j, sphereIntegralRadialCoord m j (coordDeriv j φ) r) =
      deriv (sphereIntegralRadial m φ) :=
    funext fun r => ((hasDerivAt_sphereIntegralRadial hφ r).deriv).symm
  have hlin : ∑ j, radialFinitePartCoord m j s (coordDeriv j φ) =
      finitePart (N - 1) μ (deriv (sphereIntegralRadial m φ)) := by
    simp only [radialFinitePartCoord, ← hμ, hi1]
    rw [← hsum, finitePart_finsetSum _ (fun j _ => contDiff_sphereIntegralRadialCoord
      (contDiff_coordDeriv hφ j) j) (fun j _ => hasCompactSupport_sphereIntegralRadialCoord
      (hasCompactSupport_coordDeriv hcs j) j)]
    · rcases Nat.eq_zero_or_pos N with h0 | h0
      · subst h0; simp at h1 ⊢; linarith
      · rw [Nat.cast_sub h0]; push_cast; linarith
    · rcases le_or_gt N 1 with h | h
      · exact Or.inl (by omega)
      · rcases h2 with h2 | h2
        · omega
        · right; rw [Nat.cast_sub h.le]; push_cast; linarith
  have hT : radialFinitePart m (s - 1) φ = finitePart N (μ - 1) (sphereIntegralRadial m φ) := by
    rw [radialFinitePart, show s - 1 + (m : ℝ) - 1 = μ - 1 by rw [hμ]; ring, hi2]
  rw [hlin, hT]
  linear_combination -(finitePart_deriv hMd hMc (N := N) (μ := μ) h1 h2)

omit hcs in
/-- **The bivector part of `∂U_s` vanishes**: `⟨U_s, ∂ⱼφ⟩ₖ = ⟨U_s, ∂ₖφ⟩ⱼ`, for every `s`. -/
theorem radialFinitePartCoord_coordDeriv_comm (j k : Fin m) (s : ℝ) :
    radialFinitePartCoord m k s (coordDeriv j φ) = radialFinitePartCoord m j s (coordDeriv k φ) := by
  rw [radialFinitePartCoord, radialFinitePartCoord,
    funext (sphereIntegralRadialCoord_coordDeriv_comm hφ j k)]

/-- **The fundamental solution of `∂`** [BDKS05, §4, the example `(λ, p) = (−m + 1, 0)`]: the
scalar part of `∂U_{1−m}` is `−a_m δ`, `∑ⱼ ⟨U_{1−m}, ∂ⱼφ⟩ⱼ = −a_m φ(0)`, `a_m = σ(S^{m−1})`.
With `radialFinitePartCoord_coordDeriv_comm`, `∂U_{1−m} = −a_m δ`. -/
theorem sum_radialFinitePartCoord_coordDeriv_one_sub :
    ∑ j, radialFinitePartCoord m j (1 - m) (coordDeriv j φ) = -((sphereMeasure m).real univ * φ 0) := by
  have hMd : ContDiff ℝ ∞ (sphereIntegralRadial m φ) := contDiff_sphereIntegralRadial hφ
  have hMc : HasCompactSupport (sphereIntegralRadial m φ) := hasCompactSupport_sphereIntegralRadial hcs
  have hsum : (fun r => ∑ j, sphereIntegralRadialCoord m j (coordDeriv j φ) r) =
      deriv (sphereIntegralRadial m φ) :=
    funext fun r => ((hasDerivAt_sphereIntegralRadial hφ r).deriv).symm
  have hμ : (1 - (m : ℝ)) + m - 1 = 0 := by ring
  have hlin : ∑ j, radialFinitePartCoord m j (1 - m) (coordDeriv j φ) =
      finitePart 0 0 (deriv (sphereIntegralRadial m φ)) := by
    simp only [radialFinitePartCoord, hμ, finitePartIndex_of_lt (show (-1 : ℝ) < 0 by norm_num)]
    rw [← hsum, finitePart_finsetSum _ (fun j _ => contDiff_sphereIntegralRadialCoord
      (contDiff_coordDeriv hφ j) j) (fun j _ => hasCompactSupport_sphereIntegralRadialCoord
      (hasCompactSupport_coordDeriv hcs j) j) (by norm_num) (Or.inl rfl)]
  rw [hlin, finitePart]
  simp only [taylorAtZero_zero, sub_zero, Real.rpow_zero, one_mul]
  -- `∫₀^∞ M′ = −M(0)`
  have hdM : ContDiff ℝ ∞ (deriv (sphereIntegralRadial m φ)) := (contDiff_infty_iff_deriv.1 hMd).2
  have hint : IntegrableOn (deriv (sphereIntegralRadial m φ)) (Ioi 0) :=
    (hdM.continuous.integrable_of_hasCompactSupport hMc.deriv).integrableOn
  have hlim : Tendsto (sphereIntegralRadial m φ) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [sphereIntegralRadial_eventually_zero hcs] with r hr using hr.symm
  rw [integral_Ioi_of_hasDerivAt_of_tendsto (hMd.continuous.continuousWithinAt)
    (fun x _ => ((hMd.differentiable (by simp)) x).hasDerivAt) hint hlim,
    sphereIntegralRadial_zero]
  ring

/-- **The fundamental solution of `Δ`** [BDKS05, §4, the example `λ = −m + 2`]:
`⟨T_{2−m}, Δφ⟩ = ∑ⱼ ⟨T_{2−m}, ∂ⱼ∂ⱼφ⟩ = (2 − m) a_m φ(0)`, the source's
`∂² T_{−m+2} = a_m (m − 2) δ` with `∂² = −Δ`. -/
theorem sum_radialFinitePart_coordDeriv_coordDeriv :
    ∑ j, radialFinitePart m (2 - m) (coordDeriv j (coordDeriv j φ)) =
      (2 - m) * ((sphereMeasure m).real univ * φ 0) := by
  have h := fun j => neg_radialFinitePart_coordDeriv (contDiff_coordDeriv hφ j)
    (hasCompactSupport_coordDeriv hcs j) j (N := 0) (s := 2 - m) (by simp) (Or.inl rfl)
  have hs : (2 : ℝ) - m - 1 = 1 - m := by ring
  simp only [hs] at h
  have hsum := sum_radialFinitePartCoord_coordDeriv_one_sub hφ hcs
  calc ∑ j, radialFinitePart m (2 - m) (coordDeriv j (coordDeriv j φ))
      = -∑ j, (2 - m) * radialFinitePartCoord m j (1 - m) (coordDeriv j φ) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ => by rw [← h j, neg_neg]
    _ = (2 - m) * ((sphereMeasure m).real univ * φ 0) := by
        rw [← Finset.mul_sum, hsum]
        ring

/-- **The fundamental solution of `Δ`**, with the library's Laplacian `hessianTrace`:
`⟨T_{2−m}, Δφ⟩ = (2 − m) a_m φ(0)`. -/
theorem radialFinitePart_hessianTrace :
    radialFinitePart m (2 - m) (hessianTrace φ) = (2 - m) * ((sphereMeasure m).real univ * φ 0) := by
  set ψ : Fin m → EuclideanPoint m → ℝ := fun j => coordDeriv j (coordDeriv j φ) with hψ
  have hψd : ∀ j, ContDiff ℝ ∞ (ψ j) := fun j => contDiff_coordDeriv (contDiff_coordDeriv hφ j) j
  have hψc : ∀ j, HasCompactSupport (ψ j) := fun j =>
    hasCompactSupport_coordDeriv (hasCompactSupport_coordDeriv hcs j) j
  have hM : sphereIntegralRadial m (fun y => ∑ j, ψ j y) =
      fun r => ∑ j, sphereIntegralRadial m (ψ j) r := funext fun r => by
    rw [sphereIntegralRadial, integral_finsetSum _ fun j _ => integrable_sphereMeasure_of_continuous
      (by have := (hψd j).continuous; fun_prop)]
    rfl
  have hidx : finitePartIndex ((2 - (m : ℝ)) + m - 1) = 0 := finitePartIndex_of_lt (by linarith)
  rw [hessianTrace_eq_sum_coordDeriv hφ, ← sum_radialFinitePart_coordDeriv_coordDeriv hφ hcs]
  simp only [radialFinitePart, hidx]
  change finitePart 0 _ (sphereIntegralRadial m (fun y => ∑ j, ψ j y)) = _
  rw [hM, finitePart_finsetSum _ (fun j _ => contDiff_sphereIntegralRadial (hψd j))
    (fun j _ => hasCompactSupport_sphereIntegralRadial (hψc j)) (by linarith) (Or.inl rfl)]

/-- **`ΔT_s = s(s + m − 2)T_{s−2}`** for `s + m − 2 > 0`:
`⟨T_s, Δφ⟩ = s(s + m − 2)⟨T_{s−2}, φ⟩`, from `∂ⱼT_s = sU_{s−1,j}` and the scalar part of `∂U_{s−1}`. -/
theorem radialFinitePart_hessianTrace_of_pos {s : ℝ} (hs : 0 < s + m - 2) :
    radialFinitePart m s (hessianTrace φ) = s * (s + m - 2) * radialFinitePart m (s - 2) φ := by
  set ψ : Fin m → EuclideanPoint m → ℝ := fun j => coordDeriv j (coordDeriv j φ) with hψ
  have hψd : ∀ j, ContDiff ℝ ∞ (ψ j) := fun j => contDiff_coordDeriv (contDiff_coordDeriv hφ j) j
  have hψc : ∀ j, HasCompactSupport (ψ j) := fun j =>
    hasCompactSupport_coordDeriv (hasCompactSupport_coordDeriv hcs j) j
  have hM : sphereIntegralRadial m (fun y => ∑ j, ψ j y) =
      fun r => ∑ j, sphereIntegralRadial m (ψ j) r := funext fun r => by
    rw [sphereIntegralRadial, integral_finsetSum _ fun j _ => integrable_sphereMeasure_of_continuous
      (by have := (hψd j).continuous; fun_prop)]
    rfl
  have hsum : ∑ j, radialFinitePart m s (coordDeriv j (coordDeriv j φ)) =
      s * (s + m - 2) * radialFinitePart m (s - 2) φ := by
    have h := fun j => neg_radialFinitePart_coordDeriv (contDiff_coordDeriv hφ j)
      (hasCompactSupport_coordDeriv hcs j) j (N := 0) (s := s) (by push_cast; linarith) (Or.inl rfl)
    have hB := neg_sum_radialFinitePartCoord_coordDeriv hφ hcs (N := 0) (s := s - 1)
      (by push_cast; linarith) (Or.inl rfl)
    rw [show s - 1 + m - 1 = s + m - 2 by ring, show s - 1 - 1 = s - 2 by ring] at hB
    calc ∑ j, radialFinitePart m s (coordDeriv j (coordDeriv j φ))
        = -∑ j, s * radialFinitePartCoord m j (s - 1) (coordDeriv j φ) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun j _ => by rw [← h j, neg_neg]
      _ = s * (s + m - 2) * radialFinitePart m (s - 2) φ := by
          rw [← Finset.mul_sum, hB]
          ring
  have hidx : finitePartIndex (s + m - 1) = 0 := finitePartIndex_of_lt (by linarith)
  rw [hessianTrace_eq_sum_coordDeriv hφ, ← hsum]
  simp only [radialFinitePart, hidx]
  change finitePart 0 _ (sphereIntegralRadial m (fun y => ∑ j, ψ j y)) = _
  rw [hM, finitePart_finsetSum _ (fun j _ => contDiff_sphereIntegralRadial (hψd j))
    (fun j _ => hasCompactSupport_sphereIntegralRadial (hψc j)) (by linarith) (Or.inl rfl)]

theorem hasCompactSupport_hessianTrace : HasCompactSupport (hessianTrace φ) := by
  rw [hessianTrace_eq_sum_coordDeriv hφ]
  have := HasCompactSupport.finset_sum (s := Finset.univ)
    (f := fun i => coordDeriv i (coordDeriv i φ))
    fun i _ => hasCompactSupport_coordDeriv (hasCompactSupport_coordDeriv hcs i) i
  convert this using 1
  funext y
  simp [Finset.sum_apply]

theorem hasCompactSupport_hessianTrace_iterate :
    ∀ k : ℕ, HasCompactSupport (hessianTrace^[k] φ)
  | 0 => hcs
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    exact hasCompactSupport_hessianTrace (contDiff_hessianTrace_iterate hφ k)
      (hasCompactSupport_hessianTrace_iterate k)

/-- **`⟨T_{2k−m}, Δᵏφ⟩`**, `k ≥ 1`: `∏_{i<k}(2i + 2 − m) ∏_{i<k−1}(2i + 2) a_m φ(0)`, by
`ΔT_s = s(s + m − 2)T_{s−2}` down to `⟨T_{2−m}, Δφ⟩ = (2 − m)a_mφ(0)`. -/
theorem radialFinitePart_hessianTrace_iterate {k : ℕ} (hk : 1 ≤ k) :
    radialFinitePart m (2 * k - m) (hessianTrace^[k] φ) =
      (∏ i ∈ Finset.range k, (2 * ((i : ℝ) + 1) - m)) *
        (∏ i ∈ Finset.range (k - 1), (2 * ((i : ℝ) + 1))) *
        ((sphereMeasure m).real univ * φ 0) := by
  induction k, hk using Nat.le_induction with
  | base =>
    simp only [Nat.cast_one, mul_one, Function.iterate_one, Finset.prod_range_one, Nat.sub_self,
      Finset.prod_range_zero, Nat.cast_zero, zero_add]
    rw [radialFinitePart_hessianTrace hφ hcs]
  | succ k hk ih =>
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [Function.iterate_succ_apply', radialFinitePart_hessianTrace_of_pos
      (contDiff_hessianTrace_iterate hφ (k' + 1))
      (hasCompactSupport_hessianTrace_iterate hφ hcs (k' + 1))
      (by push_cast; linarith [(Nat.cast_nonneg k' : (0 : ℝ) ≤ k')]),
      show (2 * ((k' + 1 + 1 : ℕ) : ℝ) - m - 2) = 2 * ((k' + 1 : ℕ) : ℝ) - m by push_cast; ring, ih,
      Finset.prod_range_succ _ (k' + 1)]
    simp only [Nat.add_sub_cancel]
    rw [Finset.prod_range_succ (fun i : ℕ => 2 * ((i : ℝ) + 1)) k']
    push_cast
    ring

omit hφ hcs in
private theorem prod_sub_eq_neg_one_pow_mul (m l : ℕ) :
    ∏ i ∈ Finset.range l, (2 * ((i : ℝ) + 1) - m) =
      (-1) ^ l * ∏ i ∈ Finset.range l, ((m : ℝ) - 2 * ((i : ℝ) + 1)) := by
  rw [show ((-1 : ℝ)) ^ l = ∏ _i ∈ Finset.range l, (-1 : ℝ) by simp, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by ring

omit hφ hcs in
private theorem prod_sub_ne_zero {m l : ℕ} (hlm : 2 * l < m) :
    ∏ i ∈ Finset.range l, ((m : ℝ) - 2 * ((i : ℝ) + 1)) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i hi => by
    have hi' := Finset.mem_range.mp hi
    have : 2 * ((i : ℝ) + 1) < m := by exact_mod_cast (by omega : 2 * (i + 1) < m)
    exact (sub_pos.mpr this).ne'

omit hφ hcs in
private theorem prod_two_ne_zero (l : ℕ) : ∏ i ∈ Finset.range l, (2 * ((i : ℝ) + 1)) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => by positivity

/-- **The fundamental solution of `Δˡ`** [BDKS05, Example 4.4, p. 67, the even powers]: for
`1 ≤ l`, `2l < m`, `∂^{2l}((1/(2l − 2)) ⋯ (1/2)(1/a_m)(1/(m − 2)) ⋯ (1/(m − 2l)) T_{2l−m}) = δ`,
on test functions `⟨∂^{2l}T, φ⟩ = ⟨T, (−Δ)ˡφ⟩`. -/
theorem prod_mul_radialFinitePart_hessianTrace_iterate {l : ℕ} (hl : 1 ≤ l) (hlm : 2 * l < m) :
    (∏ i ∈ Finset.range (l - 1), (1 / (2 * ((i : ℝ) + 1)))) * (1 / (sphereMeasure m).real univ) *
        (∏ i ∈ Finset.range l, (1 / ((m : ℝ) - 2 * ((i : ℝ) + 1)))) *
        ((-1) ^ l * radialFinitePart m (2 * l - m) (hessianTrace^[l] φ)) =
      φ 0 := by
  have ha : (sphereMeasure m).real univ ≠ 0 := (sphereMeasure_real_univ_pos (by omega)).ne'
  have hR := prod_sub_ne_zero hlm
  have hQ := prod_two_ne_zero (l - 1)
  have h1 : ((-1 : ℝ) ^ l) * (-1) ^ l = 1 := by rw [← mul_pow]; simp
  rw [radialFinitePart_hessianTrace_iterate hφ hcs hl, prod_sub_eq_neg_one_pow_mul]
  simp only [one_div, Finset.prod_inv_distrib]
  calc _ = ((-1 : ℝ) ^ l * (-1) ^ l) *
        ((∏ i ∈ Finset.range (l - 1), (2 * ((i : ℝ) + 1)))⁻¹ *
          ∏ i ∈ Finset.range (l - 1), (2 * ((i : ℝ) + 1))) *
        (((sphereMeasure m).real univ)⁻¹ * (sphereMeasure m).real univ) *
        ((∏ i ∈ Finset.range l, ((m : ℝ) - 2 * ((i : ℝ) + 1)))⁻¹ *
          ∏ i ∈ Finset.range l, ((m : ℝ) - 2 * ((i : ℝ) + 1))) * φ 0 := by ring
    _ = φ 0 := by rw [h1, inv_mul_cancel₀ hQ, inv_mul_cancel₀ ha, inv_mul_cancel₀ hR]; ring

/-- **The fundamental solution of `∂^{2l+1}`** [BDKS05, Example 4.4, p. 67, the odd powers]: for
`2l + 1 < m`, `∂^{2l+1}(−(1/(2l)) ⋯ (1/2)(1/a_m)(1/(m − 2)) ⋯ (1/(m − 2l)) U_{2l+1−m}) = δ`, on test
functions the scalar part `∑ⱼ⟨U_{2l+1−m}, ∂ⱼ(−Δ)ˡφ⟩ⱼ`. -/
theorem prod_mul_sum_radialFinitePartCoord_coordDeriv_hessianTrace_iterate {l : ℕ}
    (hlm : 2 * l + 1 < m) :
    -((∏ i ∈ Finset.range l, (1 / (2 * ((i : ℝ) + 1)))) * (1 / (sphereMeasure m).real univ) *
          (∏ i ∈ Finset.range l, (1 / ((m : ℝ) - 2 * ((i : ℝ) + 1))))) *
        ((-1) ^ l * ∑ j, radialFinitePartCoord m j (2 * l + 1 - m)
          (coordDeriv j (hessianTrace^[l] φ))) =
      φ 0 := by
  have ha : (sphereMeasure m).real univ ≠ 0 := (sphereMeasure_real_univ_pos (by omega)).ne'
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp only [Finset.range_zero, Finset.prod_empty, pow_zero, Function.iterate_zero, id,
      Nat.cast_zero, mul_zero, zero_add, one_mul, mul_one]
    rw [sum_radialFinitePartCoord_coordDeriv_one_sub hφ hcs]
    field_simp
  obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
  have hB := neg_sum_radialFinitePartCoord_coordDeriv (contDiff_hessianTrace_iterate hφ (l' + 1))
    (hasCompactSupport_hessianTrace_iterate hφ hcs (l' + 1)) (N := 0)
    (s := 2 * ((l' + 1 : ℕ) : ℝ) + 1 - m)
    (by push_cast; linarith [(Nat.cast_nonneg l' : (0 : ℝ) ≤ l')]) (Or.inl rfl)
  rw [show (2 * ((l' + 1 : ℕ) : ℝ) + 1 - m + m - 1) = 2 * ((l' + 1 : ℕ) : ℝ) by ring,
    show (2 * ((l' + 1 : ℕ) : ℝ) + 1 - m - 1) = 2 * ((l' + 1 : ℕ) : ℝ) - m by ring] at hB
  have heven := prod_mul_radialFinitePart_hessianTrace_iterate hφ hcs (l := l' + 1) (by omega)
    (by omega)
  rw [hB, ← heven, Finset.prod_range_succ (fun i : ℕ => 1 / (2 * ((i : ℝ) + 1))) l']
  simp only [Nat.add_sub_cancel]
  have hl0 : (2 * ((l' : ℝ) + 1)) ≠ 0 := by positivity
  push_cast
  field_simp

omit hφ hcs in
/-- **The printed `U_λ ∂` at `p = 0` fails** [BDKS05, Remark 5.5, p. 72, with Proposition 4.2 (ii),
p. 66]: `U_{λ,0} ∂ = (m − 2)T_{λ−1} + (λ − 1)W_{λ−1,0}` with `W_{λ−1,0} = −T_{λ−1}` gives
`(m − 1 − λ)T_{λ−1}` for the scalar part `∑ⱼ ⟨U_λ, ∂ⱼφ⟩ⱼ`, which is `−(λ + m − 1)⟨T_{λ−1}, φ⟩`
(`neg_sum_radialFinitePartCoord_coordDeriv`); at `λ = 1`, `m ≥ 2`, a bump `φ ≥ 0` separates them. -/
theorem exists_sum_radialFinitePartCoord_coordDeriv_ne_printed (hm : 2 ≤ m) :
    ∃ φ : EuclideanPoint m → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      ∑ j, radialFinitePartCoord m j 1 (coordDeriv j φ) ≠
        ((m : ℝ) - 1 - 1) * radialFinitePart m (1 - 1) φ := by
  let b : ContDiffBump (0 : EuclideanPoint m) := ⟨1, 2, one_pos, one_lt_two⟩
  refine ⟨b, b.contDiff, b.hasCompactSupport, fun h => ?_⟩
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  rw [neg_sum_radialFinitePartCoord_coordDeriv b.contDiff b.hasCompactSupport (N := 0)
    (by linarith) (Or.inl rfl), sub_self,
    radialFinitePart_eq_integral (by omega) b.contDiff b.hasCompactSupport (by linarith)] at h
  simp only [Real.rpow_zero, one_mul] at h
  have hpos : 0 < ∫ y, b y := b.integral_pos
  nlinarith

/-- **`yⱼ T_s = U_{s+1,j}`** for `s > −m` [Bra24b, Example 1, p. 7]: `⟨T_s, xⱼφ⟩ = ⟨U_{s+1}, φ⟩ⱼ`,
both being integrals against `|y|^s yⱼ = (yⱼ/|y|)|y|^{s+1}`. -/
theorem radialFinitePart_coord_mul (hm : 0 < m) (j : Fin m) {s : ℝ} (hs : -(m : ℝ) < s) :
    radialFinitePart m s (fun x => x j * φ x) = radialFinitePartCoord m j (s + 1) φ := by
  rw [radialFinitePart_eq_integral hm ((contDiff_apply ℝ (fun _ : Fin m => ℝ) j).mul hφ)
      hcs.mul_left hs,
    radialFinitePartCoord_eq_integral hm hφ hcs j (by linarith)]
  congr 1
  funext y
  rcases (Real.sqrt_nonneg (euclideanNormSq y)).eq_or_lt with h0 | hpos
  · have hj : y j = 0 := abs_nonpos_iff.1 ((abs_apply_le_euclideanNorm y j).trans h0.symm.le)
    simp [hj]
  · change 0 < euclideanNorm y at hpos
    rw [Real.rpow_add hpos, Real.rpow_one]
    field_simp

omit hφ hcs in
/-- `U_s ≠ 0` for `s > −m`: a bump `φ ≥ 0` on the ball of radius `2` about `3e₀` has
`⟨U_s, φ⟩₀ = ∫ (y₀/|y|)|y|^s φ(y) dy > 0`, as `y₀ > 1` there. -/
theorem exists_radialFinitePartCoord_pos (hm : 0 < m) {s : ℝ} (hs : -(m : ℝ) < s) :
    ∃ φ : EuclideanPoint m → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      0 < radialFinitePartCoord m ⟨0, hm⟩ s φ := by
  set j : Fin m := ⟨0, hm⟩
  let b : ContDiffBump (Pi.single j 3 : EuclideanPoint m) := ⟨1, 2, one_pos, one_lt_two⟩
  refine ⟨b, b.contDiff, b.hasCompactSupport, ?_⟩
  rw [radialFinitePartCoord_eq_integral hm b.contDiff b.hasCompactSupport j hs]
  have hball : ∀ y ∈ Metric.ball (Pi.single j 3 : EuclideanPoint m) 2, 1 < y j := by
    intro y hy
    have h := (norm_le_pi_norm (y - Pi.single j 3) j).trans_lt
      (by rw [← dist_eq_norm]; exact Metric.mem_ball.1 hy)
    simp only [Pi.sub_apply, Pi.single_eq_same, Real.norm_eq_abs] at h
    have := abs_lt.1 h
    linarith [this.1]
  have hnn : ∀ y, 0 ≤ y j / euclideanNorm y * (euclideanNorm y ^ s * b y) := by
    intro y
    by_cases hy : y ∈ Metric.ball (Pi.single j 3 : EuclideanPoint m) 2
    · have := hball y hy
      have h0 : 0 ≤ euclideanNorm y := Real.sqrt_nonneg _
      have := b.nonneg (x := y)
      positivity
    · rw [← b.support_eq] at hy
      simp [Function.notMem_support.1 hy]
  rw [integral_pos_iff_support_of_nonneg hnn
    ((integrable_euclideanNorm_rpow_mul hm b.contDiff b.hasCompactSupport hs).mono ?_ ?_)]
  · refine lt_of_lt_of_le
      (Metric.measure_ball_pos volume (Pi.single j 3 : EuclideanPoint m) two_pos)
      (measure_mono fun y (hy : y ∈ Metric.ball _ 2) => ?_)
    have h1 := hball y hy
    have hb : 0 < b y := b.pos_of_mem_ball hy
    have hpos : 0 < euclideanNorm y :=
      lt_of_lt_of_le (by linarith) ((le_abs_self _).trans (abs_apply_le_euclideanNorm y j))
    exact (by positivity : 0 < y j / euclideanNorm y * (euclideanNorm y ^ s * b y)).ne'
  · refine AEStronglyMeasurable.mul ?_
      (integrable_euclideanNorm_rpow_mul hm b.contDiff b.hasCompactSupport hs).aestronglyMeasurable
    refine (Measurable.div (measurable_pi_apply j) ?_).aestronglyMeasurable
    unfold euclideanNorm euclideanNormSq
    fun_prop
  · refine Eventually.of_forall fun y => ?_
    rw [norm_mul]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    have h0 : 0 ≤ euclideanNorm y := Real.sqrt_nonneg _
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg h0]
    exact div_le_one_of_le₀ (abs_apply_le_euclideanNorm y j) h0

omit hφ hcs in
/-- **The printed Fourier symbol of `∂` on `T_λ` fails** [Bra24b, Example 1, pp. 6–7]: for
`−m < λ < 0`, the printed `λ(−i)π^{−λ+1−m/2} Γ((λ+m)/2)/Γ((−λ+2)/2) U_{−λ+1−m} =
2(−i)π^{−λ+1−m/2} Γ((λ+m)/2)/Γ(−λ/2) U_{−λ+1−m}` and
`2πi y π^{−λ−m/2} Γ((λ+m)/2)/Γ(−λ/2) T_{−λ−m} = −2iπ^{−λ+1−m/2} Γ((λ+m)/2)/Γ(−λ/2) U_{−λ+1−m}`
both fail, in the coordinate `j = 0`, on the bump of `exists_radialFinitePartCoord_pos`: by
`λ/Γ((2 − λ)/2) = −2/Γ(−λ/2)` and `yⱼ T_{−λ−m} = U_{−λ+1−m,j}` (`radialFinitePart_coord_mul`),
each left side is `+2i π^{−λ+1−m/2} Γ((λ+m)/2)/Γ(−λ/2) ⟨U_{−λ+1−m}, φ⟩₀ ≠ 0`, the right side
its negative. -/
theorem exists_radialFinitePartCoord_ne_printedFourierDirac {l : ℝ} (hl : l < 0)
    (hlm : -(m : ℝ) < l) :
    ∃ (j : Fin m) (φ : EuclideanPoint m → ℝ), ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      (l : ℂ) * (-Complex.I) * ((Real.pi ^ (-l + 1 - m / 2) * Real.Gamma ((l + m) / 2) /
          Real.Gamma ((-l + 2) / 2) : ℝ) : ℂ) * (radialFinitePartCoord m j (-l + 1 - m) φ : ℂ) ≠
        2 * (-Complex.I) * ((Real.pi ^ (-l + 1 - m / 2) * Real.Gamma ((l + m) / 2) /
          Real.Gamma (-l / 2) : ℝ) : ℂ) * (radialFinitePartCoord m j (-l + 1 - m) φ : ℂ) ∧
      2 * (Real.pi : ℂ) * Complex.I * ((Real.pi ^ (-l - m / 2) * Real.Gamma ((l + m) / 2) /
          Real.Gamma (-l / 2) : ℝ) : ℂ) * (radialFinitePart m (-l - m) (fun x => x j * φ x) : ℂ) ≠
        -2 * Complex.I * ((Real.pi ^ (-l + 1 - m / 2) * Real.Gamma ((l + m) / 2) /
          Real.Gamma (-l / 2) : ℝ) : ℂ) * (radialFinitePartCoord m j (-l + 1 - m) φ : ℂ) := by
  have hm : 0 < m := by exact_mod_cast (by linarith : (0 : ℝ) < m)
  obtain ⟨φ, hφ, hcs, hpos⟩ := exists_radialFinitePartCoord_pos hm (s := -l + 1 - m) (by linarith)
  refine ⟨⟨0, hm⟩, φ, hφ, hcs, ?_, ?_⟩
  · set u := radialFinitePartCoord m ⟨0, hm⟩ (-l + 1 - m) φ
    have hΓ : 0 < Real.Gamma (-l / 2) := Real.Gamma_pos_of_pos (by linarith)
    have hB : 0 < Real.pi ^ (-l + 1 - m / 2) * Real.Gamma ((l + m) / 2) / Real.Gamma (-l / 2) :=
      div_pos (mul_pos (Real.rpow_pos_of_pos Real.pi_pos _)
        (Real.Gamma_pos_of_pos (by linarith))) hΓ
    have hrec : ((Real.pi ^ (-l + 1 - m / 2) * Real.Gamma ((l + m) / 2) /
        Real.Gamma ((-l + 2) / 2) : ℝ) : ℂ) * l = -2 * ((Real.pi ^ (-l + 1 - m / 2) *
          Real.Gamma ((l + m) / 2) / Real.Gamma (-l / 2) : ℝ) : ℂ) := by
      rw [show (-l + 2) / 2 = -l / 2 + 1 by ring, Real.Gamma_add_one (by linarith)]
      have hl0 : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hl.ne
      have hΓc : (Real.Gamma (-l / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hΓ.ne'
      push_cast
      field_simp
    intro h
    have h0 : 4 * Complex.I * ((Real.pi ^ (-l + 1 - m / 2) * Real.Gamma ((l + m) / 2) /
        Real.Gamma (-l / 2) : ℝ) : ℂ) * (u : ℂ) = 0 := by
      linear_combination h + (Complex.I * u) * hrec
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.2 hB.ne')) (Complex.ofReal_ne_zero.2 hpos.ne') h0
  · rw [radialFinitePart_coord_mul hφ hcs hm _ (by linarith),
      show -l - (m : ℝ) + 1 = -l + 1 - m by ring,
      show -l + 1 - (m : ℝ) / 2 = (-l - m / 2) + 1 by ring, Real.rpow_add_one Real.pi_ne_zero]
    set u := radialFinitePartCoord m ⟨0, hm⟩ (-l + 1 - m) φ
    have hB : 0 < Real.pi ^ (-l - m / 2) * Real.Gamma ((l + m) / 2) / Real.Gamma (-l / 2) :=
      div_pos (mul_pos (Real.rpow_pos_of_pos Real.pi_pos _)
        (Real.Gamma_pos_of_pos (by linarith))) (Real.Gamma_pos_of_pos (by linarith))
    intro h
    have h0 : 4 * (Real.pi : ℂ) * Complex.I * ((Real.pi ^ (-l - m / 2) *
        Real.Gamma ((l + m) / 2) / Real.Gamma (-l / 2) : ℝ) : ℂ) * (u : ℂ) = 0 := by
      push_cast at h ⊢
      linear_combination h
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0)
      (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)) Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.2 hB.ne')) (Complex.ofReal_ne_zero.2 hpos.ne') h0

end ClassicalAnalysis
