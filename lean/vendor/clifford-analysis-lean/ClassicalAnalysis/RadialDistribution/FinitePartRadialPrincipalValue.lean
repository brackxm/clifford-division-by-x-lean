/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Sphere.SphereIntegralRadialCoordTaylor

/-!
# `U_{−m}` as a principal value

At `s = −m` the coordinates of `U_s = ω Fp r^s` sit at `μ = s + m − 1 = −1`, the edge of the strip
`−2 < μ < −1` of `Fp x₊^μ`; there the subtracted Taylor term `Σ¹ⱼ[φ](0)` vanishes, since the
coordinate mean `Σ¹ⱼ[φ](r) = ∫ ωⱼ φ(rω) dσ` is odd. So `⟨U_{−m}, φ⟩ⱼ = ∫₀^∞ r⁻¹ Σ¹ⱼ[φ](r) dr`, and
in polar coordinates the integral over `|x| > ε` is `∫_ε^∞ r⁻¹ Σ¹ⱼ[φ](r) dr`. Hence
`⟨U_{−m}, φ⟩ⱼ = lim_{ε→0⁺} ∫_{|x|>ε} ωⱼ φ(x)/|x|^m dV(x)`: `U_{−m} = Pv ω/r^m`
[BDKS05, Example 4.5, p. 68, at `p = 0`] (`tendsto_setIntegral_coord_div_rpow_neg`).

## The argument

`r⁻¹ h(r)` is integrable on `(0, ∞)` for smooth compactly supported `h` with `h(0) = 0`: on
`(0, 1]` it is bounded by Taylor's bound `|h(r)| ≤ Cr`, beyond `1` it is a continuous compactly
supported function (`integrableOn_rpow_neg_one_mul_of_eq_zero`). The truncations converge by
dominated convergence with the bound `|r⁻¹ h(r)|`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Real Set Filter MeasureTheory Topology
open scoped ContDiff

namespace ClassicalAnalysis

/-- **`x⁻¹h(x)` is integrable on `(0, ∞)`** once `h` is smooth, compactly supported and
`h(0) = 0`: bounded on `(0, 1]` by Taylor's bound, continuous and compactly supported beyond. -/
theorem integrableOn_rpow_neg_one_mul_of_eq_zero {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (hc : HasCompactSupport h) (h0 : h 0 = 0) :
    IntegrableOn (fun x => x ^ (-1 : ℝ) * h x) (Ioi 0) := by
  have hcont : ContinuousOn (fun x => x ^ (-1 : ℝ) * h x) (Ioi 0) :=
    ContinuousOn.mul (fun x hx => (continuousAt_rpow_const x _
      (Or.inl (ne_of_gt hx))).continuousWithinAt) hh.continuous.continuousOn
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · obtain ⟨C, hC⟩ := exists_abs_sub_taylorAtZero_le hh 1
    have hint : IntegrableOn (fun _ : ℝ => |C|) (Ioc 0 1) := continuous_const.integrableOn_Ioc
    refine hint.mono' ((hcont.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc)
      ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun x hx => ?_))
    have hb := hC x (Ioc_subset_Icc_self hx)
    simp only [taylorAtZero, Finset.range_one, Finset.sum_singleton, iteratedDeriv_zero, h0,
      zero_div, zero_mul, sub_zero, pow_one] at hb
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (rpow_pos_of_pos hx.1 _), Real.rpow_neg_one]
    calc x⁻¹ * |h x| ≤ x⁻¹ * (C * x) := mul_le_mul_of_nonneg_left hb (inv_nonneg.2 hx.1.le)
      _ = C := by field_simp [hx.1.ne']
      _ ≤ |C| := le_abs_self C
  · have hg : Integrable (fun x : ℝ => max x 1 ^ (-1 : ℝ) * h x) := by
      refine Continuous.integrable_of_hasCompactSupport ?_ hc.mul_left
      exact ((continuous_id.max continuous_const).rpow_const fun x =>
        Or.inl (by positivity)).mul hh.continuous
    refine hg.integrableOn.congr_fun (fun x hx => ?_) measurableSet_Ioi
    dsimp only
    rw [max_eq_left (le_of_lt hx)]

variable {m : ℕ} {φ : EuclideanPoint m → ℝ}

/-- **`⟨U_{−m}, φ⟩ⱼ = ∫₀^∞ r⁻¹ Σ¹ⱼ[φ](r) dr`**: at `μ = −1` the Taylor term `Σ¹ⱼ[φ](0)` vanishes. -/
theorem radialFinitePartCoord_neg_eq_integral (j : Fin m) :
    radialFinitePartCoord m j (-(m : ℝ)) φ =
      ∫ r in Ioi 0, r ^ (-1 : ℝ) * sphereIntegralRadialCoord m j φ r := by
  have h0 : sphereIntegralRadialCoord m j φ 0 = 0 := by
    have := sphereIntegralRadialCoord_neg j φ 0
    rw [neg_zero] at this
    linarith
  have hidx : finitePartIndex (-1) = 1 := by simp [finitePartIndex]
  rw [radialFinitePartCoord, show (-(m : ℝ)) + m - 1 = -1 by ring, hidx, finitePart]
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
  simp [taylorAtZero, h0]

variable (hm : 0 < m) (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
include hm hφ hcs

/-- **The integral over `|x| > ε` in polar coordinates**: `∫_{|x|>ε} ωⱼ φ(x)/|x|^m dV(x)
= ∫₀^∞ 1_{r>ε} r⁻¹ Σ¹ⱼ[φ](r) dr`, `ε > 0`. -/
theorem setIntegral_coord_div_rpow_neg_eq {ε : ℝ} (hε : 0 < ε) (j : Fin m) :
    ∫ y in {y : EuclideanPoint m | ε < euclideanNorm y},
        y j / euclideanNorm y * (euclideanNorm y ^ (-(m : ℝ)) * φ y) =
      ∫ r in Ioi 0, (Ioi ε).indicator
        (fun r => r ^ (-1 : ℝ) * sphereIntegralRadialCoord m j φ r) r := by
  set F : EuclideanPoint m → ℝ := fun y =>
    y j / euclideanNorm y * (euclideanNorm y ^ (-(m : ℝ)) * φ y) with hF
  have hmeas : MeasurableSet {y : EuclideanPoint m | ε < euclideanNorm y} := by
    refine measurableSet_lt measurable_const ?_
    unfold euclideanNorm euclideanNormSq
    fun_prop
  have hint : Integrable ({y : EuclideanPoint m | ε < euclideanNorm y}.indicator F) := by
    have hb : Integrable fun y => ε ^ (-(m : ℝ)) * |φ y| :=
      (hφ.continuous.integrable_of_hasCompactSupport hcs).abs.const_mul _
    refine hb.mono' ?_ (Eventually.of_forall fun y => ?_)
    · refine (AEStronglyMeasurable.indicator ?_ hmeas)
      refine (Measurable.mul ?_ ?_).aestronglyMeasurable
      · refine Measurable.div (measurable_pi_apply j) ?_
        unfold euclideanNorm euclideanNormSq
        fun_prop
      · refine Measurable.mul ?_ hφ.continuous.measurable
        refine Measurable.pow_const ?_ _
        unfold euclideanNorm euclideanNormSq
        fun_prop
    · by_cases hy : ε < euclideanNorm y
      · have hy0 : 0 < euclideanNorm y := hε.trans hy
        rw [indicator_of_mem (show y ∈ {y : EuclideanPoint m | ε < euclideanNorm y} from hy),
          hF, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (rpow_pos_of_pos hy0 _),
          abs_div, abs_of_pos hy0]
        have h1 : |y j| / euclideanNorm y ≤ 1 :=
          div_le_one_of_le₀ (abs_apply_le_euclideanNorm y j) hy0.le
        have h2 : euclideanNorm y ^ (-(m : ℝ)) ≤ ε ^ (-(m : ℝ)) :=
          rpow_le_rpow_of_nonpos hε hy.le (by simp)
        calc |y j| / euclideanNorm y * (euclideanNorm y ^ (-(m : ℝ)) * |φ y|)
            ≤ 1 * (ε ^ (-(m : ℝ)) * |φ y|) :=
              mul_le_mul h1 (mul_le_mul_of_nonneg_right h2 (abs_nonneg _))
                (by positivity) zero_le_one
          _ = ε ^ (-(m : ℝ)) * |φ y| := one_mul _
      · rw [indicator_of_notMem (show y ∉ {y : EuclideanPoint m | ε < euclideanNorm y} from hy),
          norm_zero]
        positivity
  rw [← integral_indicator hmeas, integral_eq_integral_Ioi_integral_unitSphere hm hint]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr0 : (0 : ℝ) < r := hr
  by_cases hεr : ε < r
  · have hpt : ∀ w : unitSphere m,
        {y : EuclideanPoint m | ε < euclideanNorm y}.indicator F (r • euclideanSpaceEquiv m w) =
          r ^ (-(m : ℝ)) * ((w : EuclideanSpace ℝ (Fin m)) j * φ (r • euclideanSpaceEquiv m w)) :=
      fun w => by
        rw [indicator_of_mem (show r • euclideanSpaceEquiv m w ∈
            {y : EuclideanPoint m | ε < euclideanNorm y} by
          simp only [mem_ofPred_eq, euclideanNorm_smul_unitSphere, abs_of_pos hr0]; exact hεr),
          hF]
        simp only [euclideanNorm_smul_unitSphere, abs_of_pos hr0, Pi.smul_apply, smul_eq_mul,
          euclideanSpaceEquiv_apply_coord]
        rw [mul_div_cancel_left₀ _ hr0.ne']
        ring
    rw [indicator_of_mem (show r ∈ Ioi ε from hεr)]
    simp only [hpt, smul_eq_mul, integral_const_mul, sphereIntegralRadialCoord]
    rw [← mul_assoc, pow_sub_one_mul_rpow hr0 hm, show (-(m : ℝ)) + m - 1 = -1 by ring]
  · have hpt : ∀ w : unitSphere m,
        {y : EuclideanPoint m | ε < euclideanNorm y}.indicator F (r • euclideanSpaceEquiv m w) =
          0 := fun w =>
      indicator_of_notMem (by
        simp only [mem_ofPred_eq, euclideanNorm_smul_unitSphere, abs_of_pos hr0]; exact hεr) _
    rw [indicator_of_notMem (show r ∉ Ioi ε from hεr)]
    simp [hpt]

/-- **`U_{−m} = Pv ω/r^m`** [BDKS05, Example 4.5, p. 68, at `p = 0`]: in coordinates,
`⟨U_{−m}, φ⟩ⱼ = lim_{ε→0⁺} ∫_{|x|>ε} ωⱼ φ(x)/|x|^m dV(x)`. -/
theorem tendsto_setIntegral_coord_div_rpow_neg (j : Fin m) :
    Tendsto (fun ε : ℝ => ∫ y in {y : EuclideanPoint m | ε < euclideanNorm y},
        y j / euclideanNorm y * (euclideanNorm y ^ (-(m : ℝ)) * φ y))
      (𝓝[>] 0) (𝓝 (radialFinitePartCoord m j (-(m : ℝ)) φ)) := by
  set g : ℝ → ℝ := fun r => r ^ (-1 : ℝ) * sphereIntegralRadialCoord m j φ r with hg
  have hgi : IntegrableOn g (Ioi 0) := by
    have h0 : sphereIntegralRadialCoord m j φ 0 = 0 := by
      have := sphereIntegralRadialCoord_neg j φ 0
      rw [neg_zero] at this
      linarith
    exact integrableOn_rpow_neg_one_mul_of_eq_zero (contDiff_sphereIntegralRadialCoord hφ j)
      (hasCompactSupport_sphereIntegralRadialCoord hcs j) h0
  rw [radialFinitePartCoord_neg_eq_integral]
  have hlim : Tendsto (fun ε : ℝ => ∫ r in Ioi 0, (Ioi ε).indicator g r) (𝓝[>] 0)
      (𝓝 (∫ r in Ioi 0, g r)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun r => ‖g r‖) ?_ ?_ hgi.norm ?_
    · exact Eventually.of_forall fun ε =>
        (hgi.aestronglyMeasurable.indicator measurableSet_Ioi)
    · exact Eventually.of_forall fun ε => Eventually.of_forall fun r => by
        by_cases h : r ∈ Ioi ε
        · rw [indicator_of_mem h]
        · rw [indicator_of_notMem h, norm_zero]; exact norm_nonneg _
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun r hr => ?_)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < r from hr)] with ε hε
      rw [indicator_of_mem (show r ∈ Ioi ε from hε.2)]
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (setIntegral_coord_div_rpow_neg_eq hm hφ hcs hε j).symm

end ClassicalAnalysis
