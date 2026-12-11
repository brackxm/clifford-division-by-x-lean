/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Continuity of translation in `L¹`

[BP82, Lemma 4.6, p. 233]: for `f` integrable on a finite-dimensional real normed space with an
additive Haar measure, `∫ |f(x + h) − f(x)| dx → 0` as `h → 0`
(`tendsto_integral_norm_comp_add_sub`).

## The argument

For `g` continuous with compact support the integrand vanishes off the compact
`supp g + B̄(0, 1)` when `|h| ≤ 1`, and tends to `0` pointwise: dominated convergence
(`tendsto_integral_norm_comp_add_sub_of_hasCompactSupport`). An integrable `f` is within `ε/3` of
such a `g` in `L¹` (`Integrable.exists_hasCompactSupport_integral_sub_le`), and translation
preserves the `L¹` distance.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric Set Pointwise

namespace ClassicalAnalysis

variable {G E : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup E]

/-- **Translation is continuous in `L¹` for `g` continuous with compact support.** -/
theorem tendsto_integral_norm_comp_add_sub_of_hasCompactSupport {g : G → E} (hg : Continuous g)
    (hgc : HasCompactSupport g) :
    Tendsto (fun h => ∫ x, ‖g (x + h) - g x‖ ∂μ) (𝓝 0) (𝓝 0) := by
  have : ProperSpace G := FiniteDimensional.proper ℝ G
  set K := tsupport g + closedBall (0 : G) 1
  have hK : IsCompact K := hgc.isCompact.add (isCompact_closedBall 0 1)
  obtain ⟨C, hC⟩ := hg.bounded_above_of_compact_support hgc
  have h0 : (0 : ℝ) = ∫ x, ‖g (x + 0) - g x‖ ∂μ := by simp
  rw [h0]
  refine tendsto_integral_filter_of_dominated_convergence (K.indicator fun _ => 2 * C) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun h =>
      ((hg.comp (continuous_id.add continuous_const : Continuous fun x : G => x + h)).sub hg).norm.aestronglyMeasurable
  · filter_upwards [closedBall_mem_nhds (0 : G) one_pos] with h hh
    refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx, norm_norm]
      exact (norm_sub_le _ _).trans (by linarith [hC (x + h), hC x])
    · rw [indicator_of_notMem hx, norm_norm, norm_le_zero_iff, sub_eq_zero]
      have h1 : x ∉ tsupport g := fun hm => hx ⟨x, hm, 0, mem_closedBall_self zero_le_one,
        add_zero x⟩
      have h2 : x + h ∉ tsupport g := fun hm => hx ⟨x + h, hm, -h, by simpa using hh,
        add_neg_cancel_right x h⟩
      rw [image_eq_zero_of_notMem_tsupport h1, image_eq_zero_of_notMem_tsupport h2]
  · exact (integrableOn_const (hK.measure_lt_top (μ := μ)).ne).integrable_indicator
      hK.measurableSet
  · refine Eventually.of_forall fun x => ?_
    exact ((hg.tendsto (x + 0)).comp (tendsto_const_nhds.add tendsto_id)).sub_const (g x) |>.norm

/-- **[BP82, Lemma 4.6], p. 233**: translation is continuous in `L¹`:
`∫ |f(x + h) − f(x)| dx → 0` as `h → 0` for `f` integrable. -/
theorem tendsto_integral_norm_comp_add_sub [NormedSpace ℝ E] {f : G → E} (hf : Integrable f μ) :
    Tendsto (fun h => ∫ x, ‖f (x + h) - f x‖ ∂μ) (𝓝 0) (𝓝 0) := by
  have : ProperSpace G := FiniteDimensional.proper ℝ G
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨g, hgc, hfg, hg, hgi⟩ := hf.exists_hasCompactSupport_integral_sub_le (μ := μ)
    (show 0 < ε / 3 by positivity)
  have hlim := Metric.tendsto_nhds.1
    (tendsto_integral_norm_comp_add_sub_of_hasCompactSupport (μ := μ) hg hgc) (ε / 3)
    (by positivity)
  filter_upwards [hlim] with h hh
  have hnn : 0 ≤ ∫ x, ‖f (x + h) - f x‖ ∂μ := integral_nonneg fun _ => norm_nonneg _
  have hgh : ∫ x, ‖g (x + h) - g x‖ ∂μ < ε / 3 := by
    have := hh
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)] at this
  have hfh : Integrable (fun x => f (x + h)) μ := hf.comp_add_right h
  have hgh' : Integrable (fun x => g (x + h)) μ := hgi.comp_add_right h
  have htr : ∫ x, ‖f (x + h) - g (x + h)‖ ∂μ = ∫ x, ‖f x - g x‖ ∂μ :=
    integral_add_right_eq_self (fun x => ‖f x - g x‖) h
  have hle : ∫ x, ‖f (x + h) - f x‖ ∂μ ≤ ∫ x, ‖f (x + h) - g (x + h)‖ ∂μ +
      ∫ x, ‖g (x + h) - g x‖ ∂μ + ∫ x, ‖f x - g x‖ ∂μ := by
    have i1 : Integrable (fun x => ‖f (x + h) - g (x + h)‖) μ := (hfh.sub hgh').norm
    have i2 : Integrable (fun x => ‖g (x + h) - g x‖) μ := (hgh'.sub hgi).norm
    have i3 : Integrable (fun x => ‖f x - g x‖) μ := (hf.sub hgi).norm
    have i0 : Integrable (fun x => ‖f (x + h) - f x‖) μ := (hfh.sub hf).norm
    have i12 : Integrable (fun x => ‖f (x + h) - g (x + h)‖ + ‖g (x + h) - g x‖) μ := i1.add i2
    rw [← integral_add i1 i2, ← integral_add i12 i3]
    refine integral_mono i0 (i12.add i3) fun x => ?_
    calc ‖f (x + h) - f x‖ = ‖(f (x + h) - g (x + h)) + (g (x + h) - g x) - (f x - g x)‖ := by
          congr 1; abel
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  linarith

end ClassicalAnalysis
