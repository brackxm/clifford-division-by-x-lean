/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DistributionTheory.NormSqDivision

/-!
# The cut-off multiplier `(1 − χ)/r²` has temperate growth

`gCut = (1 − χ)/r²` equals `(1 − χ) · f⁻¹` with `f = r² + χ'`, `χ'` a bump that is `1` on the
closed (sup-norm) ball of radius `3/4` and vanishes off the open unit ball; `f > 1/2` everywhere,
so `t ↦ t⁻¹` on `{t > 1/2}` composes with `f` to a function of temperate growth
(`hasTemperateGrowth_inv_rSq_add_innerBump`).

* `hasTemperateGrowth_gCut'`, `hasTemperateGrowth_gCut` — `(1 − χ)/r²` has temperate growth, on
  the sup-norm model and as a complex function on `EuclideanSpace ℝ (Fin m)`.
-/

@[expose] public section

namespace DivisionByX

open ClassicalAnalysis Function Metric
open scoped ContDiff Nat

variable {m : ℕ}

/-- The auxiliary bump: `1` on the closed ball of radius `3/4`, `0` off the open unit ball. -/
noncomputable def innerBump (m : ℕ) : ContDiffBump (0 : EuclideanPoint m) :=
  ⟨3 / 4, 1, by norm_num, by norm_num⟩

/-- The auxiliary bump vanishes off the open unit ball. -/
theorem innerBump_eq_zero {y : EuclideanPoint m} (hy : ¬ ‖y‖ < 1) : innerBump m y = 0 :=
  (innerBump m).zero_of_le_dist (by simpa [innerBump, dist_zero_right] using not_lt.1 hy)

private theorem hasTemperateGrowth_rSq : (rSq (m := m)).HasTemperateGrowth := by
  have : (rSq (m := m)) = fun y => ∑ k, (fun y : EuclideanPoint m => y k * y k) y := rfl
  rw [this]
  refine HasTemperateGrowth.sum fun k _ => ?_
  have h := (ContinuousLinearMap.proj k : EuclideanPoint m →L[ℝ] ℝ).hasTemperateGrowth
  exact h.mul h

/-- `r² + χ' > 1/2`. -/
theorem half_lt_rSq_add_innerBump (y : EuclideanPoint m) :
    1 / 2 < rSq y + innerBump m y := by
  have hsq : 0 ≤ rSq y := Finset.sum_nonneg fun k _ => mul_self_nonneg (y k)
  by_cases hy : ‖y‖ ≤ 3 / 4
  · rw [(innerBump m).one_of_mem_closedBall (by simpa [innerBump] using hy)]
    linarith
  · push Not at hy
    nlinarith [norm_sq_le_rSq y, (innerBump m).nonneg (x := y)]

theorem hasTemperateGrowth_inv_rSq_add_innerBump :
    (fun y : EuclideanPoint m => (rSq y + innerBump m y)⁻¹).HasTemperateGrowth := by
  set t := {y : ℝ | 1 / 2 < y}
  have ht : Set.range (fun y : EuclideanPoint m => rSq y + innerBump m y) ⊆ t := by
    rintro - ⟨y, rfl⟩
    exact half_lt_rSq_add_innerBump y
  have hunique : UniqueDiffOn ℝ t := (isOpen_lt' (1 / 2)).uniqueDiffOn
  have hdiff : ContDiffOn ℝ ∞ (Inv.inv : ℝ → ℝ) t :=
    contDiffOn_inv ℝ |>.mono fun x hx => (lt_trans (by norm_num) hx).ne'
  have hf : (fun y : EuclideanPoint m => rSq y + innerBump m y).HasTemperateGrowth :=
    hasTemperateGrowth_rSq.add
      ((innerBump m).hasCompactSupport.hasTemperateGrowth (innerBump m).contDiff)
  refine HasTemperateGrowth.comp' (g := (Inv.inv : ℝ → ℝ)) ht hunique hdiff ?_ hf
  intro N
  refine ⟨0, (N ! : ℝ) * 2 ^ (N + 1), by positivity, fun n hn x hx => ?_⟩
  have hx' : 1 / 2 < x := hx
  have hx0 : 0 < x := lt_trans (by norm_num) hx'
  have hca : ContDiffAt ℝ n (Inv.inv : ℝ → ℝ) x :=
    (contDiffAt_inv ℝ hx0.ne').of_le (mod_cast le_top)
  rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,
    iteratedDerivWithin_eq_iteratedDeriv hunique hca hx, iteratedDeriv_eq_iterate,
    iter_deriv_inv, pow_zero, mul_one]
  have hpow : x ^ (-1 - n : ℤ) = (x⁻¹) ^ (n + 1) := by
    rw [show (-1 - n : ℤ) = -((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
      inv_pow]
  have hinv : x⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hx0 (by norm_num)]; linarith
  rw [hpow, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_of_pos hx0, Nat.abs_cast]
  gcongr
  exact (pow_le_pow_left₀ (by positivity) hinv _).trans
    (pow_le_pow_right₀ (by norm_num) (by omega))

private theorem gCut_eq (y : EuclideanPoint m) :
    gCut y = (1 - originBump m y) * (rSq y + innerBump m y)⁻¹ := by
  by_cases hy : y ∈ closedBall (0 : EuclideanPoint m) 1
  · simp [gCut, (originBump m).one_of_mem_closedBall (by simpa [originBump] using hy)]
  · rw [mem_closedBall, dist_zero_right, not_le] at hy
    rw [innerBump_eq_zero (not_lt.2 hy.le), add_zero, gCut,
      div_eq_mul_inv]

/-- **`(1 − χ)/r²` has temperate growth** on the sup-norm model. -/
private theorem hasTemperateGrowth_gCut' : (gCut (m := m)).HasTemperateGrowth := by
  have : (gCut (m := m)) =
      fun y => (1 - originBump m y) * (rSq y + innerBump m y)⁻¹ := funext gCut_eq
  rw [this]
  exact ((HasTemperateGrowth.const 1).sub
    ((originBump m).hasCompactSupport.hasTemperateGrowth (originBump m).contDiff)).mul
    hasTemperateGrowth_inv_rSq_add_innerBump

/-- **`(1 − χ)/r²` has temperate growth** as a complex function on `EuclideanSpace ℝ (Fin m)`. -/
theorem hasTemperateGrowth_gCut :
    (fun x : EuclideanSpace ℝ (Fin m) =>
      ((gCut (euclideanSpaceEquiv m x) : ℝ) : ℂ)).HasTemperateGrowth :=
  Complex.hasTemperateGrowth_ofReal.comp
    (hasTemperateGrowth_gCut'.comp (euclideanSpaceEquiv m).hasTemperateGrowth)

end DivisionByX

end
