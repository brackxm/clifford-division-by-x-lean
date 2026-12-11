/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import ClassicalAnalysis.Sphere.Polar

/-!
# Radial integrability on balls, and local integrability of `|x|^s`

`ClassicalAnalysis/Sphere/Polar.lean` transports mathlib's integrability criterion for radial functions on the
whole space (`integrable_radial_iff`).  Local questions need its ball-restricted form, which
mathlib also has (`integrableOn_fun_norm_addHaar`); this file transports it to the coordinate
model `EuclideanPoint n` along the same measure-preserving `euclideanSpaceEquiv`, and draws the
consequence the distribution layer needs: `|x|^s` is locally integrable on `ℝⁿ` exactly in the
range `s > −n` where `r^{n−1+s}` is integrable at `0`.

## Main results

* `integrableOn_radial_ball_iff` — for `0 < n`, `g(|x|)` is integrable on the Euclidean ball
  `{|x| < R}` exactly when `r^{n−1} g(r)` is integrable on `(0, R)`; mathlib's
  `integrableOn_fun_norm_addHaar`, transported.
* `integrableOn_euclideanNorm_rpow_ball` — for `0 < n` and `−n < s`, `|x|^s` is integrable on
  every Euclidean ball centred at the origin.
* `integrableOn_lt_euclideanNorm` — a function continuous off the origin with compact support is
  integrable on `{|x| > ε}`.
* `locallyIntegrable_euclideanNorm_rpow` — for `0 < n` and `−n < s`, `|x|^s` is locally
  integrable on `ℝⁿ`; in particular `|x|^{1−n}`, the size of the Cauchy kernel, for every
  `n ≥ 1` (`locallyIntegrable_euclideanNorm_rpow_one_sub`).

The powers are real powers, so at `x = 0` the value is mathlib's `0 ^ s` (`0` for `s ≠ 0`,
`1` for `s = 0`); a single point is a null set for `n ≥ 1`, so this is immaterial.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Metric Filter Topology

namespace ClassicalAnalysis

variable {n : ℕ}

/-- The preimage of the Euclidean ball `{|x| < R}` of `EuclideanPoint n` in
`EuclideanSpace ℝ (Fin n)` is mathlib's ball. -/
theorem preimage_euclideanSpaceEquiv_euclideanNorm_lt (R : ℝ) :
    (euclideanSpaceEquiv n) ⁻¹' {x | euclideanNorm x < R} = ball 0 R := by
  ext y
  simp [euclideanNorm_euclideanSpaceEquiv]

section Ball

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Radial integrability on a ball.**  For `0 < n`, `g(|x|)` is integrable on the Euclidean
ball `{|x| < R}` exactly when `r^{n−1} g(r)` is integrable on `(0, R)`; mathlib's
`integrableOn_fun_norm_addHaar`, transported along `euclideanSpaceEquiv`. -/
theorem integrableOn_radial_ball_iff (hn : 0 < n) {g : ℝ → F} {R : ℝ} :
    IntegrableOn (fun x : EuclideanPoint n => g (euclideanNorm x)) {x | euclideanNorm x < R} ↔
      IntegrableOn (fun r : ℝ => r ^ (n - 1) • g r) (Ioo 0 R) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [← measurePreserving_euclideanSpaceEquiv.integrableOn_comp_preimage
    (euclideanSpaceEquiv n).toHomeomorph.measurableEmbedding,
    preimage_euclideanSpaceEquiv_euclideanNorm_lt]
  simp only [Function.comp_def, euclideanNorm_euclideanSpaceEquiv]
  rw [integrableOn_fun_norm_addHaar, finrank_euclideanSpace_fin]

end Ball

/-- **`|x|^s` on a ball.**  For `0 < n` and `−n < s`, `|x|^s` is integrable on every Euclidean
ball `{|x| < R}`: its radial profile `r^{n−1} r^s = r^{n−1+s}` has exponent `> −1`. -/
theorem integrableOn_euclideanNorm_rpow_ball (hn : 0 < n) {s : ℝ} (hs : -(n : ℝ) < s) (R : ℝ) :
    IntegrableOn (fun x : EuclideanPoint n => euclideanNorm x ^ s) {x | euclideanNorm x < R} := by
  rw [integrableOn_radial_ball_iff hn (g := fun r : ℝ => r ^ s)]
  rcases le_or_gt R 0 with hR | hR
  · rw [Ioo_eq_empty (not_lt.2 hR)]
    exact integrableOn_empty
  have hexp : -1 < s + (n - 1 : ℕ) := by
    rw [Nat.cast_sub hn]
    push_cast
    linarith
  have hint : IntegrableOn (fun r : ℝ => r ^ (s + (n - 1 : ℕ))) (Ioc 0 R) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).1
      (intervalIntegral.intervalIntegrable_rpow' hexp)
  refine (hint.mono_set Ioo_subset_Ioc_self).congr_fun (fun r hr => ?_) measurableSet_Ioo
  have hr0 : 0 < r := hr.1
  simp only [smul_eq_mul]
  rw [Real.rpow_add hr0, Real.rpow_natCast, mul_comm]

/-- A function continuous off the origin with compact support is integrable on `{|x| > ε}`. -/
theorem integrableOn_lt_euclideanNorm {E : Type*} [NormedAddCommGroup E]
    {f : EuclideanPoint n → E} (hf : ContinuousOn f {x | x ≠ 0}) (hc : HasCompactSupport f)
    {ε : ℝ} (hε : 0 < ε) : IntegrableOn f {x | ε < euclideanNorm x} := by
  have hK : IsCompact ({x | ε ≤ euclideanNorm x} ∩ tsupport f) :=
    hc.inter_left (isClosed_le continuous_const continuous_euclideanNorm)
  refine (ContinuousOn.integrableOn_compact hK (hf.mono fun x hx h => ?_)).of_forall_sdiff_eq_zero
    (measurableSet_lt measurable_const continuous_euclideanNorm.measurable) fun x hx => ?_
  · have : euclideanNorm x = 0 := by
      rw [h, euclideanNorm, euclideanNormSq]; simp
    linarith [hx.1.out]
  · by_contra h0
    exact hx.2 ⟨show ε ≤ euclideanNorm x from le_of_lt hx.1.out, subset_tsupport f h0⟩

/-- **`|x|^s` is locally integrable on `ℝⁿ` for `s > −n`** (`0 < n`).  Every point has the
Euclidean ball of radius `|x| + 1` as an open neighbourhood, on which
`integrableOn_euclideanNorm_rpow_ball` applies. -/
theorem locallyIntegrable_euclideanNorm_rpow (hn : 0 < n) {s : ℝ} (hs : -(n : ℝ) < s) :
    LocallyIntegrable (fun x : EuclideanPoint n => euclideanNorm x ^ s) := by
  intro x
  refine ⟨{y | euclideanNorm y < euclideanNorm x + 1}, ?_,
    integrableOn_euclideanNorm_rpow_ball hn hs _⟩
  exact (isOpen_lt continuous_euclideanNorm continuous_const).mem_nhds (by simp)

/-- The case the Cauchy kernel needs: `|x|^{1−n}` is locally integrable on `ℝⁿ` for every
`n ≥ 1`.  For `n = 1` it is the constant `1`. -/
theorem locallyIntegrable_euclideanNorm_rpow_one_sub (hn : 0 < n) :
    LocallyIntegrable (fun x : EuclideanPoint n => euclideanNorm x ^ (1 - (n : ℝ))) :=
  locallyIntegrable_euclideanNorm_rpow hn (by linarith)

end ClassicalAnalysis
