/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.RadialDistribution.RadialPowerResidues
public import ClassicalAnalysis.Calculus.TaylorPolynomial

/-!
# The Taylor coefficients of the spherical integral

[DSS92, III.5.2, (5.8), p. 350] computes the residues of `ρ^α` from the Taylor expansion of the
spherical mean `Mφ(0, r)` at `r = 0`. This file proves the first half for smooth `φ`: the
derivatives of `M(r) = ∫_{S^{m−1}} φ(rω) dσ(ω)` at `0` are the sphere integrals of the
directional derivatives,

`M^{(d)}(0) = ∫_{S^{m−1}} D^dφ(0)(ω, …, ω) dσ(ω)`,

so that `Res(ρ^α, −m − d) φ = (1/d!) ∫_{S^{m−1}} D^dφ(0)(ω, …, ω) dσ(ω)`.

* `iteratedDeriv_comp_smul_eq` — `(d/dt)^k φ(tv) = D^kφ(tv)(v, …, v)`.
* `eq_zero_of_abs_sum_le` — a polynomial `∑_{j ≤ d} c_j t^j` that is `O(t^{d+1})` on `(0, 1]`
  vanishes.
* `abs_sphereIntegralRadial_sub_le` — the Taylor remainder of `M` with the sphere integrals of the
  directional derivatives as coefficients is `O(t^{d+1})`, uniformly over the sphere.
* `iteratedDeriv_sphereIntegralRadial_zero` — **`M^{(d)}(0) = ∫ D^dφ(0)(ω, …, ω) dσ`**, by
  comparing with the Taylor polynomial of `M` itself.
* `tendsto_mul_radialPowerCont_eq_integral` — the residues of `ρ^α` in this form.

## Deviations from the source

The source evaluates the coefficients through
`M φ(0, r) = Γ(m/2) ∑ r^{2l} Δ^l φ(0)/(2^{2l} l! Γ(l + m/2))` ([45]); the identification of
`∫ D^{2j}φ(0)(ω, …, ω) dσ` with `Δ^j φ(0)` is `ClassicalAnalysis/RadialDistribution/RadialPowerResidueLaplacianIterate.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace ClassicalAnalysis

variable {m : ℕ} {φ : EuclideanPoint m → ℝ}

/-- **Derivatives along a ray**: `(d/dt)^k φ(tv) = D^kφ(tv)(v, …, v)`. -/
theorem iteratedDeriv_comp_smul_eq (hφ : ContDiff ℝ ∞ φ) (v : EuclideanPoint m) (k : ℕ)
    (t : ℝ) :
    iteratedDeriv k (fun s => φ (s • v)) t = iteratedFDeriv ℝ k φ (t • v) (fun _ => v) := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, funext ih]
    have hG : HasFDerivAt (iteratedFDeriv ℝ k φ)
        (fderiv ℝ (iteratedFDeriv ℝ k φ) (t • v)) (t • v) :=
      ((hφ.differentiable_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_top _)) _).hasFDerivAt
    have hl : HasDerivAt (fun s : ℝ => s • v) v t := by
      simpa using (hasDerivAt_id t).smul_const v
    have hc := hG.comp_hasDerivAt t hl
    have he := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => EuclideanPoint m) ℝ
      (fun _ => v)).hasFDerivAt.comp_hasDerivAt t hc
    refine he.deriv.trans ?_
    rw [iteratedFDeriv_succ_apply_left]
    rfl

/-- `(t, v) ↦ D^kφ(tv)(v, …, v)` is continuous. -/
theorem continuous_iteratedFDeriv_smul (hφ : ContDiff ℝ ∞ φ) (k : ℕ) :
    Continuous fun p : ℝ × EuclideanPoint m => iteratedFDeriv ℝ k φ (p.1 • p.2) (fun _ => p.2) := by
  have h1 : Continuous fun p : ℝ × EuclideanPoint m => iteratedFDeriv ℝ k φ (p.1 • p.2) :=
    (hφ.continuous_iteratedFDeriv (by exact_mod_cast le_top)).comp
      (continuous_fst.smul continuous_snd)
  exact h1.eval (continuous_pi fun _ => continuous_snd)

/-- **A polynomial that is `O(t^{d+1})` vanishes**: if `|∑_{j ≤ d} c_j t^j| ≤ C t^{d+1}` for
`t ∈ (0, 1]`, every `c_j`, `j ≤ d`, is `0`. -/
theorem eq_zero_of_abs_sum_le {d : ℕ} {c : ℕ → ℝ} {C : ℝ}
    (h : ∀ t ∈ Ioc (0 : ℝ) 1, |∑ j ∈ Finset.range (d + 1), c j * t ^ j| ≤ C * t ^ (d + 1)) :
    ∀ j ≤ d, c j = 0 := by
  by_contra hne
  push Not at hne
  classical
  let j := Nat.find hne
  have hj : j ≤ d ∧ c j ≠ 0 := Nat.find_spec hne
  have hlt : ∀ i < j, c i = 0 := fun i hi => by
    by_contra hci
    exact Nat.find_min hne hi ⟨by have := hj.1; omega, hci⟩
  -- `f(t) = ∑_{i ≤ d} c_i t^{i−j}` is continuous with `f(0) = c_j`
  let f : ℝ → ℝ := fun t => ∑ i ∈ Finset.Icc j d, c i * t ^ (i - j)
  have hf : Continuous f := by fun_prop
  have hf0 : f 0 = c j := by
    simp only [f]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i hi hij
      have : 0 < i - j := by have := (Finset.mem_Icc.1 hi).1; omega
      simp [zero_pow this.ne']
    · intro hjn
      exact absurd (Finset.mem_Icc.2 ⟨le_rfl, hj.1⟩) hjn
  have hsplit : ∀ t, ∑ i ∈ Finset.range (d + 1), c i * t ^ i = t ^ j * f t := fun t => by
    have hr : Finset.range (d + 1) = Finset.range j ∪ Finset.Icc j d := by
      ext i
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]
      have := hj.1
      omega
    have hd : Disjoint (Finset.range j) (Finset.Icc j d) := by
      rw [Finset.disjoint_left]
      intro i hi hi'
      simp only [Finset.mem_range] at hi
      simp only [Finset.mem_Icc] at hi'
      omega
    rw [hr, Finset.sum_union hd, Finset.sum_eq_zero fun i hi => by
      rw [hlt i (Finset.mem_range.1 hi), zero_mul], zero_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hji : j ≤ i := (Finset.mem_Icc.1 hi).1
    rw [show t ^ i = t ^ j * t ^ (i - j) by rw [← pow_add, Nat.add_sub_cancel' hji]]
    ring
  have hbound : ∀ t ∈ Ioc (0 : ℝ) 1, |f t| ≤ |C| * t := fun t ht => by
    have h1 := h t ht
    rw [hsplit, abs_mul, abs_of_pos (pow_pos ht.1 _)] at h1
    have htj : 0 < t ^ j := pow_pos ht.1 _
    have h2 : |f t| ≤ C * t ^ (d + 1 - j) := by
      rw [show t ^ (d + 1) = t ^ j * t ^ (d + 1 - j) by
        rw [← pow_add, Nat.add_sub_cancel' (by have := hj.1; omega)]] at h1
      nlinarith [abs_nonneg (f t)]
    have h3 : t ^ (d + 1 - j) ≤ t := by
      calc t ^ (d + 1 - j) ≤ t ^ 1 :=
            pow_le_pow_of_le_one ht.1.le ht.2 (by have := hj.1; omega)
        _ = t := pow_one t
    calc |f t| ≤ C * t ^ (d + 1 - j) := h2
      _ ≤ |C| * t ^ (d + 1 - j) :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (pow_nonneg ht.1.le _)
      _ ≤ |C| * t := by gcongr
  have hlim : Tendsto (fun t => |f t|) (𝓝[>] 0) (𝓝 |f 0|) :=
    ((hf.abs).tendsto 0).mono_left nhdsWithin_le_nhds
  have hlim2 : Tendsto (fun t : ℝ => |C| * t) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun t : ℝ => |C| * t) (𝓝 0) (𝓝 (|C| * 0)) :=
      (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hle : |f 0| ≤ 0 := le_of_tendsto_of_tendsto hlim hlim2 (by
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
    exact hbound t ht)
  have : f 0 = 0 := abs_nonpos_iff.1 hle
  exact hj.2 (hf0 ▸ this)

variable (m) in
/-- The sphere integral of the `d`-th directional derivative at `0`,
`∫_{S^{m−1}} D^dφ(0)(ω, …, ω) dσ(ω)`. -/
def sphereDirIntegral (φ : EuclideanPoint m → ℝ) (d : ℕ) : ℝ :=
  ∫ w, iteratedFDeriv ℝ d φ 0 (fun _ => euclideanSpaceEquiv m w) ∂sphereMeasure m

section Main

variable (hφ : ContDiff ℝ ∞ φ)
include hφ

theorem continuous_iteratedFDeriv_zero_sphere (j : ℕ) :
    Continuous fun w : unitSphere m =>
      iteratedFDeriv ℝ j φ 0 (fun _ => euclideanSpaceEquiv m w) := by
  have h := (continuous_iteratedFDeriv_smul hφ j).comp
    (continuous_const.prodMk ((euclideanSpaceEquiv m).continuous.comp continuous_subtype_val) :
      Continuous fun w : unitSphere m => ((0 : ℝ), euclideanSpaceEquiv m (w : _)))
  simpa only [Function.comp_def, zero_smul] using h

/-- **The Taylor remainder of `M` with the sphere integrals as coefficients**: for every `d` there
is `C` with `|M(t) − ∑_{j ≤ d} (∫ D^jφ(0)(ω, …, ω) dσ) t^j/j!| ≤ C t^{d+1}` on `[0, 1]`. -/
theorem abs_sphereIntegralRadial_sub_le (d : ℕ) :
    ∃ C : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, |sphereIntegralRadial m φ t -
      ∑ j ∈ Finset.range (d + 1), sphereDirIntegral m φ j * t ^ j / j.factorial| ≤
        C * t ^ (d + 1) := by
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ (euclideanSpaceEquiv m '' unitSphere m)) :=
    isCompact_Icc.prod ((isCompact_sphere 0 1).image (euclideanSpaceEquiv m).continuous)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    (continuous_iteratedFDeriv_smul hφ (d + 1)).continuousOn
  refine ⟨(sphereMeasure m).real univ * (B / (d + 1).factorial), fun t ht => ?_⟩
  have hpt : ∀ w : unitSphere m, |φ (t • euclideanSpaceEquiv m w) -
      ∑ j ∈ Finset.range (d + 1), iteratedFDeriv ℝ j φ 0 (fun _ => euclideanSpaceEquiv m w) *
        t ^ j / j.factorial| ≤ B / (d + 1).factorial * t ^ (d + 1) := by
    intro w
    have hg : ContDiff ℝ ∞ (fun s : ℝ => φ (s • euclideanSpaceEquiv m w)) :=
      hφ.comp (contDiff_id.smul contDiff_const)
    have h := abs_sub_taylorSum_le (g := fun s : ℝ => φ (s • euclideanSpaceEquiv m w)) (t := t)
      (fun j s _ => hg.differentiable_iteratedDeriv j
        (by exact_mod_cast WithTop.coe_lt_top _) s) d ht.1 (B := B) (fun s hs => by
        rw [iteratedDeriv_comp_smul_eq hφ, ← Real.norm_eq_abs]
        exact hB (s, euclideanSpaceEquiv m w)
          ⟨⟨hs.1, hs.2.trans ht.2⟩, ⟨w, w.2, rfl⟩⟩)
    simp only [iteratedDeriv_comp_smul_eq hφ, zero_smul] at h
    calc _ ≤ B * t ^ (d + 1) / (d + 1).factorial := h
      _ = B / (d + 1).factorial * t ^ (d + 1) := by ring
  have hint : ∀ j, Integrable (fun w : unitSphere m =>
      iteratedFDeriv ℝ j φ 0 (fun _ => euclideanSpaceEquiv m w) * t ^ j / j.factorial)
      (sphereMeasure m) := fun j =>
    integrable_sphereMeasure_of_continuous
      (((continuous_iteratedFDeriv_zero_sphere hφ j).mul continuous_const).div_const _)
  have hφint : Integrable (fun w : unitSphere m => φ (t • euclideanSpaceEquiv m w))
      (sphereMeasure m) :=
    integrable_sphereMeasure_of_continuous (hφ.continuous.comp
      (by fun_prop : Continuous fun w : unitSphere m => t • euclideanSpaceEquiv m (w : _)))
  have heq : sphereIntegralRadial m φ t -
      ∑ j ∈ Finset.range (d + 1), sphereDirIntegral m φ j * t ^ j / j.factorial =
      ∫ w, (φ (t • euclideanSpaceEquiv m w) - ∑ j ∈ Finset.range (d + 1),
        iteratedFDeriv ℝ j φ 0 (fun _ => euclideanSpaceEquiv m w) * t ^ j / j.factorial)
        ∂sphereMeasure m := by
    rw [integral_sub hφint (integrable_finsetSum _ fun j _ => hint j),
      integral_finsetSum _ fun j _ => hint j, sphereIntegralRadial]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_div, integral_mul_const, sphereDirIntegral]
  rw [heq, ← Real.norm_eq_abs]
  calc _ ≤ B / (d + 1).factorial * t ^ (d + 1) * (sphereMeasure m).real univ :=
        norm_integral_le_of_norm_le_const (Eventually.of_forall fun w => by
          rw [Real.norm_eq_abs]; exact hpt w)
    _ = _ := by ring

/-- **The derivatives of the spherical integral at `0`** ([DSS92, III.5.2, p. 350]):
`M^{(d)}(0) = ∫_{S^{m−1}} D^dφ(0)(ω, …, ω) dσ(ω)`. -/
theorem iteratedDeriv_sphereIntegralRadial_zero (d : ℕ) :
    iteratedDeriv d (sphereIntegralRadial m φ) 0 = sphereDirIntegral m φ d := by
  obtain ⟨C₁, hC₁⟩ := abs_sphereIntegralRadial_sub_le hφ d
  have hM := contDiff_sphereIntegralRadial hφ
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hM.continuous_iteratedDeriv (d + 1) (by exact_mod_cast le_top)).continuousOn
      (s := Icc (0 : ℝ) 1))
  have h2 : ∀ t ∈ Icc (0 : ℝ) 1, |sphereIntegralRadial m φ t - ∑ j ∈ Finset.range (d + 1),
      iteratedDeriv j (sphereIntegralRadial m φ) 0 * t ^ j / j.factorial| ≤
        B / (d + 1).factorial * t ^ (d + 1) := fun t ht => by
    have h := abs_sub_taylorSum_le (g := sphereIntegralRadial m φ) (t := t)
      (fun j s _ => hM.differentiable_iteratedDeriv j
        (by exact_mod_cast WithTop.coe_lt_top _) s) d ht.1 (B := B) (fun s hs => by
        rw [← Real.norm_eq_abs]
        exact hB s ⟨hs.1, hs.2.trans ht.2⟩)
    calc _ ≤ B * t ^ (d + 1) / (d + 1).factorial := h
      _ = B / (d + 1).factorial * t ^ (d + 1) := by ring
  have hzero := eq_zero_of_abs_sum_le (d := d)
    (c := fun j => (iteratedDeriv j (sphereIntegralRadial m φ) 0 - sphereDirIntegral m φ j) /
      j.factorial) (C := C₁ + B / (d + 1).factorial) fun t ht => by
    have hsum : ∑ j ∈ Finset.range (d + 1), (iteratedDeriv j (sphereIntegralRadial m φ) 0 -
        sphereDirIntegral m φ j) / j.factorial * t ^ j =
        (sphereIntegralRadial m φ t - ∑ j ∈ Finset.range (d + 1),
          sphereDirIntegral m φ j * t ^ j / j.factorial) -
        (sphereIntegralRadial m φ t - ∑ j ∈ Finset.range (d + 1),
          iteratedDeriv j (sphereIntegralRadial m φ) 0 * t ^ j / j.factorial) := by
      rw [sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hsum]
    have hIcc : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    calc _ ≤ |sphereIntegralRadial m φ t - ∑ j ∈ Finset.range (d + 1),
            sphereDirIntegral m φ j * t ^ j / j.factorial| +
          |sphereIntegralRadial m φ t - ∑ j ∈ Finset.range (d + 1),
            iteratedDeriv j (sphereIntegralRadial m φ) 0 * t ^ j / j.factorial| :=
          abs_sub _ _
      _ ≤ C₁ * t ^ (d + 1) + B / (d + 1).factorial * t ^ (d + 1) :=
          add_le_add (hC₁ t hIcc) (h2 t hIcc)
      _ = _ := by ring
  have hd := hzero d le_rfl
  have hfac : (d.factorial : ℝ) ≠ 0 := by positivity
  rw [div_eq_zero_iff, sub_eq_zero] at hd
  exact hd.resolve_right hfac

/-- **The residues of `ρ^α` through the directional derivatives** ([DSS92, III.5.2, (5.7)–(5.8),
p. 350]): for `φ` smooth with compact support and `d < N`,
`(α + m + d) ⟨ρ^α, φ⟩ → (1/d!) ∫_{S^{m−1}} D^dφ(0)(ω, …, ω) dσ(ω)` as `α → −m − d`. -/
theorem tendsto_mul_radialPowerCont_eq_integral (hcs : HasCompactSupport φ) {N d : ℕ}
    (hd : d < N) :
    Tendsto (fun α : ℂ => (α + m + d) * radialPowerCont m φ N α) (𝓝[≠] (-((m : ℂ) + d)))
      (𝓝 ((sphereDirIntegral m φ d : ℂ) / (d.factorial : ℂ))) := by
  have h := tendsto_mul_radialPowerCont hφ hcs hd
  rwa [halfLineTaylorCoeff, iteratedDeriv_ofReal_comp (contDiff_sphereIntegralRadial hφ),
    iteratedDeriv_sphereIntegralRadial_zero hφ] at h

end Main

end ClassicalAnalysis
