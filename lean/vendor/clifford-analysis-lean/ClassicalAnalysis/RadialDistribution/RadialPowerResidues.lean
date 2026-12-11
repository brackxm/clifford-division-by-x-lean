/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DistributionTheory.HalfLinePowerResidues
public import ClassicalAnalysis.Calculus.ParametricSmooth
public import ClassicalAnalysis.Sphere.RadialIntegrability

/-!
# The distribution `ρ^α = |y|^α` on `ℝ^m`: continuation and residues

[DSS92, III.5.2, (5.6)–(5.7), p. 350]: for `Re α > −m`, `⟨ρ^α, φ⟩ = ∫_{ℝ^m} |y|^α φ(y) dy`, and in
polar coordinates

`⟨ρ^α, φ⟩ = ⟨x₊^{α+m−1}, M φ(0, ·)⟩`,  `Mφ(0, r) = ∫_{S^{m−1}} φ(rω) dσ(ω)`,

the source's spherical mean up to the factor `A_m = σ(S^{m−1})`. So `ρ^α` extends holomorphically
with the continuation of `x₊^λ` (`ClassicalAnalysis/DistributionTheory/HalfLinePowerResidues.lean`), with at most simple
poles at `α = −m − j`, `j ∈ ℕ`, and residue `(Mφ)^{(j)}(0)/j!` there.

* `sphereIntegralRadial`, `contDiff_sphereIntegralRadial` — `M(r) = ∫_{S^{m−1}} φ(rω) dσ(ω)` for
  every real `r`, `C^∞` when `φ` is (`contDiffOn_integral_of_contDiffOn`).
* `sphereIntegralRadial_eventually_zero`, `isBigO_sphereIntegralRadial_atTop` — for `φ` with
  compact support, `M = 0` for large `r`.
* `integrable_euclideanNorm_cpow_mul` — `|y|^α φ(y)` is integrable for `Re α > −m`.
* `integral_euclideanNorm_cpow_mul_eq_mellin` — **(5.7)**: `∫ |y|^α φ(y) dy = mellin M (α + m)`.
* `radialPowerCont` — the continuation `α ↦ F_N(α + m)` of `⟨ρ^α, φ⟩`, and
  `integral_euclideanNorm_cpow_mul_eq_radialPowerCont`, `differentiableAt_radialPowerCont`.
* `tendsto_mul_radialPowerCont` — **the residues**: `(α + m + j) ⟨ρ^α, φ⟩ → M^{(j)}(0)/j!` as
  `α → −m − j`; for `j = 0`, `M(0) = σ(S^{m−1}) φ(0)` (`sphereIntegralRadial_zero`), the
  source's `Res(ρ^α, −m) = A_m δ`.
* `sphereIntegralRadial_neg`, `halfLineTaylorCoeff_sphereIntegralRadial_of_odd`,
  `tendsto_mul_radialPowerCont_of_odd` — **the poles at `−m − j`, `j` odd, are removable**: `M`
  is even, `σ` being invariant under `ω ↦ −ω`, so its odd Taylor coefficients vanish.

## Deviations from the source

Test functions are `C^∞` with compact support (the library's `𝓓`), not `S(ℝ^m)`; the residue is
a limit for one `φ` at a time. The source's further identification (5.8),
`Res(ρ^α, −m − 2j) = A_m Γ(m/2) Δ^j δ/(2^{2j} j! Γ(m/2 + j))`, needs the Taylor coefficients of
the spherical mean in terms of `Δ^j φ(0)` (Pizzetti's formula, `Spherical/Moments.lean`, is for
polynomials) and is not derived here.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Asymptotics MeasureTheory
open scoped ContDiff

namespace ClassicalAnalysis

variable {m : ℕ} {φ : EuclideanPoint m → ℝ}

variable (m) in
/-- The integral of `φ` over the sphere of radius `r`, `M(r) = ∫_{S^{m−1}} φ(rω) dσ(ω)`. -/
def sphereIntegralRadial (φ : EuclideanPoint m → ℝ) (r : ℝ) : ℝ :=
  ∫ w, φ (r • euclideanSpaceEquiv m w) ∂sphereMeasure m

theorem sphereIntegralRadial_zero (φ : EuclideanPoint m → ℝ) :
    sphereIntegralRadial m φ 0 = (sphereMeasure m).real univ * φ 0 := by
  simp [sphereIntegralRadial, integral_const, smul_eq_mul]

/-- `M` is `C^∞` for `φ` of class `C^∞`. -/
theorem contDiff_sphereIntegralRadial (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (sphereIntegralRadial m φ) := by
  have hK : ContDiffOn ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin m) =>
      φ (q.1 • euclideanSpaceEquiv m q.2)) univ :=
    (hφ.comp (contDiff_fst.smul ((euclideanSpaceEquiv m).contDiff.comp contDiff_snd))).contDiffOn
  have h := contDiffOn_integral_of_contDiffOn (μ := sphereMeasure m) isOpen_univ hK
    continuous_subtype_val (c := fun _ => (1 : ℝ)) continuous_const isOpen_univ
    fun _ _ _ => mem_univ _
  rw [contDiffOn_univ] at h
  have heq : (fun x : ℝ => ∫ a : unitSphere m, (fun _ => (1 : ℝ)) a *
      (fun q : ℝ × EuclideanSpace ℝ (Fin m) => φ (q.1 • euclideanSpaceEquiv m q.2))
        (x, (a : EuclideanSpace ℝ (Fin m))) ∂sphereMeasure m) = sphereIntegralRadial m φ :=
    funext fun r => by simp [sphereIntegralRadial]
  rwa [heq] at h

/-- `|rω| = |r|` on the unit sphere. -/
theorem euclideanNorm_smul_unitSphere (r : ℝ) (w : unitSphere m) :
    euclideanNorm (r • euclideanSpaceEquiv m w) = |r| := by
  rw [← map_smul, euclideanNorm_euclideanSpaceEquiv, norm_smul, mem_unitSphere_iff.1 w.2,
    mul_one, Real.norm_eq_abs]

/-- For `φ` with compact support, `φ(x) = 0` for `|x| ≥ R`. -/
theorem exists_eq_zero_of_hasCompactSupport (hcs : HasCompactSupport φ) :
    ∃ R : ℝ, 0 < R ∧ ∀ x, R ≤ euclideanNorm x → φ x = 0 := by
  have hcs' : HasCompactSupport (φ ∘ euclideanSpaceEquiv m) :=
    hcs.comp_homeomorph (euclideanSpaceEquiv m).toHomeomorph
  obtain ⟨R, hR, h⟩ := hcs'.exists_pos_le_norm
  refine ⟨R, hR, fun x hx => ?_⟩
  have := h ((euclideanSpaceEquiv m).symm x) (by rwa [norm_euclideanSpaceEquiv_symm])
  simpa using this

theorem sphereIntegralRadial_eventually_zero (hcs : HasCompactSupport φ) :
    ∀ᶠ r in atTop, sphereIntegralRadial m φ r = 0 := by
  obtain ⟨R, hR, h⟩ := exists_eq_zero_of_hasCompactSupport hcs
  filter_upwards [eventually_ge_atTop R] with r hr
  have : ∀ w : unitSphere m, φ (r • euclideanSpaceEquiv m w) = 0 := fun w =>
    h _ (by rw [euclideanNorm_smul_unitSphere, abs_of_nonneg (hR.le.trans hr)]; exact hr)
  simp [sphereIntegralRadial, this]

theorem isBigO_sphereIntegralRadial_atTop (hcs : HasCompactSupport φ) (a : ℝ) :
    (fun r => (sphereIntegralRadial m φ r : ℂ)) =O[atTop] (· ^ (-a)) := by
  refine (isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
  filter_upwards [sphereIntegralRadial_eventually_zero hcs] with r hr
  simp [hr]

variable (hm : 0 < m) (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
include hm hφ hcs

/-- `|y|^α φ(y)` is integrable for `Re α > −m`. -/
theorem integrable_euclideanNorm_cpow_mul {α : ℂ} (hα : -(m : ℝ) < α.re) :
    Integrable (fun y : EuclideanPoint m => (euclideanNorm y : ℂ) ^ α * φ y) := by
  have hmaj : Integrable (fun y : EuclideanPoint m => |φ y| • euclideanNorm y ^ α.re) :=
    (locallyIntegrable_euclideanNorm_rpow hm hα).integrable_smul_left_of_hasCompactSupport
      hφ.continuous.abs hcs.abs
  refine hmaj.mono' ?_ ?_
  · refine ((Complex.continuous_ofReal.comp continuous_euclideanNorm).measurable.pow_const α).mul
      (Complex.continuous_ofReal.comp hφ.continuous).measurable |>.aestronglyMeasurable
  · refine Eventually.of_forall fun y => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, smul_eq_mul, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rcases (euclideanNorm_nonneg y).eq_or_lt with h0 | hpos
    · rw [← h0]
      simp only [Complex.ofReal_zero]
      by_cases hα0 : α = 0
      · simp [hα0]
      · rw [Complex.zero_cpow hα0, norm_zero]
        exact Real.rpow_nonneg le_rfl _
    · rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos]

/-- **(5.7)**: `∫ |y|^α φ(y) dy = ∫_0^∞ r^{α+m−1} M(r) dr = mellin M (α + m)` for `Re α > −m`. -/
theorem integral_euclideanNorm_cpow_mul_eq_mellin {α : ℂ} (hα : -(m : ℝ) < α.re) :
    ∫ y : EuclideanPoint m, (euclideanNorm y : ℂ) ^ α * φ y =
      mellin (fun r => (sphereIntegralRadial m φ r : ℂ)) (α + m) := by
  rw [integral_eq_integral_Ioi_integral_unitSphere hm
    (integrable_euclideanNorm_cpow_mul hm hφ hcs hα), mellin]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr0 : (0 : ℝ) < r := hr
  have hinner : ∫ w, (euclideanNorm (r • euclideanSpaceEquiv m w) : ℂ) ^ α *
      (φ (r • euclideanSpaceEquiv m w) : ℂ) ∂sphereMeasure m =
      (r : ℂ) ^ α * (sphereIntegralRadial m φ r : ℂ) := by
    simp only [euclideanNorm_smul_unitSphere, abs_of_pos hr0]
    rw [integral_const_mul, sphereIntegralRadial, integral_complex_ofReal]
  simp only [hinner, smul_eq_mul]
  rw [Complex.real_smul]
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr0.ne'
  have hm1 : (α + m - 1) = α + ((m - 1 : ℕ) : ℂ) := by
    rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hm.ne'), Nat.cast_one]
    ring
  rw [hm1, Complex.cpow_add _ _ hrc, Complex.cpow_natCast]
  push_cast
  ring

/-- **The continuation of `⟨ρ^α, φ⟩`**: `α ↦ F_N(α + m)` for the radial integral `M`. -/
def radialPowerCont (m : ℕ) (φ : EuclideanPoint m → ℝ) (N : ℕ) (α : ℂ) : ℂ :=
  halfLinePowerCont (fun r => (sphereIntegralRadial m φ r : ℂ)) N (α + m)

omit hm hφ hcs in
theorem contDiff_ofReal_sphereIntegralRadial (hφ : ContDiff ℝ ∞ φ) (N : ℕ) :
    ContDiff ℝ N (fun r => (sphereIntegralRadial m φ r : ℂ)) :=
  (Complex.ofRealCLM.contDiff.comp (contDiff_sphereIntegralRadial hφ)).of_le
    (by exact_mod_cast le_top)

/-- `⟨ρ^α, φ⟩ = radialPowerCont φ N α` for `Re α > −m`, every `N`. -/
theorem integral_euclideanNorm_cpow_mul_eq_radialPowerCont (N : ℕ) {α : ℂ}
    (hα : -(m : ℝ) < α.re) :
    ∫ y : EuclideanPoint m, (euclideanNorm y : ℂ) ^ α * φ y = radialPowerCont m φ N α := by
  rw [integral_euclideanNorm_cpow_mul_eq_mellin hm hφ hcs hα, radialPowerCont]
  refine mellin_eq_halfLinePowerCont (contDiff_ofReal_sphereIntegralRadial hφ N)
    (isBigO_sphereIntegralRadial_atTop hcs) ?_
  simp only [Complex.add_re, Complex.natCast_re]
  linarith

omit hm in
/-- **`⟨ρ^α, φ⟩` is holomorphic** on `Re α > −m − N` off `α = −m, −m − 1, …, −m − N`. -/
theorem differentiableAt_radialPowerCont (N : ℕ) {α : ℂ} (hα : -(m : ℝ) - N < α.re)
    (hpole : ∀ k ∈ Finset.range (N + 1), α + m + k ≠ 0) :
    DifferentiableAt ℂ (radialPowerCont m φ N) α := by
  have h := differentiableAt_halfLinePowerCont (contDiff_ofReal_sphereIntegralRadial hφ N)
    (isBigO_sphereIntegralRadial_atTop hcs) (s := α + m)
    (by simp only [Complex.add_re, Complex.natCast_re]; linarith) hpole
  exact h.comp α ((differentiableAt_id).add_const _)

omit hm in
/-- **The residues of `ρ^α`** ([DSS92, III.5.2, (5.7)–(5.8), p. 350]): for `j < N`,
`(α + m + j) ⟨ρ^α, φ⟩ → M^{(j)}(0)/j!` as `α → −m − j`, `M(r) = ∫_{S^{m−1}} φ(rω) dσ(ω)`. -/
theorem tendsto_mul_radialPowerCont {N j : ℕ} (hj : j < N) :
    Tendsto (fun α : ℂ => (α + m + j) * radialPowerCont m φ N α)
      (𝓝[≠] (-((m : ℂ) + j)))
      (𝓝 (halfLineTaylorCoeff (fun r => (sphereIntegralRadial m φ r : ℂ)) j)) := by
  have h := tendsto_mul_halfLinePowerCont (contDiff_ofReal_sphereIntegralRadial hφ N)
    (isBigO_sphereIntegralRadial_atTop hcs) hj
  have hshift : Tendsto (fun α : ℂ => α + m) (𝓝[≠] (-((m : ℂ) + j))) (𝓝[≠] (-(j : ℂ))) := by
    have hc : ContinuousWithinAt (fun α : ℂ => α + m) {-((m : ℂ) + j)}ᶜ (-((m : ℂ) + j)) :=
      (continuous_id.add continuous_const).continuousWithinAt
    have h1 := hc.tendsto_nhdsWithin (t := {-(j : ℂ)}ᶜ) fun α hα h' => hα (by
      rw [Set.mem_singleton_iff] at h' ⊢
      linear_combination h')
    rwa [show -((m : ℂ) + j) + m = -(j : ℂ) by ring] at h1
  refine (h.comp hshift).congr fun α => ?_
  simp only [Function.comp_apply, radialPowerCont]

omit hm hφ hcs in
/-- **`M` is even**: `M(−r) = M(r)`, the surface measure being invariant under `ω ↦ −ω`
(`integral_comp_linearIsometrySphereHomeomorph`). -/
theorem sphereIntegralRadial_neg (φ : EuclideanPoint m → ℝ) (r : ℝ) :
    sphereIntegralRadial m φ (-r) = sphereIntegralRadial m φ r := by
  have h := integral_comp_linearIsometrySphereHomeomorph (n := m) (LinearIsometryEquiv.neg ℝ)
    (fun w : unitSphere m => φ (r • euclideanSpaceEquiv m w))
  simp only [coe_linearIsometrySphereHomeomorph, LinearIsometryEquiv.coe_neg,
    map_neg, smul_neg] at h
  rw [sphereIntegralRadial, sphereIntegralRadial, ← h]
  simp only [neg_smul]

omit hm hφ hcs in
/-- The odd Taylor coefficients of `M` at `0` vanish. -/
theorem halfLineTaylorCoeff_sphereIntegralRadial_of_odd (φ : EuclideanPoint m → ℝ) {k : ℕ}
    (hk : Odd k) : halfLineTaylorCoeff (fun r => (sphereIntegralRadial m φ r : ℂ)) k = 0 := by
  have heven : (fun x : ℝ => (sphereIntegralRadial m φ (-x) : ℂ)) =
      fun x => (sphereIntegralRadial m φ x : ℂ) :=
    funext fun x => by rw [sphereIntegralRadial_neg]
  have h := iteratedDeriv_comp_neg k (fun x : ℝ => (sphereIntegralRadial m φ x : ℂ)) 0
  rw [heven, neg_zero, hk.neg_one_pow, neg_one_smul] at h
  have h0 : iteratedDeriv k (fun x : ℝ => (sphereIntegralRadial m φ x : ℂ)) 0 = 0 := by
    linear_combination (1 / 2 : ℂ) * h
  rw [halfLineTaylorCoeff, h0, zero_div]

omit hm in
/-- **The odd poles are removable** ([DSS92, III.5.2, p. 350]): at `α = −m − j`, `j` odd,
`(α + m + j) ⟨ρ^α, φ⟩ → 0`. -/
theorem tendsto_mul_radialPowerCont_of_odd {N j : ℕ} (hj : j < N) (hodd : Odd j) :
    Tendsto (fun α : ℂ => (α + m + j) * radialPowerCont m φ N α)
      (𝓝[≠] (-((m : ℂ) + j))) (𝓝 0) := by
  have h := tendsto_mul_radialPowerCont hφ hcs hj
  rwa [halfLineTaylorCoeff_sphereIntegralRadial_of_odd φ hodd] at h

end ClassicalAnalysis
