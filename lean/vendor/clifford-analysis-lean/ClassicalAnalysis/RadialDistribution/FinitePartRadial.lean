/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DistributionTheory.FinitePart
public import ClassicalAnalysis.Sphere.SphereIntegralRadialTaylor

/-!
# The distributions `T_λ = Fp r^λ` and `U_λ = ω Fp r^λ` through the spherical means

[BDKS05, §§3–4] (plan item 10, `F2`), at `p = 0`: for a test function `φ` on `ℝ^m`,

`⟨T_λ, φ⟩ = a_m ⟨Fp r₊^{λ+m−1}, Σ⁰[φ]⟩`,  `⟨U_λ, φ⟩ = a_m ⟨Fp r₊^{λ+m−1}, Σ¹[φ]⟩`,

with the spherical means `Σ⁰[φ](r) = a_m⁻¹ ∫_{S^{m−1}} φ(rω) dσ(ω)` and
`Σ¹[φ](r) = a_m⁻¹ ∫_{S^{m−1}} ω φ(rω) dσ(ω)`, `a_m = σ(S^{m−1})` [BDKS05, §3; Bra24b,
Definition 2]. So `a_m Σ⁰[φ]` is the library's `sphereIntegralRadial m φ`
(`ClassicalAnalysis/RadialDistribution/RadialPowerResidues.lean`), and `a_m Σ¹[φ]` has the coordinates
`sphereIntegralRadialCoord m i φ`. Here `λ` is real, written `s`, and `φ` is smooth with compact
support:

* `finitePartIndex`, `finitePartIndex_of_strip`, `finitePartIndex_of_lt` — the index `n` of the strip
  `−n − 1 < μ < −n` (and `0` for `μ > −1`), `⌊−μ⌋₊`;
* `sphereIntegralRadialCoord`, `contDiff_sphereIntegralRadialCoord`,
  `hasCompactSupport_sphereIntegralRadial`, `hasCompactSupport_sphereIntegralRadialCoord` — the
  means are test functions on the real line;
* `radialFinitePart`, `radialFinitePartCoord` — `T_s` and the coordinates of `U_s`, the finite part
  `Fp r₊^{s+m−1}` (`ClassicalAnalysis/DistributionTheory/FinitePart.lean`) applied to the means;
* `radialFinitePart_eq_integral`, `radialFinitePartCoord_eq_integral` — **for `s > −m` they are the
  locally integrable functions** `|x|^s` and `ω|x|^s`: `⟨T_s, φ⟩ = ∫ |y|^s φ(y) dy` and
  `⟨U_s, φ⟩_i = ∫ (yᵢ/|y|) |y|^s φ(y) dy`, by polar integration [BDKS05, §4];
  `radialFinitePartCoord_zero_eq_integral` is the source's first example, `U_0 = ω`, the
  higher-dimensional signum;
* `ofReal_finitePart_eq_halfLinePowerCont` — **the finite part is the analytic continuation**: in
  every strip `Fp x₊^μ` is the continuation `F_N(μ + 1)` of `μ ↦ ∫₀^∞ x^μ φ` of
  `ClassicalAnalysis/DistributionTheory/HalfLinePowerResidues.lean` [DSS92, III.5.2], the two subtractions differing by
  `∑_{k≤N} φ^{(k)}(0)/k! · 1/(μ + 1 + k)`;
* `ofReal_radialFinitePart_eq_radialPowerCont` — so `T_s` is, in every strip, the continuation of
  `⟨ρ^s, φ⟩` of `ClassicalAnalysis/RadialDistribution/RadialPowerResidues.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace ClassicalAnalysis

/-! ## The strip index -/

/-- The index `n` of the strip `−n − 1 < μ < −n` containing `μ`, `0` for `μ > −1`. -/
def finitePartIndex (μ : ℝ) : ℕ :=
  (⌊-μ⌋).toNat

theorem finitePartIndex_of_strip {N : ℕ} {μ : ℝ} (h1 : -(N : ℝ) - 1 < μ) (h2 : μ < -(N : ℝ)) :
    finitePartIndex μ = N := by
  have : ⌊-μ⌋ = (N : ℤ) := by
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  rw [finitePartIndex, this, Int.toNat_natCast]

theorem finitePartIndex_of_lt {μ : ℝ} (h : -1 < μ) : finitePartIndex μ = 0 := by
  rw [finitePartIndex, Int.toNat_eq_zero, Int.floor_le_iff]
  push_cast
  linarith

/-! ## The finite part is the analytic continuation -/

/-- **The finite part is the continuation of `∫₀^∞ x^μ g`** [BDKS05, §1; DSS92, III.5.2]: for
`−N − 1 < μ < −N` (or `N = 0`, `μ > −1`), `Fp x₊^μ` applied to `g` is `F_N(μ + 1)`, the
continuation `mellin R_N + ∑_{k≤N} c_k/(s + k)` of `ClassicalAnalysis/DistributionTheory/HalfLinePowerResidues.lean`. The
finite part subtracts `∑_{k<N} c_k xᵏ` on `(0, ∞)`, the continuation `∑_{k≤N} c_k xᵏ` on `(0, 1]`;
the difference integrates to `c_N/(μ + N + 1) + ∑_{k<N} c_k/(μ + k + 1)`. -/
theorem ofReal_finitePart_eq_halfLinePowerCont {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) {N : ℕ} {μ : ℝ} (h1 : -(N : ℝ) - 1 < μ)
    (h2 : N = 0 ∨ μ < -(N : ℝ)) :
    ((finitePart N μ g : ℝ) : ℂ) = halfLinePowerCont (fun x => (g x : ℂ)) N (μ + 1) := by
  set c : ℕ → ℝ := fun k => iteratedDeriv k g 0 / (k.factorial : ℝ) with hcdef
  have hcoef : ∀ k, halfLineTaylorCoeff (fun x => (g x : ℂ)) k = (c k : ℂ) := fun k => by
    rw [halfLineTaylorCoeff, iteratedDeriv_ofReal_comp hg, hcdef]
    push_cast
    rfl
  -- the real remainder of the continuation
  set r : ℝ → ℝ := fun t => g t - indicator (Ioc 0 1)
    (fun t => ∑ k ∈ Finset.range (N + 1), c k * t ^ k) t with hr
  have hR : ∀ t, halfLineRemainder (fun x => (g x : ℂ)) N t = (r t : ℂ) := fun t => by
    simp only [halfLineRemainder, halfLineMonomial, hcoef, hr]
    by_cases ht : t ∈ Ioc (0 : ℝ) 1
    · simp [indicator_of_mem ht]
    · simp [indicator_of_notMem ht]
  have hmellin : mellin (halfLineRemainder (fun x => (g x : ℂ)) N) ((μ : ℂ) + 1) =
      ((∫ t in Ioi (0 : ℝ), t ^ μ * r t : ℝ) : ℂ) := by
    rw [mellin, ← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [hR, add_sub_cancel_right, smul_eq_mul, Complex.ofReal_mul,
      Complex.ofReal_cpow (le_of_lt ht)]
  have hsum : ∑ k ∈ Finset.range (N + 1), halfLineTaylorCoeff (fun x => (g x : ℂ)) k /
      ((μ : ℂ) + 1 + k) = ((∑ k ∈ Finset.range (N + 1), c k / (μ + 1 + k) : ℝ) : ℂ) := by
    push_cast
    simp only [hcoef]
  rw [halfLinePowerCont, hmellin, hsum, ← Complex.ofReal_add, Complex.ofReal_inj]
  -- the real identity: `Fp = ∫ t^μ r + ∑_{k≤N} c_k/(μ + 1 + k)`
  have hlt : ∀ k ∈ Finset.range N, μ + k < -1 := fun k hk => by
    rcases h2 with h2 | h2
    · simp [h2] at hk
    · have : (k : ℝ) + 1 ≤ N := by exact_mod_cast Finset.mem_range.1 hk
      linarith
  have hN1 : -1 < μ + N := by linarith
  set D : ℝ → ℝ := fun t => t ^ μ * (indicator (Ioc 0 1)
    (fun t => ∑ k ∈ Finset.range (N + 1), c k * t ^ k) t - taylorAtZero g N t) with hD
  have hTc : ∀ t, taylorAtZero g N t = ∑ k ∈ Finset.range N, c k * t ^ k := fun t => rfl
  have hD1 : EqOn D (fun t => c N * t ^ (μ + N)) (Ioc 0 1) := fun t ht => by
    simp only [hD, indicator_of_mem ht, hTc, Finset.sum_range_succ, add_sub_cancel_left]
    rw [← rpow_mul_pow_eq_rpow_add ht.1]
    ring
  have hD2 : EqOn D (fun t => -∑ k ∈ Finset.range N, c k * t ^ (μ + k)) (Ioi 1) := fun t ht => by
    have ht0 : (0 : ℝ) < t := zero_lt_one.trans ht
    simp only [hD, indicator_of_notMem (fun h : t ∈ Ioc (0 : ℝ) 1 => absurd h.2 (not_le.2 ht)),
      hTc, zero_sub, mul_neg, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← rpow_mul_pow_eq_rpow_add ht0]
    ring
  have hDi1 : IntegrableOn D (Ioc 0 1) :=
    IntegrableOn.congr_fun (((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      (intervalIntegral.intervalIntegrable_rpow' hN1)).const_mul (c N)) hD1.symm
      measurableSet_Ioc
  have hDi2 : IntegrableOn D (Ioi 1) :=
    IntegrableOn.congr_fun ((integrable_finsetSum _ fun k hk =>
      (integrableOn_Ioi_rpow_of_lt (hlt k hk) zero_lt_one).const_mul (c k)).neg)
      hD2.symm measurableSet_Ioi
  have hDi : IntegrableOn D (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact hDi1.union hDi2
  have hDint : ∫ t in Ioi (0 : ℝ), D t = ∑ k ∈ Finset.range (N + 1), c k / (μ + 1 + k) := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, setIntegral_union Ioc_disjoint_Ioi_same
      measurableSet_Ioi hDi1 hDi2, setIntegral_congr_fun measurableSet_Ioc hD1,
      setIntegral_congr_fun measurableSet_Ioi hD2, integral_neg,
      integral_finsetSum _ fun k hk =>
        (integrableOn_Ioi_rpow_of_lt (hlt k hk) zero_lt_one).const_mul (c k),
      integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one,
      integral_rpow (Or.inl hN1), Finset.sum_range_succ]
    have hk : ∀ k ∈ Finset.range N, ∫ t in Ioi (1 : ℝ), c k * t ^ (μ + k) = -(c k / (μ + 1 + k)) :=
      fun k hk => by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt (hlt k hk) zero_lt_one, Real.one_rpow]
        ring_nf
    rw [Finset.sum_congr rfl hk, Finset.sum_neg_distrib, neg_neg, Real.one_rpow,
      Real.zero_rpow (by linarith : μ + N + 1 ≠ 0)]
    ring_nf
  have hFi := integrableOn_finitePart hg hc h1 h2
  have hsplit : ∀ t, t ^ μ * (g t - taylorAtZero g N t) = t ^ μ * r t + D t := fun t => by
    simp only [hr, hD]
    ring
  have hri : IntegrableOn (fun t => t ^ μ * r t) (Ioi 0) :=
    (hFi.sub hDi).congr_fun (fun t _ => by simp only [Pi.sub_apply, hsplit]; ring)
      measurableSet_Ioi
  rw [finitePart, funext hsplit, integral_add hri hDi, hDint]

/-! ## The spherical means -/

variable {m : ℕ} {φ : EuclideanPoint m → ℝ}

variable (m) in
/-- The `i`-th coordinate of `a_m Σ¹[φ](r) = ∫_{S^{m−1}} ω φ(rω) dσ(ω)`. -/
def sphereIntegralRadialCoord (i : Fin m) (φ : EuclideanPoint m → ℝ) (r : ℝ) : ℝ :=
  ∫ w, (w : EuclideanSpace ℝ (Fin m)) i * φ (r • euclideanSpaceEquiv m w) ∂sphereMeasure m

theorem contDiff_sphereIntegralRadialCoord (hφ : ContDiff ℝ ∞ φ) (i : Fin m) :
    ContDiff ℝ ∞ (sphereIntegralRadialCoord m i φ) := by
  have hK : ContDiffOn ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin m) =>
      φ (q.1 • euclideanSpaceEquiv m q.2)) univ :=
    (hφ.comp (contDiff_fst.smul ((euclideanSpaceEquiv m).contDiff.comp contDiff_snd))).contDiffOn
  have h := contDiffOn_integral_of_contDiffOn (μ := sphereMeasure m) isOpen_univ hK
    continuous_subtype_val (c := fun w : unitSphere m => (w : EuclideanSpace ℝ (Fin m)) i)
    (by fun_prop) isOpen_univ fun _ _ _ => mem_univ _
  rw [contDiffOn_univ] at h
  have heq : (fun x : ℝ => ∫ a : unitSphere m, (fun w : unitSphere m =>
      (w : EuclideanSpace ℝ (Fin m)) i) a *
      (fun q : ℝ × EuclideanSpace ℝ (Fin m) => φ (q.1 • euclideanSpaceEquiv m q.2))
        (x, (a : EuclideanSpace ℝ (Fin m))) ∂sphereMeasure m) = sphereIntegralRadialCoord m i φ :=
    funext fun r => by simp [sphereIntegralRadialCoord]
  rwa [heq] at h

theorem sphereIntegralRadial_eq_zero_of_le {R : ℝ} (h : ∀ x, R ≤ euclideanNorm x → φ x = 0)
    {r : ℝ} (hr : R ≤ |r|) : sphereIntegralRadial m φ r = 0 := by
  have : ∀ w : unitSphere m, φ (r • euclideanSpaceEquiv m w) = 0 := fun w =>
    h _ (by rw [euclideanNorm_smul_unitSphere]; exact hr)
  simp [sphereIntegralRadial, this]

theorem sphereIntegralRadialCoord_eq_zero_of_le {R : ℝ}
    (h : ∀ x, R ≤ euclideanNorm x → φ x = 0) (i : Fin m) {r : ℝ} (hr : R ≤ |r|) :
    sphereIntegralRadialCoord m i φ r = 0 := by
  have : ∀ w : unitSphere m, φ (r • euclideanSpaceEquiv m w) = 0 := fun w =>
    h _ (by rw [euclideanNorm_smul_unitSphere]; exact hr)
  simp [sphereIntegralRadialCoord, this]

theorem le_abs_of_notMem_Icc {R r : ℝ} (hr : r ∉ Icc (-R) R) : R ≤ |r| := by
  rw [mem_Icc, not_and_or, not_le, not_le] at hr
  exact le_abs.2 (hr.symm.imp le_of_lt fun h => by linarith)

theorem hasCompactSupport_sphereIntegralRadial (hcs : HasCompactSupport φ) :
    HasCompactSupport (sphereIntegralRadial m φ) := by
  obtain ⟨R, -, h⟩ := exists_eq_zero_of_hasCompactSupport hcs
  exact HasCompactSupport.intro (isCompact_Icc (a := -R) (b := R)) fun r hr =>
    sphereIntegralRadial_eq_zero_of_le h (le_abs_of_notMem_Icc hr)

theorem hasCompactSupport_sphereIntegralRadialCoord (hcs : HasCompactSupport φ) (i : Fin m) :
    HasCompactSupport (sphereIntegralRadialCoord m i φ) := by
  obtain ⟨R, -, h⟩ := exists_eq_zero_of_hasCompactSupport hcs
  exact HasCompactSupport.intro (isCompact_Icc (a := -R) (b := R)) fun r hr =>
    sphereIntegralRadialCoord_eq_zero_of_le h i (le_abs_of_notMem_Icc hr)

/-! ## The distributions `T_s` and `U_s` -/

variable (m) in
/-- **`⟨T_s, φ⟩ = a_m ⟨Fp r₊^{s+m−1}, Σ⁰[φ]⟩`** [BDKS05, §4 (i) at `p = 0`; Bra24b, Definition 2],
`a_m Σ⁰[φ]` being `sphereIntegralRadial m φ`. -/
def radialFinitePart (s : ℝ) (φ : EuclideanPoint m → ℝ) : ℝ :=
  finitePart (finitePartIndex (s + m - 1)) (s + m - 1) (sphereIntegralRadial m φ)

variable (m) in
/-- **The coordinates of `⟨U_s, φ⟩ = a_m ⟨Fp r₊^{s+m−1}, Σ¹[φ]⟩`** [BDKS05, §4 (ii) at `p = 0`;
Bra24b, Definition 2]. -/
def radialFinitePartCoord (i : Fin m) (s : ℝ) (φ : EuclideanPoint m → ℝ) : ℝ :=
  finitePart (finitePartIndex (s + m - 1)) (s + m - 1) (sphereIntegralRadialCoord m i φ)

/-- `r^{m−1} r^s = r^{s+m−1}`, `r > 0`, `m ≥ 1`. -/
theorem pow_sub_one_mul_rpow {r : ℝ} (hr : 0 < r) (hm : 0 < m) (s : ℝ) :
    r ^ (m - 1) * r ^ s = r ^ (s + m - 1) := by
  rw [← Real.rpow_natCast, ← Real.rpow_add hr, Nat.cast_sub (by omega : 1 ≤ m)]
  congr 1
  push_cast
  ring

variable (hm : 0 < m) (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
include hm hφ hcs

/-- `|y|^s φ` is integrable, `s > −m`. -/
theorem integrable_euclideanNorm_rpow_mul {s : ℝ} (hs : -(m : ℝ) < s) :
    Integrable (fun y : EuclideanPoint m => euclideanNorm y ^ s * φ y) := by
  have := (locallyIntegrable_euclideanNorm_rpow hm hs).integrable_smul_left_of_hasCompactSupport
    hφ.continuous hcs
  simpa [smul_eq_mul, mul_comm] using this

/-- **`T_s` is the function `|x|^s` for `s > −m`** [BDKS05, §4]: `⟨T_s, φ⟩ = ∫ |y|^s φ(y) dy`, by
polar integration. -/
theorem radialFinitePart_eq_integral {s : ℝ} (hs : -(m : ℝ) < s) :
    radialFinitePart m s φ = ∫ y, euclideanNorm y ^ s * φ y := by
  rw [integral_eq_integral_Ioi_integral_unitSphere hm
    (integrable_euclideanNorm_rpow_mul hm hφ hcs hs), radialFinitePart,
    finitePartIndex_of_lt (by linarith), finitePart]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  simp only [taylorAtZero_zero, sub_zero, euclideanNorm_smul_unitSphere, abs_of_pos hr,
    smul_eq_mul, integral_const_mul, sphereIntegralRadial]
  rw [← mul_assoc, pow_sub_one_mul_rpow hr hm]

/-- **`U_s` is the function `ω|x|^s` for `s > −m`** [BDKS05, §4]:
`⟨U_s, φ⟩_i = ∫ (yᵢ/|y|) |y|^s φ(y) dy`. -/
theorem radialFinitePartCoord_eq_integral (i : Fin m) {s : ℝ} (hs : -(m : ℝ) < s) :
    radialFinitePartCoord m i s φ = ∫ y, y i / euclideanNorm y * (euclideanNorm y ^ s * φ y) := by
  have hint : Integrable (fun y : EuclideanPoint m =>
      y i / euclideanNorm y * (euclideanNorm y ^ s * φ y)) := by
    refine (integrable_euclideanNorm_rpow_mul hm hφ hcs hs).mono ?_
      (Eventually.of_forall fun y => ?_)
    · refine AEStronglyMeasurable.mul ?_
        (integrable_euclideanNorm_rpow_mul hm hφ hcs hs).aestronglyMeasurable
      refine (Measurable.div (measurable_pi_apply i) ?_).aestronglyMeasurable
      unfold euclideanNorm euclideanNormSq
      fun_prop
    · rw [norm_mul]
      refine mul_le_of_le_one_left (norm_nonneg _) ?_
      have h0 : 0 ≤ euclideanNorm y := Real.sqrt_nonneg _
      rw [Real.norm_eq_abs, abs_div, abs_of_nonneg h0]
      exact div_le_one_of_le₀ (abs_apply_le_euclideanNorm y i) h0
  rw [integral_eq_integral_Ioi_integral_unitSphere hm hint, radialFinitePartCoord,
    finitePartIndex_of_lt (by linarith), finitePart]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hpt : ∀ w : unitSphere m, (r • euclideanSpaceEquiv m w) i /
      euclideanNorm (r • euclideanSpaceEquiv m w) * (euclideanNorm (r • euclideanSpaceEquiv m w) ^ s *
        φ (r • euclideanSpaceEquiv m w)) =
      r ^ s * ((w : EuclideanSpace ℝ (Fin m)) i * φ (r • euclideanSpaceEquiv m w)) := fun w => by
    rw [euclideanNorm_smul_unitSphere, abs_of_pos hr, Pi.smul_apply, smul_eq_mul,
      euclideanSpaceEquiv_apply_coord, mul_div_cancel_left₀ _ hr.ne']
    ring
  simp only [taylorAtZero_zero, sub_zero, smul_eq_mul, hpt, integral_const_mul,
    sphereIntegralRadialCoord]
  rw [← mul_assoc, pow_sub_one_mul_rpow hr hm]

/-- **`U_0 = ω`**, the higher-dimensional signum [BDKS05, §4, the first example]:
`⟨U_0, φ⟩_i = ∫ (yᵢ/|y|) φ(y) dy`. -/
theorem radialFinitePartCoord_zero_eq_integral (i : Fin m) :
    radialFinitePartCoord m i 0 φ = ∫ y, y i / euclideanNorm y * φ y := by
  have : (0 : ℝ) < m := by exact_mod_cast hm
  rw [radialFinitePartCoord_eq_integral hm hφ hcs i (by linarith)]
  simp

omit hm in
/-- **`T_s` is the continuation of `⟨ρ^s, φ⟩`** of `ClassicalAnalysis/RadialDistribution/RadialPowerResidues.lean`
[DSS92, III.5.2]: for `−N − 1 < s + m − 1 < −N` (or `N = 0`, `s > −m`),
`⟨T_s, φ⟩ = radialPowerCont m φ N s`. -/
theorem ofReal_radialFinitePart_eq_radialPowerCont {N : ℕ} {s : ℝ}
    (h1 : -(N : ℝ) - 1 < s + m - 1) (h2 : N = 0 ∨ s + m - 1 < -(N : ℝ)) :
    ((radialFinitePart m s φ : ℝ) : ℂ) = radialPowerCont m φ N s := by
  have hidx : finitePartIndex (s + m - 1) = N := by
    rcases h2 with h2 | h2
    · subst h2; exact finitePartIndex_of_lt (by simpa using h1)
    · exact finitePartIndex_of_strip h1 h2
  rw [radialFinitePart, hidx, ofReal_finitePart_eq_halfLinePowerCont
    (contDiff_sphereIntegralRadial hφ) (hasCompactSupport_sphereIntegralRadial hcs) h1 h2,
    radialPowerCont]
  congr 1
  push_cast
  ring

end ClassicalAnalysis
