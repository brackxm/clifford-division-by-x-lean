/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The finite part `Fp x₊^μ` on the real line

[BDKS05, §1] (plan item 10, `F1`). For `−n − 1 < μ < −n` the function `x₊^μ` is not locally
integrable, and the finite part subtracts from a test function its Taylor polynomial at `0`:
`⟨Fp x₊^μ, φ⟩ = ∫₀^∞ x^μ (φ(x) − ∑_{j<n} φ^{(j)}(0) xʲ/j!) dx` [BDKS05, (1.1)]; for `n = 0`,
`μ > −1`, it is the regular distribution `x₊^μ`. Here `μ` is real and `φ` smooth with compact
support:

* `taylorAtZero`, `finitePart` — the Taylor polynomial `∑_{j<n} φ^{(j)}(0) xʲ/j!` and the
  finite part, the integral above;
* `exists_abs_sub_taylorAtZero_le` — `|φ(x) − ∑_{j<n} φ^{(j)}(0)xʲ/j!| ≤ C xⁿ` on `[0, 1]`;
* `integrableOn_finitePart` — the integrand is integrable on `(0, ∞)` for `−n − 1 < μ` and
  `μ < −n` (or `n = 0`), so the finite part is an absolutely convergent integral;
* `tendsto_finitePart` — **the `ε`-limit form** [BDKS05, (1.1), second line]:
  `∫_ε^∞ x^μ φ + ∑_{j<n} φ^{(j)}(0)/j! ε^{μ+j+1}/(μ + j + 1) → ⟨Fp x₊^μ, φ⟩` as `ε → 0⁺`;
* `finitePart_mul_id` — **the multiplication rule** [BDKS05, Proposition 1.1 (i)],
  `x Fp x₊^μ = Fp x₊^{μ+1}`: `⟨Fp x₊^μ, xφ⟩ = ⟨Fp x₊^{μ+1}, φ⟩`, the index dropping by one;
* `finitePart_deriv`, `finitePart_deriv_of_strip` — **the derivative rule** [BDKS05,
  Proposition 1.1 (ii)], `(Fp x₊^μ)′ = μ Fp x₊^{μ−1}`, `μ ∉ {0, −1, −2, …}`:
  `−⟨Fp x₊^μ, φ′⟩ = μ ⟨Fp x₊^{μ−1}, φ⟩` for `−n − 1 < μ < −n` and for `μ > 0`, by the fundamental
  theorem of calculus on `(0, ∞)` for `x^μ (φ − ∑_{j≤n} φ^{(j)}(0)xʲ/j!)`, which vanishes at both
  ends;
* `iteratedDeriv_succ_id_mul`, `taylorAtZero_id_mul`, `hasDerivAt_taylorAtZero` — the Taylor
  polynomials of `xφ` and of `φ′` in terms of that of `φ`;
* `finitePart_add`, `finitePart_const_mul`, `finitePart_finsetSum` — linearity in `φ`;
  `finitePart_congr_Ioi` — the finite part sees only `(0, ∞)`: smooth functions equal there have
  the same derivatives at `0` (`iteratedDeriv_zero_eq_of_eqOn_Ioi`) and the same finite part.

The source's `μ` is complex and the rules hold for every `μ ∉ {0, −1, −2, …}`; the real `μ` here
cover every such real exponent. The continuation of `μ ↦ ∫₀^∞ x^μ φ` in Mellin form, with the
Taylor polynomial subtracted on `(0, 1]` only, is `ClassicalAnalysis/DistributionTheory/HalfLinePowerResidues.lean`
[DSS92, III.5.2]; `ClassicalAnalysis/RadialDistribution/FinitePartRadial.lean` proves that the two agree in every strip.
-/

@[expose] public section

noncomputable section

open Real Set Filter MeasureTheory Topology
open scoped ContDiff

namespace ClassicalAnalysis

/-- The Taylor polynomial of degree `< n` of `φ` at `0`, `∑_{j<n} φ^{(j)}(0) xʲ/j!`. -/
def taylorAtZero (φ : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, iteratedDeriv j φ 0 / (j.factorial : ℝ) * x ^ j

/-- **The finite part** `⟨Fp x₊^μ, φ⟩ = ∫₀^∞ x^μ (φ(x) − ∑_{j<n} φ^{(j)}(0) xʲ/j!) dx`
[BDKS05, (1.1)], meant for `−n − 1 < μ < −n`, or `n = 0` and `μ > −1`. -/
def finitePart (n : ℕ) (μ : ℝ) (φ : ℝ → ℝ) : ℝ :=
  ∫ x in Ioi 0, x ^ μ * (φ x - taylorAtZero φ n x)

@[simp] theorem taylorAtZero_zero (φ : ℝ → ℝ) (x : ℝ) : taylorAtZero φ 0 x = 0 := by
  simp [taylorAtZero]

theorem taylorAtZero_zero_fun (φ : ℝ → ℝ) : taylorAtZero φ 0 = 0 :=
  funext (taylorAtZero_zero φ)

/-- mathlib's Taylor polynomial `taylorWithinEval` of degree `n` on `[0, b]` at `0` is
`taylorAtZero` with `n + 1` terms. -/
theorem taylorWithinEval_Icc_eq_taylorAtZero {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {b : ℝ}
    (hb : 0 < b) (n : ℕ) (x : ℝ) :
    taylorWithinEval φ n (Icc 0 b) 0 x = taylorAtZero φ (n + 1) x := by
  rw [taylor_within_apply, taylorAtZero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hb)
    (hφ.contDiffAt.of_le (mod_cast le_top)) (left_mem_Icc.2 hb.le), smul_eq_mul, sub_zero]
  ring

/-- **Taylor's bound at `0`**: `|φ(x) − ∑_{j<n} φ^{(j)}(0)xʲ/j!| ≤ C xⁿ` on `[0, 1]`. -/
theorem exists_abs_sub_taylorAtZero_le {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (n : ℕ) :
    ∃ C, ∀ x ∈ Icc (0 : ℝ) 1, |φ x - taylorAtZero φ n x| ≤ C * x ^ n := by
  rcases n with _ | k
  · obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (f := φ)
      (s := Icc (0 : ℝ) 1) hφ.continuous.continuousOn
    exact ⟨C, fun x hx => by simpa using hC x hx⟩
  · obtain ⟨C, hC⟩ := exists_taylor_mean_remainder_bound (f := φ) (n := k)
      ((hφ.of_le (mod_cast le_top)).contDiffOn)
    refine ⟨C, fun x hx => ?_⟩
    have := hC x hx
    rwa [taylorWithinEval_Icc_eq_taylorAtZero hφ zero_lt_one, sub_zero, Real.norm_eq_abs] at this

/-- For `x > 0`, `x^μ xʲ = x^{μ+j}`. -/
theorem rpow_mul_pow_eq_rpow_add {x : ℝ} (hx : 0 < x) (μ : ℝ) (j : ℕ) :
    x ^ μ * x ^ j = x ^ (μ + j) := by
  rw [rpow_add hx, rpow_natCast]

/-- `x^μ (φ − ∑_{j<n} φ^{(j)}(0)xʲ/j!)`, for `φ` vanishing beyond `R`, is
`−∑_{j<n} φ^{(j)}(0)/j! x^{μ+j}` beyond `R`. -/
theorem rpow_mul_sub_taylorAtZero_of_eq_zero {φ : ℝ → ℝ} {x : ℝ} (hx : 0 < x) (hφx : φ x = 0)
    (n : ℕ) (μ : ℝ) :
    x ^ μ * (φ x - taylorAtZero φ n x) =
      -∑ j ∈ Finset.range n, iteratedDeriv j φ 0 / (j.factorial : ℝ) * x ^ (μ + j) := by
  rw [hφx, zero_sub, mul_neg, taylorAtZero, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← rpow_mul_pow_eq_rpow_add hx]
  ring

/-- A function with compact support vanishes beyond some `R > 0`. -/
theorem exists_eq_zero_of_lt_of_hasCompactSupport {φ : ℝ → ℝ} (hc : HasCompactSupport φ) :
    ∃ R > 0, ∀ x, R < x → φ x = 0 := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
  refine ⟨max R 1, by positivity, fun x hx => image_eq_zero_of_notMem_tsupport fun h => ?_⟩
  have := hR h
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at this
  linarith [le_abs_self x, le_max_left R 1]

/-- **The finite-part integrand is integrable** on `(0, ∞)` for `−n − 1 < μ` and `μ < −n` (or
`n = 0`): near `0` by Taylor's bound, beyond `1` by the compact support of `φ` and the
integrability of `x^{μ+j}`, `μ + j < −1`. -/
theorem integrableOn_finitePart {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    {n : ℕ} {μ : ℝ} (h1 : -(n : ℝ) - 1 < μ) (h2 : n = 0 ∨ μ < -(n : ℝ)) :
    IntegrableOn (fun x => x ^ μ * (φ x - taylorAtZero φ n x)) (Ioi 0) := by
  have hcont : ContinuousOn (fun x => x ^ μ * (φ x - taylorAtZero φ n x)) (Ioi 0) := by
    refine ContinuousOn.mul (fun x hx => (continuousAt_rpow_const x μ
      (Or.inl (ne_of_gt hx))).continuousWithinAt) ?_
    refine (hφ.continuous.sub ?_).continuousOn
    unfold taylorAtZero
    fun_prop
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · obtain ⟨C, hC⟩ := exists_abs_sub_taylorAtZero_le hφ n
    have hint : IntegrableOn (fun x : ℝ => |C| * x ^ (μ + n)) (Ioc 0 1) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))).const_mul _
    refine hint.mono' ((hcont.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc)
      ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun x hx => ?_))
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (rpow_pos_of_pos hx.1 μ),
      ← rpow_mul_pow_eq_rpow_add hx.1, mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((hC x (Ioc_subset_Icc_self hx)).trans
      (mul_le_mul_of_nonneg_right (le_abs_self C) (pow_nonneg hx.1.le n)))
      (rpow_nonneg hx.1.le μ)
  · obtain ⟨R, -, hR⟩ := exists_eq_zero_of_lt_of_hasCompactSupport hc
    -- `x^μ φ` agrees on `(1, ∞)` with the continuous compactly supported `(max x 1)^μ φ`
    have hreg : IntegrableOn (fun x => x ^ μ * φ x) (Ioi 1) := by
      have hg : Integrable (fun x : ℝ => max x 1 ^ μ * φ x) := by
        refine Continuous.integrable_of_hasCompactSupport ?_ hc.mul_left
        exact ((continuous_id.max continuous_const).rpow_const fun x =>
          Or.inl (by positivity)).mul hφ.continuous
      refine hg.integrableOn.congr_fun (fun x hx => ?_) measurableSet_Ioi
      dsimp only
      rw [max_eq_left (le_of_lt hx)]
    have hpoly : IntegrableOn (fun x => ∑ j ∈ Finset.range n,
        iteratedDeriv j φ 0 / (j.factorial : ℝ) * x ^ (μ + j)) (Ioi 1) := by
      refine integrable_finsetSum _ fun j hj => (integrableOn_Ioi_rpow_of_lt ?_
        zero_lt_one).const_mul _
      rcases h2 with h2 | h2
      · simp [h2] at hj
      · have : (j : ℝ) + 1 ≤ n := by exact_mod_cast Finset.mem_range.1 hj
        linarith
    refine (hreg.sub hpoly).congr_fun (fun x hx => ?_) measurableSet_Ioi
    have hx0 : (0 : ℝ) < x := zero_lt_one.trans hx
    simp only [Pi.sub_apply, taylorAtZero, mul_sub, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← rpow_mul_pow_eq_rpow_add hx0]
    ring

/-! ## The `ε`-limit form -/

/-- **The `ε`-limit form of the finite part** [BDKS05, (1.1), second line], `−n − 1 < μ < −n`:
`∫_ε^∞ x^μ φ + ∑_{j<n} φ^{(j)}(0)/j! ε^{μ+j+1}/(μ + j + 1) → ⟨Fp x₊^μ, φ⟩`, `ε → 0⁺`. -/
theorem tendsto_finitePart {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    {n : ℕ} {μ : ℝ} (h1 : -(n : ℝ) - 1 < μ) (h2 : n = 0 ∨ μ < -(n : ℝ)) :
    Tendsto (fun ε : ℝ => (∫ x in Ioi ε, x ^ μ * φ x) + ∑ j ∈ Finset.range n,
        iteratedDeriv j φ 0 / (j.factorial : ℝ) * (ε ^ (μ + j + 1) / (μ + j + 1)))
      (𝓝[>] 0) (𝓝 (finitePart n μ φ)) := by
  set F := fun x : ℝ => x ^ μ * (φ x - taylorAtZero φ n x) with hF
  have hFi := integrableOn_finitePart hφ hc h1 h2
  have hlt : ∀ j ∈ Finset.range n, μ + j < -1 := fun j hj => by
    rcases h2 with h2 | h2
    · simp [h2] at hj
    · have : (j : ℝ) + 1 ≤ n := by exact_mod_cast Finset.mem_range.1 hj
      linarith
  -- for `ε > 0` the expression is `∫_ε^∞ F`
  have heq : ∀ ε : ℝ, 0 < ε → (∫ x in Ioi ε, x ^ μ * φ x) + ∑ j ∈ Finset.range n,
      iteratedDeriv j φ 0 / (j.factorial : ℝ) * (ε ^ (μ + j + 1) / (μ + j + 1)) = ∫ x in Ioi ε, F x := by
    intro ε hε
    have hFε : IntegrableOn F (Ioi ε) := hFi.mono_set (Ioi_subset_Ioi hε.le)
    have hpoly : ∀ j ∈ Finset.range n,
        IntegrableOn (fun x => iteratedDeriv j φ 0 / (j.factorial : ℝ) * x ^ (μ + j)) (Ioi ε) :=
      fun j hj => (integrableOn_Ioi_rpow_of_lt (hlt j hj) hε).const_mul _
    have hsplit : EqOn (fun x => x ^ μ * φ x) (fun x => F x + ∑ j ∈ Finset.range n,
        iteratedDeriv j φ 0 / (j.factorial : ℝ) * x ^ (μ + j)) (Ioi ε) := fun x hx => by
      have hx0 : 0 < x := hε.trans hx
      simp only [hF, taylorAtZero, mul_sub, Finset.mul_sum]
      have : ∀ j ∈ Finset.range n, x ^ μ * (iteratedDeriv j φ 0 / (j.factorial : ℝ) * x ^ j) =
          iteratedDeriv j φ 0 / (j.factorial : ℝ) * x ^ (μ + j) := fun j _ => by
        rw [← rpow_mul_pow_eq_rpow_add hx0]; ring
      rw [Finset.sum_congr rfl this]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hsplit, integral_add hFε
      (integrable_finsetSum _ hpoly), integral_finsetSum _ hpoly, add_assoc,
      ← Finset.sum_add_distrib]
    convert add_zero _ using 2
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (hlt j hj) hε, add_assoc]
    ring
  -- `∫_ε^∞ F = ∫_0^∞ F − ∫_0^ε F`, and the primitive is continuous at `0`
  have hprim : Tendsto (fun ε => ∫ x in (0 : ℝ)..ε, F x) (𝓝[>] 0) (𝓝 0) := by
    have hcw : ContinuousWithinAt (fun ε => ∫ x in (0 : ℝ)..ε, F x) (Icc 0 1) 0 := by
      have := intervalIntegral.continuousOn_primitive_interval' (a := 0) (b₁ := 0) (b₂ := 1)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2
          (hFi.mono_set Ioc_subset_Ioi_self)) left_mem_uIcc
      rw [uIcc_of_le zero_le_one] at this
      exact this 0 (left_mem_Icc.2 zero_le_one)
    have := hcw.tendsto
    rw [intervalIntegral.integral_same] at this
    exact this.mono_left (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one)
      Ioo_subset_Icc_self))
  have hsum : ∀ ε : ℝ, 0 < ε → ∫ x in Ioi ε, F x = finitePart n μ φ - ∫ x in (0 : ℝ)..ε, F x := by
    intro ε hε
    rw [finitePart, ← hF, ← Ioc_union_Ioi_eq_Ioi hε.le, setIntegral_union Ioc_disjoint_Ioi_same
      measurableSet_Ioi (hFi.mono_set Ioc_subset_Ioi_self) (hFi.mono_set (Ioi_subset_Ioi hε.le)),
      intervalIntegral.integral_of_le hε.le]
    ring
  have := (tendsto_const_nhds (x := finitePart n μ φ)).sub hprim
  rw [sub_zero] at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [heq ε hε, hsum ε hε]

/-! ## The multiplication rule -/

/-- `(xφ)^{(j+1)} = (j + 1)φ^{(j)} + xφ^{(j+1)}`. -/
theorem iteratedDeriv_succ_id_mul {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (j : ℕ) :
    iteratedDeriv (j + 1) (fun x => x * φ x) =
      fun x => (j + 1) * iteratedDeriv j φ x + x * iteratedDeriv (j + 1) φ x := by
  have hd : ∀ i : ℕ, Differentiable ℝ (iteratedDeriv i φ) := fun i =>
    hφ.differentiable_iteratedDeriv i (mod_cast WithTop.coe_lt_top _)
  induction j with
  | zero =>
    ext x
    rw [iteratedDeriv_one, iteratedDeriv_zero, iteratedDeriv_one]
    refine ((hasDerivAt_id' x).mul ((hφ.differentiable (by simp)) x).hasDerivAt).deriv.trans ?_
    push_cast
    ring
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    ext x
    refine ((((hd j x).hasDerivAt.const_mul ((j : ℝ) + 1)).add
      ((hasDerivAt_id' x).mul (hd (j + 1) x).hasDerivAt)).deriv).trans ?_
    rw [← iteratedDeriv_succ, ← iteratedDeriv_succ]
    push_cast
    ring

/-- `(xφ)^{(j+1)}(0) = (j + 1) φ^{(j)}(0)`. -/
theorem iteratedDeriv_succ_id_mul_at_zero {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (j : ℕ) :
    iteratedDeriv (j + 1) (fun x => x * φ x) 0 = (j + 1) * iteratedDeriv j φ 0 := by
  rw [iteratedDeriv_succ_id_mul hφ j]
  simp

/-- The Taylor coefficients of `xφ`: `(xφ)^{(j+1)}(0)/(j + 1)! = φ^{(j)}(0)/j!`. -/
theorem iteratedDeriv_succ_id_mul_zero_div {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (j : ℕ) :
    iteratedDeriv (j + 1) (fun x => x * φ x) 0 / ((j + 1).factorial : ℝ) =
      iteratedDeriv j φ 0 / (j.factorial : ℝ) := by
  rw [iteratedDeriv_succ_id_mul_at_zero hφ j, Nat.factorial_succ]
  push_cast
  have : (j.factorial : ℝ) ≠ 0 := by positivity
  field_simp

/-- The Taylor polynomial of `xφ` is `x` times that of `φ`, of one degree less. -/
theorem taylorAtZero_id_mul {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (n : ℕ) (x : ℝ) :
    taylorAtZero (fun x => x * φ x) n x = x * taylorAtZero φ (n - 1) x := by
  rcases n with _ | k
  · simp
  rw [taylorAtZero, Finset.sum_range_succ', Nat.add_sub_cancel, taylorAtZero, Finset.mul_sum]
  simp only [iteratedDeriv_zero, zero_mul, Nat.factorial_zero, Nat.cast_one, div_one, pow_zero,
    mul_one, add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [iteratedDeriv_succ_id_mul hφ j]
  simp only [zero_mul, add_zero]
  rw [Nat.factorial_succ]
  push_cast
  field_simp
  ring

/-- **The multiplication rule** `x Fp x₊^μ = Fp x₊^{μ+1}` [BDKS05, Proposition 1.1 (i)]:
`⟨Fp x₊^μ, xφ⟩ = ⟨Fp x₊^{μ+1}, φ⟩`, the index `n` of the strip `−n − 1 < μ < −n` dropping by one
(and staying `0` for `μ > −1`). -/
theorem finitePart_mul_id {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (n : ℕ) (μ : ℝ) :
    finitePart n μ (fun x => x * φ x) = finitePart (n - 1) (μ + 1) φ := by
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  simp only
  rw [taylorAtZero_id_mul hφ, rpow_add_one (ne_of_gt hx)]
  ring

/-! ## The derivative rule -/

/-- The derivative of the Taylor polynomial of `φ` is the Taylor polynomial of `φ′`, one degree
less. -/
theorem hasDerivAt_taylorAtZero (φ : ℝ → ℝ) (N : ℕ) (x : ℝ) :
    HasDerivAt (taylorAtZero φ N) (taylorAtZero (deriv φ) (N - 1) x) x := by
  induction N with
  | zero =>
    rw [taylorAtZero_zero_fun, Nat.zero_sub, taylorAtZero_zero]
    exact hasDerivAt_const x 0
  | succ N ih =>
    have hT : taylorAtZero φ (N + 1) =
        fun y => taylorAtZero φ N y + iteratedDeriv N φ 0 / (N.factorial : ℝ) * y ^ N := by
      ext y; rw [taylorAtZero, Finset.sum_range_succ]; rfl
    rw [hT]
    convert ih.add ((hasDerivAt_pow N x).const_mul (iteratedDeriv N φ 0 / (N.factorial : ℝ))) using 1
    rcases N with _ | N
    · simp [taylorAtZero]
    rw [Nat.add_sub_cancel, Nat.add_sub_cancel, taylorAtZero, Finset.sum_range_succ, taylorAtZero,
      ← iteratedDeriv_succ', Nat.factorial_succ]
    push_cast
    field_simp

/-- **The derivative rule** `(Fp x₊^μ)′ = μ Fp x₊^{μ−1}` [BDKS05, Proposition 1.1 (ii)] in the
form `−⟨Fp x₊^μ, φ′⟩ = μ ⟨Fp x₊^{μ−1}, φ⟩`, for `−N < μ < −N + 1`, `N ≥ 1`, or `N = 0` and
`μ > 0`; `φ′` is paired with the index `N − 1` and `φ` with `N`. The function
`x^μ (φ − ∑_{j<N} φ^{(j)}(0)xʲ/j!)` tends to `0` at `0⁺` and at `∞`, and its derivative is
integrable on `(0, ∞)`. -/
theorem finitePart_deriv {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) {N : ℕ}
    {μ : ℝ} (h1 : -(N : ℝ) < μ) (h2 : N = 0 ∨ μ < -(N : ℝ) + 1) :
    -finitePart (N - 1) μ (deriv φ) = μ * finitePart N (μ - 1) φ := by
  set ψ := fun x => φ x - taylorAtZero φ N x with hψ
  set ψ' := fun x => deriv φ x - taylorAtZero (deriv φ) (N - 1) x with hψ'
  have hdψ : ∀ x, HasDerivAt ψ (ψ' x) x := fun x =>
    ((hφ.differentiable (by simp)) x).hasDerivAt.sub (hasDerivAt_taylorAtZero φ N x)
  set f := fun x : ℝ => x ^ μ * ψ x with hf
  have hderiv : ∀ x ∈ Ioi (0 : ℝ),
      HasDerivAt f (μ * x ^ (μ - 1) * ψ x + x ^ μ * ψ' x) x := fun x hx =>
    (hasDerivAt_rpow_const (Or.inl (ne_of_gt hx))).mul (hdψ x)
  have hφ' : ContDiff ℝ ∞ (deriv φ) := (contDiff_infty_iff_deriv.1 hφ).2
  have int1 : IntegrableOn (fun x => x ^ (μ - 1) * ψ x) (Ioi 0) :=
    integrableOn_finitePart hφ hc (by linarith) (h2.imp id fun h => by linarith)
  have int2 : IntegrableOn (fun x => x ^ μ * ψ' x) (Ioi 0) := by
    refine integrableOn_finitePart hφ' hc.deriv ?_ ?_
    · rcases Nat.eq_zero_or_pos N with h | h
      · subst h; rcases h2 with h2 | h2 <;> simp at h1 h2 ⊢ <;> linarith
      · rw [Nat.cast_sub h]; push_cast; linarith
    · rcases le_or_gt N 1 with h | h
      · exact Or.inl (by omega)
      · rcases h2 with h2 | h2
        · omega
        · right; rw [Nat.cast_sub h.le]; push_cast; linarith
  have hint : IntegrableOn (fun x => μ * x ^ (μ - 1) * ψ x + x ^ μ * ψ' x) (Ioi 0) := by
    refine IntegrableOn.congr_fun ((int1.const_mul μ).add int2) (fun x _ => ?_) measurableSet_Ioi
    simp only [Pi.add_apply]; ring
  -- `f(0) = 0` and `f → 0` at `0⁺`, by Taylor's bound `|ψ| ≤ C x^N`
  obtain ⟨C, hC⟩ := exists_abs_sub_taylorAtZero_le hφ N
  have hNμ : 0 < μ + N := by linarith
  have hf0 : f 0 = 0 := by
    have := hC 0 (left_mem_Icc.2 zero_le_one)
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; rcases h2 with h2 | h2 <;>
        simp [hf, zero_rpow (show μ ≠ 0 by simp at h1; linarith)]
    · simp only [hf, hψ]
      rw [zero_pow (by omega), mul_zero, abs_nonpos_iff] at this
      rw [this, mul_zero]
  have hcont : ContinuousWithinAt f (Ici 0) 0 := by
    rw [ContinuousWithinAt, hf0]
    have hlim : Tendsto (fun x : ℝ => |C| * x ^ (μ + N)) (𝓝[Ici 0] 0) (𝓝 0) := by
      have := ((continuousAt_rpow_const 0 (μ + N) (Or.inr hNμ.le)).const_mul |C|).tendsto
      rw [zero_rpow (ne_of_gt hNμ), mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds zero_lt_one)] with x hx
    rcases eq_or_lt_of_le (show (0 : ℝ) ≤ x from hx.1) with h | h
    · subst h; rw [hf0, norm_zero, zero_rpow (ne_of_gt hNμ), mul_zero]
    · rw [Real.norm_eq_abs, hf, abs_mul, abs_of_pos (rpow_pos_of_pos h μ),
        ← rpow_mul_pow_eq_rpow_add h, mul_left_comm]
      gcongr
      exact (hC x ⟨h.le, hx.2.le⟩).trans (by gcongr; exact le_abs_self C)
  -- `f → 0` at `∞`: beyond the support it is `−∑ φ^{(j)}(0)/j! x^{μ+j}`, `μ + j < 0`
  have hlim : Tendsto f atTop (𝓝 0) := by
    obtain ⟨R, hR0, hR⟩ := exists_eq_zero_of_lt_of_hasCompactSupport hc
    have hsum : Tendsto (fun x : ℝ => -∑ j ∈ Finset.range N,
        iteratedDeriv j φ 0 / (j.factorial : ℝ) * x ^ (μ + j)) atTop (𝓝 0) := by
      rw [← neg_zero]
      refine Tendsto.neg ?_
      rw [show (0 : ℝ) = ∑ j ∈ Finset.range N, (0 : ℝ) by simp]
      refine tendsto_finsetSum _ fun j hj => ?_
      have hj : μ + j < 0 := by
        rcases h2 with h2 | h2
        · simp [h2] at hj
        · have : (j : ℝ) + 1 ≤ N := by exact_mod_cast Finset.mem_range.1 hj
          linarith
      simpa using (tendsto_rpow_neg_atTop (y := -(μ + j)) (by linarith)).const_mul
        (iteratedDeriv j φ 0 / (j.factorial : ℝ))
    refine hsum.congr' ?_
    filter_upwards [eventually_gt_atTop R] with x hx
    exact (rpow_mul_sub_taylorAtZero_of_eq_zero (hR0.trans hx) (hR x hx) N μ).symm
  have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint hlim
  rw [hf0, sub_zero, integral_add (IntegrableOn.congr_fun (int1.const_mul μ) (fun x _ => by ring)
    measurableSet_Ioi) int2] at hFTC
  simp only [mul_assoc] at hFTC
  rw [integral_const_mul] at hFTC
  simp only [finitePart]
  linarith

/-- **The derivative rule in the strip** `−n − 1 < μ < −n` [BDKS05, Proposition 1.1 (ii)]:
`−⟨Fp x₊^μ, φ′⟩ = μ ⟨Fp x₊^{μ−1}, φ⟩`, with `μ − 1` in the next strip. -/
theorem finitePart_deriv_of_strip {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    {n : ℕ} {μ : ℝ} (h1 : -(n : ℝ) - 1 < μ) (h2 : μ < -(n : ℝ)) :
    -finitePart n μ (deriv φ) = μ * finitePart (n + 1) (μ - 1) φ := by
  have := finitePart_deriv hφ hc (N := n + 1) (by push_cast; linarith)
    (Or.inr (by push_cast; linarith))
  rwa [Nat.add_sub_cancel] at this

/-! ## Linearity and locality -/

theorem taylorAtZero_add {g₁ g₂ : ℝ → ℝ} (h₁ : ContDiff ℝ ∞ g₁) (h₂ : ContDiff ℝ ∞ g₂) (n : ℕ)
    (x : ℝ) : taylorAtZero (fun y => g₁ y + g₂ y) n x = taylorAtZero g₁ n x + taylorAtZero g₂ n x := by
  simp only [taylorAtZero, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show (fun y => g₁ y + g₂ y) = g₁ + g₂ from rfl,
    iteratedDeriv_add (h₁.contDiffAt.of_le (mod_cast le_top)) (h₂.contDiffAt.of_le (mod_cast le_top))]
  ring

theorem taylorAtZero_const_mul {g : ℝ → ℝ} (h : ContDiff ℝ ∞ g) (c : ℝ) (n : ℕ) (x : ℝ) :
    taylorAtZero (fun y => c * g y) n x = c * taylorAtZero g n x := by
  simp only [taylorAtZero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [iteratedDeriv_const_mul c (h.contDiffAt.of_le (mod_cast le_top))]
  ring

/-- **The finite part is additive** on smooth compactly supported functions, in its range. -/
theorem finitePart_add {g₁ g₂ : ℝ → ℝ} (h₁ : ContDiff ℝ ∞ g₁) (c₁ : HasCompactSupport g₁)
    (h₂ : ContDiff ℝ ∞ g₂) (c₂ : HasCompactSupport g₂) {n : ℕ} {μ : ℝ} (h1 : -(n : ℝ) - 1 < μ)
    (h2 : n = 0 ∨ μ < -(n : ℝ)) :
    finitePart n μ (fun y => g₁ y + g₂ y) = finitePart n μ g₁ + finitePart n μ g₂ := by
  rw [finitePart, finitePart, finitePart, ← integral_add (integrableOn_finitePart h₁ c₁ h1 h2)
    (integrableOn_finitePart h₂ c₂ h1 h2)]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
  simp only [taylorAtZero_add h₁ h₂]
  ring

/-- The finite part is homogeneous. -/
theorem finitePart_const_mul {g : ℝ → ℝ} (h : ContDiff ℝ ∞ g) (c : ℝ) (n : ℕ) (μ : ℝ) :
    finitePart n μ (fun y => c * g y) = c * finitePart n μ g := by
  rw [finitePart, finitePart, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
  simp only [taylorAtZero_const_mul h]
  ring

/-- A finite sum of compactly supported functions has compact support. -/
theorem hasCompactSupport_finsetSum {ι : Type*} (I : Finset ι) {g : ι → ℝ → ℝ}
    (hc : ∀ i ∈ I, HasCompactSupport (g i)) : HasCompactSupport (fun y => ∑ i ∈ I, g i y) := by
  classical
  induction I using Finset.induction_on with
  | empty => exact HasCompactSupport.zero
  | insert a I ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hc a (Finset.mem_insert_self a I)).add (ih fun i hi => hc i (Finset.mem_insert_of_mem hi))

/-- The finite part of a finite sum. -/
theorem finitePart_finsetSum {ι : Type*} (I : Finset ι) {g : ι → ℝ → ℝ}
    (hg : ∀ i ∈ I, ContDiff ℝ ∞ (g i)) (hc : ∀ i ∈ I, HasCompactSupport (g i)) {n : ℕ} {μ : ℝ}
    (h1 : -(n : ℝ) - 1 < μ) (h2 : n = 0 ∨ μ < -(n : ℝ)) :
    finitePart n μ (fun y => ∑ i ∈ I, g i y) = ∑ i ∈ I, finitePart n μ (g i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [finitePart, taylorAtZero]
  | insert a I ha ih =>
    have hsm : ContDiff ℝ ∞ (fun y => ∑ i ∈ I, g i y) :=
      ContDiff.sum fun i hi => hg i (Finset.mem_insert_of_mem hi)
    have hsc := hasCompactSupport_finsetSum I fun i hi => hc i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    rw [finitePart_add (hg a (Finset.mem_insert_self a I)) (hc a (Finset.mem_insert_self a I)) hsm hsc
      h1 h2, ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))
      (fun i hi => hc i (Finset.mem_insert_of_mem hi))]

/-- Smooth functions equal on `(0, ∞)` have equal derivatives at `0`. -/
theorem iteratedDeriv_zero_eq_of_eqOn_Ioi {g₁ g₂ : ℝ → ℝ} (h₁ : ContDiff ℝ ∞ g₁)
    (h₂ : ContDiff ℝ ∞ g₂) (h : EqOn g₁ g₂ (Ioi 0)) (k : ℕ) :
    iteratedDeriv k g₁ 0 = iteratedDeriv k g₂ 0 := by
  have hEq : EqOn (iteratedDeriv k g₁) (iteratedDeriv k g₂) (Ioi 0) := by
    induction k with
    | zero => simpa using h
    | succ k ih => rw [iteratedDeriv_succ, iteratedDeriv_succ]; exact ih.deriv isOpen_Ioi
  have c₁ := ((h₁.continuous_iteratedDeriv k (mod_cast le_top)).tendsto 0).mono_left
    (nhdsWithin_le_nhds (s := Ioi 0))
  have c₂ := ((h₂.continuous_iteratedDeriv k (mod_cast le_top)).tendsto 0).mono_left
    (nhdsWithin_le_nhds (s := Ioi 0))
  refine tendsto_nhds_unique c₁ (c₂.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with x hx using (hEq hx).symm

/-- **The finite part sees only `(0, ∞)`**: smooth functions equal there have equal finite parts. -/
theorem finitePart_congr_Ioi {g₁ g₂ : ℝ → ℝ} (h₁ : ContDiff ℝ ∞ g₁) (h₂ : ContDiff ℝ ∞ g₂)
    (h : EqOn g₁ g₂ (Ioi 0)) (n : ℕ) (μ : ℝ) : finitePart n μ g₁ = finitePart n μ g₂ := by
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  simp only [taylorAtZero, iteratedDeriv_zero_eq_of_eqOn_Ioi h₁ h₂ h, h hx]

end ClassicalAnalysis
