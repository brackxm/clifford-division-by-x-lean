/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DistributionTheory.FinitePart
public import ClassicalAnalysis.Calculus.TaylorRemainderSmooth

/-!
# The monomial pseudofunctions `Fp x₊^{−n}` and the division lemma

[BDS04, §1]. At the negative integers `μ = −n` the finite part `Fp x₊^μ` of
`ClassicalAnalysis/DistributionTheory/FinitePart.lean` has a pole; changing its definition gives the monomial
pseudofunctions `Fp x₊^{−n}`, `n ∈ ℕ`,

`⟨Fp x₊^{−n}, φ⟩ = lim_{ε→0⁺} (∫_ε^∞ x^{−n}φ dx + φ(0) ε^{−n+1}/(−n + 1) + ⋯
  + φ^{(n−2)}(0)/(n − 2)! ε^{−1}/(−1) + φ^{(n−1)}(0)/(n − 1)! ln ε)`.

Here `φ` is real, smooth with compact support:

* `pseudofunction` — the pseudofunction in closed form,
  `∫₀¹ x^{−n}(φ − ∑_{j<n} φ^{(j)}(0)xʲ/j!) + ∫₁^∞ x^{−n}φ + ∑_{j<n−1} φ^{(j)}(0)/j! /(j − n + 1)`,
  which at `n = 0` is the Heaviside function `Y = Fp x₊⁰` (`pseudofunction_zero`);
* `tendsto_pseudofunction` — **the `ε`-limit form above** (`n ≥ 1`);
* `pseudofunction_mul_id` — **the multiplication rule** `x Fp x₊^{−n−1} = Fp x₊^{−n}`, with
  `x Fp x₊^{−1} = Y` at `n = 0`;
* `pseudofunction_deriv` — **the derivative rule**
  `(d/dx) Fp x₊^{−n} = −n Fp x₊^{−n−1} + (−1)ⁿ/n! δ⁽ⁿ⁾`, in the form
  `−⟨Fp x₊^{−n}, φ′⟩ = −n⟨Fp x₊^{−n−1}, φ⟩ + φ⁽ⁿ⁾(0)/n!`, by integration by parts on `(0, 1]` and
  on `(1, ∞)`;
* `finitePart_neg_eq_pseudofunction` — when `φ^{(n−1)}(0) = 0` the finite part of the strip
  formula converges at `μ = −n` and is the pseudofunction: so for even (odd) `φ` the finite part
  at the even (odd) negative integers is the pseudofunction;
* `finitePartPow` — `Fp x₊^μ` for every real `μ`, the pseudofunction at `μ = −n`, `n ≥ 1`;
* `finitePartPow_sub_natCast`, `integral_pow_mul_eq_finitePartPow` — **[BDS04, Lemma 1.1]**:
  `⟨Fp x₊^μ, ψ⟩ = ⟨Fp x₊^{μ−k}, xᵏψ⟩` for `μ ∉ {0, 1, …, k − 1}`, and
  `⟨x₊ⁿ, ψ⟩ = ⟨Fp x₊^{n−k}, xᵏψ⟩` for `n < k`;
* `exists_contDiff_eq_pow_mul` — a test function with `φ(0) = ⋯ = φ^{(k−1)}(0) = 0` is `xᵏψ`, `ψ`
  a test function (Hadamard's division, `exists_contDiff_taylor_remainder`).
* `finitePartTrunc`, `finitePartPow_eq_finitePartTrunc` — one closed form of `Fp x₊^μ` for every
  real `μ`, the Taylor polynomial with `N` terms subtracted on `(0, 1]` only,
  `∫₀¹ x^μ(g − ∑_{j<N} cⱼxʲ) + ∫₁^∞ x^μg + ∑_{j<N} cⱼ/(μ + j + 1)`, for any `N` with
  `μ + N > −1`, the vanishing denominator dropping its term (it is the pseudofunction at `μ = −n`,
  `finitePartTrunc_neg_natCast`, and the finite part of the strip off the integers,
  `finitePartTrunc_eq_finitePart`);
* `finitePartPow_mul_id`, `neg_finitePartPow_deriv`, `neg_finitePartPow_deriv_of_ne` — **the
  multiplication and derivative rules for every real `μ`**: `x Fp x₊^μ = Fp x₊^{μ+1}`, and
  `−⟨Fp x₊^μ, g′⟩ = μ⟨Fp x₊^{μ−1}, g⟩ + [μ = −n] g^{(n)}(0)/n!`;
* `finitePartPow_add`, `finitePartPow_const_mul`, `finitePartPow_finsetSum`,
  `finitePartPow_congr_Ioi` — linearity, and only `(0, ∞)` matters;
* `finitePartPow_neg_one_of_eq_zero`, `tendsto_setIntegral_Ioi_finitePartPow_neg_one` — for
  `g(0) = 0`, `⟨Fp x₊^{−1}, g⟩ = ∫₀^∞ g(x)/x dx = lim_{ε→0⁺} ∫_ε^∞ g(x)/x dx`;
* `iteratedDeriv_pow_mul_zero_div`, `iteratedDeriv_zero_div_of_eqOn_pow_mul` — the Taylor
  coefficients of `xˢg` at `0` are those of `g`, shifted by `s`.
* `finitePartPoleTerm` — the pole term `∑_{i ≤ N, ν + i = 0} G^{(i)}(0)/i!` of the derivative
  rule, written `∑ᵢ G^{(i)}(0)/i! (1 − (ν + i)/(ν + i))`, with `finitePartPoleTerm_neg_nat`,
  `finitePartPoleTerm_add`, `finitePartPoleTerm_const_mul`, `finitePartPoleTerm_eq_zero`;
  `iteratedDeriv_zero_eq_zero_of_parity` — a smooth function of parity `(−1)^d` has vanishing
  derivatives at `0` of the opposite parity.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Real Set Filter MeasureTheory Topology
open scoped ContDiff

namespace ClassicalAnalysis

/-- **The monomial pseudofunction** `⟨Fp x₊^{−n}, φ⟩` [BDS04, §1], in closed form:
`∫₀¹ x^{−n}(φ − ∑_{j<n} φ^{(j)}(0)xʲ/j!) + ∫₁^∞ x^{−n}φ + ∑_{j<n−1} φ^{(j)}(0)/j! /(j − n + 1)`;
`tendsto_pseudofunction` is the source's `ε`-limit. At `n = 0` it is `∫₀^∞ φ`. -/
def pseudofunction (n : ℕ) (g : ℝ → ℝ) : ℝ :=
  (∫ x in Ioc 0 1, x ^ (-(n : ℝ)) * (g x - taylorAtZero g n x)) +
    (∫ x in Ioi 1, x ^ (-(n : ℝ)) * g x) +
    ∑ j ∈ Finset.range (n - 1), iteratedDeriv j g 0 / (j.factorial : ℝ) / ((j : ℝ) - n + 1)

/-! ## Integrability -/

/-- `x^μ (g − ∑_{j<n} g^{(j)}(0)xʲ/j!)` is integrable on `(0, 1]` for `μ > −n − 1`. -/
theorem integrableOn_Ioc_rpow_mul_sub_taylorAtZero {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (n : ℕ)
    {μ : ℝ} (hμ : -(n : ℝ) - 1 < μ) :
    IntegrableOn (fun x => x ^ μ * (g x - taylorAtZero g n x)) (Ioc 0 1) := by
  have hcont : ContinuousOn (fun x => x ^ μ * (g x - taylorAtZero g n x)) (Ioc 0 1) := by
    refine ContinuousOn.mul (fun x hx => (continuousAt_rpow_const x μ
      (Or.inl (ne_of_gt hx.1))).continuousWithinAt) ?_
    refine (hg.continuous.sub ?_).continuousOn
    unfold taylorAtZero
    fun_prop
  obtain ⟨C, hC⟩ := exists_abs_sub_taylorAtZero_le hg n
  have hint : IntegrableOn (fun x : ℝ => |C| * x ^ (μ + n)) (Ioc 0 1) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))).const_mul _
  refine hint.mono' (hcont.aestronglyMeasurable measurableSet_Ioc)
    ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun x hx => ?_))
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (rpow_pos_of_pos hx.1 μ),
    ← rpow_mul_pow_eq_rpow_add hx.1, mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((hC x (Ioc_subset_Icc_self hx)).trans
    (mul_le_mul_of_nonneg_right (le_abs_self C) (pow_nonneg hx.1.le n)))
    (rpow_nonneg hx.1.le μ)

/-- `x^μ g` is integrable on `(1, ∞)` for `g` continuous with compact support. -/
theorem integrableOn_Ioi_one_rpow_mul {g : ℝ → ℝ} (hg : Continuous g) (hc : HasCompactSupport g)
    (μ : ℝ) : IntegrableOn (fun x => x ^ μ * g x) (Ioi 1) := by
  have hg' : Integrable (fun x : ℝ => max x 1 ^ μ * g x) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ hc.mul_left
    exact ((continuous_id.max continuous_const).rpow_const fun x =>
      Or.inl (by positivity)).mul hg
  refine hg'.integrableOn.congr_fun (fun x hx => ?_) measurableSet_Ioi
  dsimp only
  rw [max_eq_left (le_of_lt hx)]

/-- A continuous function is integrable on `(a, b]`. -/
theorem integrableOn_Ioc_of_continuousOn {f : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Icc a b)) :
    IntegrableOn f (Ioc a b) :=
  (hf.integrableOn_Icc).mono_set Ioc_subset_Icc_self

/-! ## The truncated form -/

section Truncated

variable {g : ℝ → ℝ}

/-- The finite part with `N` Taylor terms subtracted on `(0, 1]`:
`∫₀¹ x^μ (g − ∑_{j<N} cⱼxʲ) + ∫₁^∞ x^μ g + ∑_{j<N} cⱼ/(μ + j + 1)`, `cⱼ = g^{(j)}(0)/j!`, a
vanishing denominator dropping its term. Meant for `μ + N > −1`. -/
def finitePartTrunc (N : ℕ) (μ : ℝ) (g : ℝ → ℝ) : ℝ :=
  (∫ x in Ioc 0 1, x ^ μ * (g x - taylorAtZero g N x)) + (∫ x in Ioi 1, x ^ μ * g x) +
    ∑ j ∈ Finset.range N, iteratedDeriv j g 0 / (j.factorial : ℝ) / (μ + j + 1)

/-- The subtracted integrand is integrable on `(0, 1]` for `μ + N > −1`, by Taylor's bound. -/
theorem integrableOn_Ioc_finitePartTrunc (hg : ContDiff ℝ ∞ g) {N : ℕ} {μ : ℝ}
    (h : -1 < μ + N) :
    IntegrableOn (fun x => x ^ μ * (g x - taylorAtZero g N x)) (Ioc 0 1) :=
  integrableOn_Ioc_rpow_mul_sub_taylorAtZero hg N (by linarith)

/-- The pseudofunction is the truncated form at `μ = −n`, the term `j = n − 1` being the one
whose denominator vanishes. -/
theorem finitePartTrunc_neg_natCast (g : ℝ → ℝ) (n : ℕ) :
    finitePartTrunc n (-(n : ℝ)) g = pseudofunction n g := by
  rw [finitePartTrunc, pseudofunction]
  congr 1
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hn
    simp only [zero_add, Nat.add_sub_cancel, Finset.sum_range_succ]
    rw [show -((k + 1 : ℕ) : ℝ) + (k : ℕ) + 1 = 0 by push_cast; ring, div_zero, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    push_cast
    ring

theorem finitePartTrunc_mul_id (hg : ContDiff ℝ ∞ g) (N : ℕ) (μ : ℝ) :
    finitePartTrunc (N + 1) μ (fun x => x * g x) = finitePartTrunc N (μ + 1) g := by
  rw [finitePartTrunc, finitePartTrunc, Finset.sum_range_succ']
  congr 1
  · congr 1
    · refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
      rw [taylorAtZero_id_mul hg, Nat.add_sub_cancel, rpow_add_one (ne_of_gt hx.1)]
      ring
    · refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      rw [rpow_add_one (ne_of_gt (zero_lt_one.trans hx))]
      ring
  · simp only [iteratedDeriv_zero, zero_mul, zero_div, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [iteratedDeriv_succ_id_mul_zero_div hg]
    push_cast
    ring_nf

theorem finitePartTrunc_add {g₁ g₂ : ℝ → ℝ} (h₁ : ContDiff ℝ ∞ g₁) (c₁ : HasCompactSupport g₁)
    (h₂ : ContDiff ℝ ∞ g₂) (c₂ : HasCompactSupport g₂) {N : ℕ} {μ : ℝ} (h : -1 < μ + N) :
    finitePartTrunc N μ (fun y => g₁ y + g₂ y) =
      finitePartTrunc N μ g₁ + finitePartTrunc N μ g₂ := by
  have e1 : ∫ x in Ioc 0 1, x ^ μ * ((g₁ x + g₂ x) - taylorAtZero (fun y => g₁ y + g₂ y) N x) =
      (∫ x in Ioc 0 1, x ^ μ * (g₁ x - taylorAtZero g₁ N x)) +
        ∫ x in Ioc 0 1, x ^ μ * (g₂ x - taylorAtZero g₂ N x) := by
    rw [← integral_add (integrableOn_Ioc_finitePartTrunc h₁ h)
      (integrableOn_Ioc_finitePartTrunc h₂ h)]
    refine setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
    simp only [taylorAtZero_add h₁ h₂]
    ring
  have e2 : ∫ x in Ioi 1, x ^ μ * (g₁ x + g₂ x) =
      (∫ x in Ioi 1, x ^ μ * g₁ x) + ∫ x in Ioi 1, x ^ μ * g₂ x := by
    rw [← integral_add (integrableOn_Ioi_one_rpow_mul h₁.continuous c₁ μ)
      (integrableOn_Ioi_one_rpow_mul h₂.continuous c₂ μ)]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    ring
  rw [finitePartTrunc, finitePartTrunc, finitePartTrunc, e1, e2]
  have e3 : ∑ j ∈ Finset.range N, iteratedDeriv j (fun y => g₁ y + g₂ y) 0 /
      (j.factorial : ℝ) / (μ + j + 1) = (∑ j ∈ Finset.range N, iteratedDeriv j g₁ 0 /
      (j.factorial : ℝ) / (μ + j + 1)) + ∑ j ∈ Finset.range N, iteratedDeriv j g₂ 0 /
      (j.factorial : ℝ) / (μ + j + 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show (fun y => g₁ y + g₂ y) = g₁ + g₂ from rfl,
      iteratedDeriv_add (h₁.contDiffAt.of_le (mod_cast le_top))
        (h₂.contDiffAt.of_le (mod_cast le_top))]
    ring
  rw [e3]
  ring

theorem finitePartTrunc_const_mul (hg : ContDiff ℝ ∞ g) (c : ℝ) (N : ℕ) (μ : ℝ) :
    finitePartTrunc N μ (fun y => c * g y) = c * finitePartTrunc N μ g := by
  rw [finitePartTrunc, finitePartTrunc, mul_add, mul_add, ← integral_const_mul,
    ← integral_const_mul, Finset.mul_sum]
  congr 1
  · congr 1
    · refine setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
      simp only [taylorAtZero_const_mul hg]
      ring
    · refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
      ring
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [iteratedDeriv_const_mul c (hg.contDiffAt.of_le (mod_cast le_top))]
    ring

/-- The truncated finite part of a finite sum. -/
theorem finitePartTrunc_finsetSum {ι : Type*} (I : Finset ι) {g : ι → ℝ → ℝ}
    (hg : ∀ i ∈ I, ContDiff ℝ ∞ (g i)) (hc : ∀ i ∈ I, HasCompactSupport (g i)) {N : ℕ} {μ : ℝ}
    (h : -1 < μ + N) :
    finitePartTrunc N μ (fun y => ∑ i ∈ I, g i y) = ∑ i ∈ I, finitePartTrunc N μ (g i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    have := finitePartTrunc_const_mul (g := fun _ : ℝ => (0 : ℝ)) contDiff_const 0 N μ
    simpa using this
  | insert a I ha ih =>
    have hsm : ContDiff ℝ ∞ (fun y => ∑ i ∈ I, g i y) :=
      ContDiff.sum fun i hi => hg i (Finset.mem_insert_of_mem hi)
    have hsc := hasCompactSupport_finsetSum I fun i hi => hc i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    rw [finitePartTrunc_add (hg a (Finset.mem_insert_self a I))
      (hc a (Finset.mem_insert_self a I)) hsm hsc h,
      ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))
      (fun i hi => hc i (Finset.mem_insert_of_mem hi))]

/-- **The truncated finite part sees only `(0, ∞)`**: smooth functions equal there have equal
truncated finite parts. -/
theorem finitePartTrunc_congr_Ioi {g₁ g₂ : ℝ → ℝ} (h₁ : ContDiff ℝ ∞ g₁) (h₂ : ContDiff ℝ ∞ g₂)
    (h : EqOn g₁ g₂ (Ioi 0)) (N : ℕ) (μ : ℝ) : finitePartTrunc N μ g₁ = finitePartTrunc N μ g₂ := by
  have hd := iteratedDeriv_zero_eq_of_eqOn_Ioi h₁ h₂ h
  unfold finitePartTrunc
  congr 1
  · congr 1
    · refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
      simp only [taylorAtZero, hd, h hx.1]
    · refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      simp only [h (show x ∈ Ioi (0 : ℝ) from zero_lt_one.trans hx)]
  · simp only [hd]

end Truncated

/-! ## The Heaviside function and the multiplication rule -/

/-- **`Fp x₊⁰ = Y`**: the pseudofunction at `n = 0` is `∫₀^∞ g`. -/
theorem pseudofunction_zero {g : ℝ → ℝ} (hg : Continuous g) (hc : HasCompactSupport g) :
    pseudofunction 0 g = ∫ x in Ioi 0, g x := by
  have hi : Integrable g := hg.integrable_of_hasCompactSupport hc
  simp only [pseudofunction, Nat.cast_zero, neg_zero, rpow_zero, one_mul, taylorAtZero_zero,
    sub_zero, Nat.zero_sub, Finset.range_zero, Finset.sum_empty, add_zero]
  rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hi.integrableOn hi.integrableOn,
    Ioc_union_Ioi_eq_Ioi zero_le_one]

/-- **The multiplication rule of the pseudofunctions** [BDS04, §1]: `x Fp x₊^{−n−1} = Fp x₊^{−n}`,
`⟨Fp x₊^{−n−1}, xg⟩ = ⟨Fp x₊^{−n}, g⟩`; at `n = 0`, `x Fp x₊^{−1} = Y`. -/
theorem pseudofunction_mul_id {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (n : ℕ) :
    pseudofunction (n + 1) (fun x => x * g x) = pseudofunction n g := by
  rw [← finitePartTrunc_neg_natCast, ← finitePartTrunc_neg_natCast, finitePartTrunc_mul_id hg]
  congr 1
  push_cast
  ring

/-! ## Linearity and locality -/

/-- The pseudofunction is additive on smooth compactly supported functions. -/
theorem pseudofunction_add {g₁ g₂ : ℝ → ℝ} (h₁ : ContDiff ℝ ∞ g₁) (c₁ : HasCompactSupport g₁)
    (h₂ : ContDiff ℝ ∞ g₂) (c₂ : HasCompactSupport g₂) (n : ℕ) :
    pseudofunction n (fun y => g₁ y + g₂ y) = pseudofunction n g₁ + pseudofunction n g₂ := by
  simp only [← finitePartTrunc_neg_natCast]
  exact finitePartTrunc_add h₁ c₁ h₂ c₂ (by simp)

/-- The pseudofunction is homogeneous. -/
theorem pseudofunction_const_mul {g : ℝ → ℝ} (h : ContDiff ℝ ∞ g) (c : ℝ) (n : ℕ) :
    pseudofunction n (fun y => c * g y) = c * pseudofunction n g := by
  simp only [← finitePartTrunc_neg_natCast]
  exact finitePartTrunc_const_mul h c n _

/-- The pseudofunction of a finite sum. -/
theorem pseudofunction_finsetSum {ι : Type*} (I : Finset ι) {g : ι → ℝ → ℝ}
    (hg : ∀ i ∈ I, ContDiff ℝ ∞ (g i)) (hc : ∀ i ∈ I, HasCompactSupport (g i)) (n : ℕ) :
    pseudofunction n (fun y => ∑ i ∈ I, g i y) = ∑ i ∈ I, pseudofunction n (g i) := by
  simp only [← finitePartTrunc_neg_natCast]
  exact finitePartTrunc_finsetSum I hg hc (by simp)

/-- **The pseudofunction sees only `(0, ∞)`**: smooth functions equal there have equal
pseudofunctions. -/
theorem pseudofunction_congr_Ioi {g₁ g₂ : ℝ → ℝ} (h₁ : ContDiff ℝ ∞ g₁) (h₂ : ContDiff ℝ ∞ g₂)
    (h : EqOn g₁ g₂ (Ioi 0)) (n : ℕ) : pseudofunction n g₁ = pseudofunction n g₂ := by
  simp only [← finitePartTrunc_neg_natCast]
  exact finitePartTrunc_congr_Ioi h₁ h₂ h n _

/-! ## The finite part at the negative integers -/

/-- The Taylor polynomial drops its last term when that coefficient vanishes. -/
theorem taylorAtZero_succ_of_eq_zero {g : ℝ → ℝ} {k : ℕ} (h0 : iteratedDeriv k g 0 = 0) :
    taylorAtZero g (k + 1) = taylorAtZero g k := by
  funext x
  rw [taylorAtZero, Finset.sum_range_succ, h0, zero_div, zero_mul, add_zero]
  rfl

/-- **The finite part at `μ = −n` is the pseudofunction when `g^{(n−1)}(0) = 0`**: then
`∫₀^∞ x^{−n}(g − ∑_{j<n} g^{(j)}(0)xʲ/j!)` converges and equals `⟨Fp x₊^{−n}, g⟩`. -/
theorem finitePart_neg_eq_pseudofunction {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) {n : ℕ} (hn : 1 ≤ n) (h0 : iteratedDeriv (n - 1) g 0 = 0) :
    finitePart n (-(n : ℝ)) g = pseudofunction n g := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel] at h0
  have hT := taylorAtZero_succ_of_eq_zero h0
  have hlt : ∀ j ∈ Finset.range k, -((k + 1 : ℕ) : ℝ) + j < -1 := fun j hj => by
    have : (j : ℝ) + 1 ≤ k := by exact_mod_cast Finset.mem_range.1 hj
    push_cast
    linarith
  have hA := integrableOn_Ioc_rpow_mul_sub_taylorAtZero hg (k + 1)
    (μ := -((k + 1 : ℕ) : ℝ)) (by linarith)
  have hreg := integrableOn_Ioi_one_rpow_mul hg.continuous hc (-((k + 1 : ℕ) : ℝ))
  have hpoly : ∀ j ∈ Finset.range k, IntegrableOn (fun x => iteratedDeriv j g 0 /
      (j.factorial : ℝ) * x ^ (-((k + 1 : ℕ) : ℝ) + j)) (Ioi 1) :=
    fun j hj => (integrableOn_Ioi_rpow_of_lt (hlt j hj) zero_lt_one).const_mul _
  have hsplit : EqOn (fun x => x ^ (-((k + 1 : ℕ) : ℝ)) * (g x - taylorAtZero g (k + 1) x))
      (fun x => x ^ (-((k + 1 : ℕ) : ℝ)) * g x - ∑ j ∈ Finset.range k,
        iteratedDeriv j g 0 / (j.factorial : ℝ) * x ^ (-((k + 1 : ℕ) : ℝ) + j)) (Ioi 1) :=
    fun x hx => by
      have hx0 : (0 : ℝ) < x := zero_lt_one.trans hx
      rw [hT]
      simp only [taylorAtZero, mul_sub, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← rpow_mul_pow_eq_rpow_add hx0]
      ring
  have hB : IntegrableOn (fun x => x ^ (-((k + 1 : ℕ) : ℝ)) * (g x - taylorAtZero g (k + 1) x))
      (Ioi 1) :=
    (hreg.sub (integrable_finsetSum _ hpoly)).congr_fun hsplit.symm measurableSet_Ioi
  rw [finitePart, ← Ioc_union_Ioi_eq_Ioi zero_le_one, setIntegral_union Ioc_disjoint_Ioi_same
    measurableSet_Ioi hA hB, setIntegral_congr_fun measurableSet_Ioi hsplit,
    integral_sub hreg (integrable_finsetSum _ hpoly), integral_finsetSum _ hpoly, pseudofunction,
    Nat.add_sub_cancel, add_assoc, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 2
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (hlt j hj) zero_lt_one, one_rpow]
  have hne : (j : ℝ) - ((k + 1 : ℕ) : ℝ) + 1 ≠ 0 := by
    have := hlt j hj
    intro h; push_cast at this h; linarith
  have hne' : -((k + 1 : ℕ) : ℝ) + j + 1 ≠ 0 := by
    have := hlt j hj
    intro h; push_cast at this h; linarith
  field_simp
  push_cast
  ring

/-! ## The `ε`-limit form -/

/-- `∫_ε^1 x^{−n+j} dx`, `0 < ε ≤ 1`: `(1 − ε^{j−n+1})/(j − n + 1)` for `j ≠ n − 1`. -/
theorem integral_Ioc_rpow_eq {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {a : ℝ} (ha : a ≠ -1) :
    ∫ x in Ioc ε 1, x ^ a = (1 - ε ^ (a + 1)) / (a + 1) := by
  rw [← intervalIntegral.integral_of_le hε1, integral_rpow (Or.inr ⟨ha, ?_⟩), one_rpow]
  rw [uIcc_of_le hε1]
  exact fun h => absurd h.1 (not_le.2 hε)

/-- `∫_ε^1 x^{−1} dx = −ln ε`, `0 < ε ≤ 1`. -/
theorem integral_Ioc_rpow_neg_one {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∫ x in Ioc ε 1, x ^ (-1 : ℝ) = -log ε := by
  rw [← intervalIntegral.integral_of_le hε1]
  have : ∫ x in ε..1, x ^ (-1 : ℝ) = ∫ x in ε..1, x⁻¹ :=
    intervalIntegral.integral_congr fun x hx => by
      rw [uIcc_of_le hε1] at hx
      exact rpow_neg_one x
  rw [this, integral_inv_of_pos hε one_pos, one_div, log_inv]

/-- **The `ε`-limit form of the pseudofunction** [BDS04, §1]: for `n ≥ 1`,
`∫_ε^∞ x^{−n}g + ∑_{j<n−1} g^{(j)}(0)/j! ε^{j−n+1}/(j − n + 1) + g^{(n−1)}(0)/(n − 1)! ln ε`
tends to `⟨Fp x₊^{−n}, g⟩` as `ε → 0⁺`. -/
theorem tendsto_pseudofunction {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun ε : ℝ => (∫ x in Ioi ε, x ^ (-(n : ℝ)) * g x) + ∑ j ∈ Finset.range (n - 1),
        iteratedDeriv j g 0 / (j.factorial : ℝ) * (ε ^ ((j : ℝ) - n + 1) / ((j : ℝ) - n + 1)) +
        iteratedDeriv (n - 1) g 0 / ((n - 1).factorial : ℝ) * log ε)
      (𝓝[>] 0) (𝓝 (pseudofunction n g)) := by
  set F := fun x : ℝ => x ^ (-(n : ℝ)) * (g x - taylorAtZero g n x) with hF
  have hFi : IntegrableOn F (Ioc 0 1) :=
    integrableOn_Ioc_rpow_mul_sub_taylorAtZero hg n (by linarith)
  set c : ℕ → ℝ := fun j => iteratedDeriv j g 0 / (j.factorial : ℝ) with hc_def
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  -- for `0 < ε < 1` the expression is `∫_ε^1 F + ∫_1^∞ x^{−n}g + ∑_{j<n−1} c_j/(j − n + 1)`
  have heq : ∀ ε : ℝ, 0 < ε → ε < 1 →
      (∫ x in Ioi ε, x ^ (-((k + 1 : ℕ) : ℝ)) * g x) + ∑ j ∈ Finset.range k,
        c j * (ε ^ ((j : ℝ) - ((k + 1 : ℕ) : ℝ) + 1) / ((j : ℝ) - ((k + 1 : ℕ) : ℝ) + 1)) +
        c k * log ε =
      (∫ x in Ioc ε 1, F x) + (∫ x in Ioi 1, x ^ (-((k + 1 : ℕ) : ℝ)) * g x) +
        ∑ j ∈ Finset.range k, c j / ((j : ℝ) - ((k + 1 : ℕ) : ℝ) + 1) := by
    intro ε hε hε1
    have hcont : ContinuousOn (fun x : ℝ => x ^ (-((k + 1 : ℕ) : ℝ)) * g x) (Icc ε 1) :=
      fun x hx => ((continuousAt_rpow_const x _ (Or.inl (hε.trans_le hx.1).ne')).mul
        hg.continuous.continuousAt).continuousWithinAt
    have hpolyc : ∀ j : ℕ, ContinuousOn (fun x : ℝ => c j * x ^ (-((k + 1 : ℕ) : ℝ) + j))
        (Icc ε 1) := fun j x hx => ((continuousAt_rpow_const x _
          (Or.inl (hε.trans_le hx.1).ne')).const_mul _).continuousWithinAt
    have hsplit : EqOn (fun x => x ^ (-((k + 1 : ℕ) : ℝ)) * g x) (fun x => F x +
        ∑ j ∈ Finset.range (k + 1), c j * x ^ (-((k + 1 : ℕ) : ℝ) + j)) (Ioc ε 1) :=
      fun x hx => by
        have hx0 : 0 < x := hε.trans hx.1
        simp only [hF, taylorAtZero, mul_sub, Finset.mul_sum, hc_def]
        have : ∀ j ∈ Finset.range (k + 1), x ^ (-((k + 1 : ℕ) : ℝ)) *
            (iteratedDeriv j g 0 / (j.factorial : ℝ) * x ^ j) =
            iteratedDeriv j g 0 / (j.factorial : ℝ) * x ^ (-((k + 1 : ℕ) : ℝ) + j) := fun j _ => by
          rw [← rpow_mul_pow_eq_rpow_add hx0]; ring
        rw [Finset.sum_congr rfl this]
        ring
    have hFε : IntegrableOn F (Ioc ε 1) := hFi.mono_set (Ioc_subset_Ioc_left hε.le)
    have hIε : ∫ x in Ioi ε, x ^ (-((k + 1 : ℕ) : ℝ)) * g x =
        (∫ x in Ioc ε 1, x ^ (-((k + 1 : ℕ) : ℝ)) * g x) +
          ∫ x in Ioi 1, x ^ (-((k + 1 : ℕ) : ℝ)) * g x := by
      rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (integrableOn_Ioc_of_continuousOn hcont)
        (integrableOn_Ioi_one_rpow_mul hg.continuous hc _), Ioc_union_Ioi_eq_Ioi hε1.le]
    have hint : ∀ j ∈ Finset.range (k + 1),
        IntegrableOn (fun x => c j * x ^ (-((k + 1 : ℕ) : ℝ) + j)) (Ioc ε 1) :=
      fun j _ => integrableOn_Ioc_of_continuousOn (hpolyc j)
    rw [hIε, setIntegral_congr_fun measurableSet_Ioc hsplit, integral_add hFε
      (integrable_finsetSum _ hint), integral_finsetSum _ hint, Finset.sum_range_succ,
      integral_const_mul, show -((k + 1 : ℕ) : ℝ) + (k : ℝ) = -1 by push_cast; ring,
      integral_Ioc_rpow_neg_one hε hε1.le]
    have hj : ∀ j ∈ Finset.range k, ∫ x in Ioc ε 1, c j * x ^ (-((k + 1 : ℕ) : ℝ) + j) =
        c j * ((1 - ε ^ ((j : ℝ) - ((k + 1 : ℕ) : ℝ) + 1)) / ((j : ℝ) - ((k + 1 : ℕ) : ℝ) + 1)) :=
      fun j hj => by
        have : (j : ℝ) + 1 ≤ k := by exact_mod_cast Finset.mem_range.1 hj
        rw [integral_const_mul, integral_Ioc_rpow_eq hε hε1.le (by push_cast; linarith),
          show -((k + 1 : ℕ) : ℝ) + j + 1 = (j : ℝ) - ((k + 1 : ℕ) : ℝ) + 1 by ring]
    rw [Finset.sum_congr rfl hj]
    have hcombine : ∑ j ∈ Finset.range k, c j * ((1 - ε ^ ((j : ℝ) - ((k + 1 : ℕ) : ℝ) + 1)) /
        ((j : ℝ) - ((k + 1 : ℕ) : ℝ) + 1)) + ∑ j ∈ Finset.range k,
        c j * (ε ^ ((j : ℝ) - ((k + 1 : ℕ) : ℝ) + 1) / ((j : ℝ) - ((k + 1 : ℕ) : ℝ) + 1)) =
        ∑ j ∈ Finset.range k, c j / ((j : ℝ) - ((k + 1 : ℕ) : ℝ) + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    linear_combination hcombine
  -- `∫_ε^1 F = ∫_0^1 F − ∫_0^ε F`, and the primitive is continuous at `0`
  have hprim : Tendsto (fun ε => ∫ x in (0 : ℝ)..ε, F x) (𝓝[>] 0) (𝓝 0) := by
    have hcw : ContinuousWithinAt (fun ε => ∫ x in (0 : ℝ)..ε, F x) (Icc 0 1) 0 := by
      have := intervalIntegral.continuousOn_primitive_interval' (a := 0) (b₁ := 0) (b₂ := 1)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 hFi) left_mem_uIcc
      rw [uIcc_of_le zero_le_one] at this
      exact this 0 (left_mem_Icc.2 zero_le_one)
    have := hcw.tendsto
    rw [intervalIntegral.integral_same] at this
    exact this.mono_left (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one)
      Ioo_subset_Icc_self))
  have hsub : ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∫ x in Ioc ε 1, F x = (∫ x in Ioc 0 1, F x) - ∫ x in (0 : ℝ)..ε, F x := by
    intro ε hε hε1
    rw [← Ioc_union_Ioc_eq_Ioc hε.le hε1.le, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
      measurableSet_Ioc (hFi.mono_set (Ioc_subset_Ioc_right hε1.le))
      (hFi.mono_set (Ioc_subset_Ioc_left hε.le)), intervalIntegral.integral_of_le hε.le]
    ring
  have := ((tendsto_const_nhds (x := ∫ x in Ioc 0 1, F x)).sub hprim).add_const
    ((∫ x in Ioi 1, x ^ (-((k + 1 : ℕ) : ℝ)) * g x) +
      ∑ j ∈ Finset.range k, c j / ((j : ℝ) - ((k + 1 : ℕ) : ℝ) + 1))
  rw [sub_zero] at this
  have hval : (∫ x in Ioc 0 1, F x) + ((∫ x in Ioi 1, x ^ (-((k + 1 : ℕ) : ℝ)) * g x) +
      ∑ j ∈ Finset.range k, c j / ((j : ℝ) - ((k + 1 : ℕ) : ℝ) + 1)) =
      pseudofunction (k + 1) g := by
    rw [pseudofunction, Nat.add_sub_cancel]
    ring
  rw [hval] at this
  refine this.congr' ?_
  filter_upwards [inter_mem_nhdsWithin (Ioi 0) (Iio_mem_nhds zero_lt_one)] with ε hε
  rw [heq ε hε.1 hε.2, hsub ε hε.1 hε.2]
  ring

/-- **The `ε`-limit form of the finite part at `μ = −n`** when `g^{(n−1)}(0) = 0`: the strip
formula `∫_ε^∞ x^μ g + ∑_{j<n} g^{(j)}(0)/j! ε^{μ+j+1}/(μ + j + 1) → ⟨Fp x₊^μ, g⟩` holds at
`μ = −n` (its term `j = n − 1` is `0 · ε⁰/0 = 0`). -/
theorem tendsto_finitePart_neg {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    {n : ℕ} (hn : 1 ≤ n) (h0 : iteratedDeriv (n - 1) g 0 = 0) :
    Tendsto (fun ε : ℝ => (∫ x in Ioi ε, x ^ (-(n : ℝ)) * g x) + ∑ j ∈ Finset.range n,
        iteratedDeriv j g 0 / (j.factorial : ℝ) * (ε ^ (-(n : ℝ) + j + 1) / (-(n : ℝ) + j + 1)))
      (𝓝[>] 0) (𝓝 (finitePart n (-(n : ℝ)) g)) := by
  rw [finitePart_neg_eq_pseudofunction hg hc hn h0]
  refine (tendsto_pseudofunction hg hc hn).congr' (Eventually.of_forall fun ε => ?_)
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel] at h0 ⊢
  dsimp only
  rw [Finset.sum_range_succ, h0]
  simp only [zero_div, zero_mul, add_zero]
  refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
  rw [show (j : ℝ) - ((k + 1 : ℕ) : ℝ) + 1 = -((k + 1 : ℕ) : ℝ) + j + 1 by ring]

/-- **The `ε`-limit form of the finite part, closed strips**: for `−n − 1 < μ` and `μ < −n`, or
`n = 0`, or `μ = −n` with `g^{(n−1)}(0) = 0`,
`∫_ε^∞ x^μ g + ∑_{j<n} g^{(j)}(0)/j! ε^{μ+j+1}/(μ + j + 1) → ⟨Fp x₊^μ, g⟩`. -/
theorem tendsto_finitePart_of_le {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    {n : ℕ} {μ : ℝ} (h1 : -(n : ℝ) - 1 < μ)
    (h2 : n = 0 ∨ μ < -(n : ℝ) ∨ (μ = -(n : ℝ) ∧ iteratedDeriv (n - 1) g 0 = 0)) :
    Tendsto (fun ε : ℝ => (∫ x in Ioi ε, x ^ μ * g x) + ∑ j ∈ Finset.range n,
        iteratedDeriv j g 0 / (j.factorial : ℝ) * (ε ^ (μ + j + 1) / (μ + j + 1)))
      (𝓝[>] 0) (𝓝 (finitePart n μ g)) := by
  rcases h2 with h2 | h2 | ⟨rfl, h0⟩
  · exact tendsto_finitePart hg hc h1 (Or.inl h2)
  · exact tendsto_finitePart hg hc h1 (Or.inr h2)
  · rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; exact tendsto_finitePart hg hc h1 (Or.inl rfl)
    · exact tendsto_finitePart_neg hg hc hn h0

/-- **`x Fp x₊^{−1} = Y`** [BDS04, §1]: `⟨Fp x₊^{−1}, xg⟩ = ∫₀^∞ g`. -/
theorem pseudofunction_one_mul_id {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    pseudofunction 1 (fun x => x * g x) = ∫ x in Ioi 0, g x := by
  rw [pseudofunction_mul_id hg 0, pseudofunction_zero hg.continuous hc]

/-! ## `Fp x₊^μ` for every real `μ` and the division lemma -/

/-- **`⟨Fp x₊^μ, g⟩` for every real `μ`** [BDS04, §1]: the monomial pseudofunction at
`μ = −n`, `n ≥ 1`, and otherwise the finite part of the strip `−n − 1 < μ < −n` containing `μ`
(the regular `∫₀^∞ x^μ g` for `μ > −1`). -/
def finitePartPow (μ : ℝ) (g : ℝ → ℝ) : ℝ := by
  classical
  exact if ∃ n : ℕ, 0 < n ∧ μ = -(n : ℝ) then pseudofunction ⌊-μ⌋₊ g else finitePart ⌊-μ⌋₊ μ g

theorem finitePartPow_neg_natCast {n : ℕ} (hn : 0 < n) (g : ℝ → ℝ) :
    finitePartPow (-(n : ℝ)) g = pseudofunction n g := by
  unfold finitePartPow
  split_ifs with h
  · rw [neg_neg, Nat.floor_natCast]
  · exact absurd ⟨n, hn, rfl⟩ h

theorem finitePartPow_of_ne {μ : ℝ} (h : ∀ n : ℕ, 0 < n → μ ≠ -(n : ℝ)) (g : ℝ → ℝ) :
    finitePartPow μ g = finitePart ⌊-μ⌋₊ μ g := by
  unfold finitePartPow
  split_ifs with h'
  · obtain ⟨n, hn, rfl⟩ := h'
    exact absurd rfl (h n hn)
  · rfl

/-- `⟨Fp x₊^{μ−k}, xᵏg⟩ = ⟨Fp x₊^μ, g⟩`, the index dropping by `k`. -/
theorem finitePart_pow_mul {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (k : ℕ) :
    ∀ (N : ℕ) (μ : ℝ), finitePart N (μ - k) (fun x => x ^ k * g x) = finitePart (N - k) μ g := by
  induction k with
  | zero => intro N μ; simp
  | succ k ih =>
    intro N μ
    have hk : ContDiff ℝ ∞ (fun x => x ^ k * g x) := (contDiff_id.pow k).mul hg
    have hfun : (fun x => x ^ (k + 1) * g x) = fun x => x * (x ^ k * g x) := funext fun x => by
      ring
    rw [hfun, finitePart_mul_id hk, show μ - ((k + 1 : ℕ) : ℝ) + 1 = μ - k by push_cast; ring,
      ih, Nat.sub_sub, Nat.add_comm 1 k]

/-- `⟨Fp x₊^{−n−k}, xᵏg⟩ = ⟨Fp x₊^{−n}, g⟩` for the pseudofunctions. -/
theorem pseudofunction_pow_mul {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (n k : ℕ) :
    pseudofunction (n + k) (fun x => x ^ k * g x) = pseudofunction n g := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : ContDiff ℝ ∞ (fun x => x ^ k * g x) := (contDiff_id.pow k).mul hg
    have hfun : (fun x => x ^ (k + 1) * g x) = fun x => x * (x ^ k * g x) := funext fun x => by
      ring
    rw [hfun, ← Nat.add_assoc, pseudofunction_mul_id hk, ih]

/-- **[BDS04, Lemma 1.1], first formula**: `⟨Fp x₊^μ, ψ⟩ = ⟨Fp x₊^{μ−k}, xᵏψ⟩` for
`μ ∉ {0, 1, …, k − 1}`. -/
theorem finitePartPow_sub_natCast {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {k : ℕ} {μ : ℝ}
    (hμ : ∀ i : ℕ, i < k → μ ≠ i) :
    finitePartPow μ g = finitePartPow (μ - k) (fun x => x ^ k * g x) := by
  by_cases hneg : ∃ n : ℕ, 0 < n ∧ μ = -(n : ℝ)
  · obtain ⟨n, hn, rfl⟩ := hneg
    rw [finitePartPow_neg_natCast hn, show -(n : ℝ) - k = -((n + k : ℕ) : ℝ) by push_cast; ring,
      finitePartPow_neg_natCast (by omega), pseudofunction_pow_mul hg]
  · push Not at hneg
    have hneg' : ∀ n : ℕ, 0 < n → μ - k ≠ -(n : ℝ) := by
      intro n hn h
      rcases le_or_gt n k with hnk | hnk
      · refine hμ (k - n) (by omega) ?_
        rw [Nat.cast_sub hnk]
        linarith
      · refine hneg (n - k) (by omega) ?_
        rw [Nat.cast_sub hnk.le]
        linarith
    rw [finitePartPow_of_ne hneg, finitePartPow_of_ne hneg', finitePart_pow_mul hg k]
    congr 1
    rw [show -(μ - k) = -μ + k by ring]
    rcases le_or_gt 0 (-μ) with h | h
    · rw [Nat.floor_add_natCast h, Nat.add_sub_cancel]
    · rw [Nat.floor_eq_zero.2 (by linarith : -μ < 1)]
      have : ⌊-μ + k⌋₊ ≤ k := Nat.floor_le_of_le (by linarith)
      omega

/-- **[BDS04, Lemma 1.1], second formula**: `⟨x₊ⁿ, ψ⟩ = ⟨Fp x₊^{n−k}, xᵏψ⟩` for
`n = 0, 1, …, k − 1`. -/
theorem integral_pow_mul_eq_finitePartPow {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) {n k : ℕ} (hnk : n < k) :
    ∫ x in Ioi 0, x ^ n * g x = finitePartPow ((n : ℝ) - k) (fun x => x ^ k * g x) := by
  have hfun : (fun x => x ^ k * g x) = fun x => x ^ (k - n) * (x ^ n * g x) := funext fun x => by
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hnk.le]
  rw [show (n : ℝ) - k = -((k - n : ℕ) : ℝ) by rw [Nat.cast_sub hnk.le]; ring,
    finitePartPow_neg_natCast (by omega), hfun]
  have hs : ContDiff ℝ ∞ (fun x : ℝ => x ^ n * g x) := (contDiff_id.pow n).mul hg
  have := pseudofunction_pow_mul hs 0 (k - n)
  rw [zero_add] at this
  rw [this, pseudofunction_zero hs.continuous hc.mul_left]

/-- **Hadamard's division**: a smooth compactly supported `g` with `g(0) = ⋯ = g^{(k−1)}(0) = 0`
is `xᵏψ` with `ψ` smooth with compact support. -/
theorem exists_contDiff_eq_pow_mul {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    {k : ℕ} (h0 : ∀ j < k, iteratedDeriv j g 0 = 0) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ ∀ x, g x = x ^ k * ψ x := by
  obtain ⟨R, hR, hRe⟩ := exists_contDiff_taylor_remainder (E := ℝ)
    (ψ := fun p : ℝ × ℝ => g p.1) (hg.comp contDiff_fst) k
  have heq : ∀ x, g x = x ^ k * R (x, 0) := fun x => by
    have := hRe x 0
    simp only at this
    rw [this, Finset.sum_eq_zero fun j hj => by
      rw [show (fun s : ℝ => g s) = g from rfl, h0 j (Finset.mem_range.1 hj), mul_zero], zero_add]
  refine ⟨fun x => R (x, 0), hR.comp (contDiff_id.prodMk contDiff_const),
    HasCompactSupport.intro (hc.isCompact.union (isCompact_singleton (x := 0))) fun x hx => ?_, heq⟩
  simp only [mem_union, mem_singleton_iff, not_or] at hx
  have := heq x
  rw [image_eq_zero_of_notMem_tsupport hx.1] at this
  exact (mul_eq_zero.1 this.symm).resolve_left (pow_ne_zero k hx.2)

/-- **[BDS04, Lemma 1.1]**: if `φ(0) = φ′(0) = ⋯ = φ^{(k−1)}(0) = 0`, then `ψ = φ/xᵏ` is a test
function, `⟨Fp x₊^μ, φ/xᵏ⟩ = ⟨Fp x₊^{μ−k}, φ⟩` for `μ ∉ {0, 1, …, k − 1}`, and
`⟨x₊ⁿ, φ/xᵏ⟩ = ⟨Fp x₊^{n−k}, φ⟩` for `n = 0, 1, …, k − 1`. -/
theorem exists_finitePartPow_div_pow {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    {k : ℕ} (h0 : ∀ j < k, iteratedDeriv j g 0 = 0) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ (∀ x, x ≠ 0 → ψ x = g x / x ^ k) ∧
      (∀ μ : ℝ, (∀ i : ℕ, i < k → μ ≠ i) → finitePartPow μ ψ = finitePartPow (μ - k) g) ∧
      ∀ n : ℕ, n < k → ∫ x in Ioi 0, x ^ n * ψ x = finitePartPow ((n : ℝ) - k) g := by
  obtain ⟨ψ, hψ, hψc, heq⟩ := exists_contDiff_eq_pow_mul hg hc h0
  have hfun : g = fun x => x ^ k * ψ x := funext heq
  refine ⟨ψ, hψ, hψc, fun x hx => ?_, fun μ hμ => ?_, fun n hn => ?_⟩
  · rw [heq x, mul_div_cancel_left₀ _ (pow_ne_zero k hx)]
  · rw [hfun]; exact finitePartPow_sub_natCast hψ hμ
  · rw [hfun]; exact integral_pow_mul_eq_finitePartPow hψ hψc hn


/-! ## `Fp x₊^μ` with `N` Taylor terms on `(0, 1]`: the rules for every real `μ` -/

section Trunc

variable {g : ℝ → ℝ}

theorem lt_add_floor_neg_add_one (μ : ℝ) : -1 < μ + ((⌊-μ⌋₊ + 1 : ℕ) : ℝ) := by
  push_cast
  rcases le_or_gt 0 (-μ) with h | h
  · have := Nat.lt_floor_add_one (-μ)
    linarith
  · rw [Nat.floor_eq_zero.2 (by linarith)]
    push_cast
    linarith

variable {g : ℝ → ℝ}

/-- `∫₀¹ x^a dx = 1/(a + 1)`, `a > −1`. -/
theorem integral_Ioc_zero_one_rpow {a : ℝ} (ha : -1 < a) :
    ∫ x in Ioc (0 : ℝ) 1, x ^ a = 1 / (a + 1) := by
  rw [← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl ha),
    one_rpow, zero_rpow (by linarith)]
  ring

/-- **The truncation does not matter** once `μ + N > −1`: one more Taylor term subtracts
`c_N ∫₀¹ x^{μ+N} = c_N/(μ + N + 1)` and adds the same. -/
theorem finitePartTrunc_succ (hg : ContDiff ℝ ∞ g) {N : ℕ} {μ : ℝ} (h : -1 < μ + N) :
    finitePartTrunc (N + 1) μ g = finitePartTrunc N μ g := by
  set c := iteratedDeriv N g 0 / (N.factorial : ℝ)
  have hsplit : ∀ x ∈ Ioc (0 : ℝ) 1, x ^ μ * (g x - taylorAtZero g (N + 1) x) =
      x ^ μ * (g x - taylorAtZero g N x) - c * x ^ (μ + N) := fun x hx => by
    rw [taylorAtZero, Finset.sum_range_succ, ← taylorAtZero, ← rpow_mul_pow_eq_rpow_add hx.1]
    ring
  have hi : IntegrableOn (fun x : ℝ => c * x ^ (μ + N)) (Ioc 0 1) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))).const_mul _
  rw [finitePartTrunc, finitePartTrunc, setIntegral_congr_fun measurableSet_Ioc hsplit,
    integral_sub (integrableOn_Ioc_finitePartTrunc hg h) hi, integral_const_mul,
    integral_Ioc_zero_one_rpow (by linarith), Finset.sum_range_succ]
  have : μ + N + 1 ≠ 0 := by linarith
  simp only [c]
  field_simp
  ring

theorem finitePartTrunc_add_of_le (hg : ContDiff ℝ ∞ g) {N : ℕ} {μ : ℝ} (h : -1 < μ + N)
    (k : ℕ) : finitePartTrunc (N + k) μ g = finitePartTrunc N μ g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← add_assoc,
      finitePartTrunc_succ hg (by push_cast; linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]), ih]

/-- **In the strips the finite part is the truncated form**: for `−n − 1 < μ < −n`, or `n = 0`
and `μ > −1`, `finitePart n μ g = finitePartTrunc n μ g`, since `∫₁^∞ x^{μ+j} = −1/(μ + j + 1)`
for `j < n`. -/
theorem finitePartTrunc_eq_finitePart (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) {n : ℕ}
    {μ : ℝ} (h1 : -(n : ℝ) - 1 < μ) (h2 : n = 0 ∨ μ < -(n : ℝ)) :
    finitePartTrunc n μ g = finitePart n μ g := by
  rw [finitePartTrunc, finitePart]
  have hFi := integrableOn_finitePart hg hc h1 h2
  have hlt : ∀ j ∈ Finset.range n, μ + j < -1 := fun j hj => by
    rcases h2 with h2 | h2
    · simp [h2] at hj
    · have : (j : ℝ) + 1 ≤ n := by exact_mod_cast Finset.mem_range.1 hj
      linarith
  have hpoly : ∀ j ∈ Finset.range n,
      IntegrableOn (fun x => iteratedDeriv j g 0 / (j.factorial : ℝ) * x ^ (μ + j)) (Ioi 1) :=
    fun j hj => (integrableOn_Ioi_rpow_of_lt (hlt j hj) zero_lt_one).const_mul _
  have hsplit : EqOn (fun x => x ^ μ * (g x - taylorAtZero g n x)) (fun x => x ^ μ * g x -
      ∑ j ∈ Finset.range n, iteratedDeriv j g 0 / (j.factorial : ℝ) * x ^ (μ + j)) (Ioi 1) :=
    fun x hx => by
      have hx0 : 0 < x := zero_lt_one.trans hx
      simp only [taylorAtZero, mul_sub, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← rpow_mul_pow_eq_rpow_add hx0]
      ring
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, setIntegral_union Ioc_disjoint_Ioi_same
    measurableSet_Ioi (hFi.mono_set Ioc_subset_Ioi_self)
    (hFi.mono_set (Ioi_subset_Ioi zero_le_one)),
    setIntegral_congr_fun measurableSet_Ioi hsplit,
    integral_sub (integrableOn_Ioi_one_rpow_mul hg.continuous hc μ) (integrable_finsetSum _ hpoly),
    integral_finsetSum _ hpoly, add_assoc]
  congr 1
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (hlt j hj) zero_lt_one, one_rpow]
  ring

/-- `finitePartPow μ g` is `finitePartTrunc (⌊−μ⌋₊ + 1) μ g`. -/
theorem finitePartPow_eq_finitePartTrunc_floor (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (μ : ℝ) : finitePartPow μ g = finitePartTrunc (⌊-μ⌋₊ + 1) μ g := by
  have h1 : -1 < μ + (⌊-μ⌋₊ : ℝ) := by
    rcases le_or_gt 0 (-μ) with h | h
    · have := Nat.lt_floor_add_one (-μ)
      linarith
    · rw [Nat.floor_eq_zero.2 (by linarith)]
      push_cast
      linarith
  rw [finitePartTrunc_succ hg h1]
  unfold finitePartPow
  split_ifs with h
  · obtain ⟨n, -, rfl⟩ := h
    rw [neg_neg, Nat.floor_natCast, finitePartTrunc_neg_natCast]
  · push Not at h
    refine (finitePartTrunc_eq_finitePart hg hc (by linarith) ?_).symm
    rcases Nat.eq_zero_or_pos ⌊-μ⌋₊ with h1 | h1
    · exact Or.inl h1
    · right
      have hle : (⌊-μ⌋₊ : ℝ) ≤ -μ := Nat.floor_le (by
        by_contra hneg; push Not at hneg; rw [Nat.floor_eq_zero.2 (by linarith)] at h1
        exact lt_irrefl 0 h1)
      rcases hle.lt_or_eq with hlt | heq
      · linarith
      · exact absurd (by linarith) (h _ h1)

/-- `finitePartPow μ g` is `finitePartTrunc N μ g` for every `N` with `μ + N > −1`. -/
theorem finitePartPow_eq_finitePartTrunc (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) {N : ℕ}
    {μ : ℝ} (h : -1 < μ + N) : finitePartPow μ g = finitePartTrunc N μ g := by
  have h0 := lt_add_floor_neg_add_one μ
  rw [finitePartPow_eq_finitePartTrunc_floor hg hc]
  rcases le_total N (⌊-μ⌋₊ + 1) with hN | hN
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hN
    rw [hk, finitePartTrunc_add_of_le hg h]
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hN
    rw [hk, finitePartTrunc_add_of_le hg h0]

/-- **Off the negative integers `finitePartPow` is the finite part** of the strip. -/
theorem finitePartPow_eq_finitePart (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) {n : ℕ}
    {μ : ℝ} (h1 : -(n : ℝ) - 1 < μ) (h2 : n = 0 ∨ μ < -(n : ℝ)) :
    finitePartPow μ g = finitePart n μ g := by
  rw [finitePartPow_eq_finitePartTrunc hg hc (N := n) (by linarith),
    finitePartTrunc_eq_finitePart hg hc h1 h2]

/-! ## The multiplication rule -/

/-- **The multiplication rule** `x Fp x₊^μ = Fp x₊^{μ+1}` for every real `μ` [BDS04, §1]:
`⟨Fp x₊^μ, xg⟩ = ⟨Fp x₊^{μ+1}, g⟩`. -/
theorem finitePartPow_mul_id (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (μ : ℝ) :
    finitePartPow μ (fun x => x * g x) = finitePartPow (μ + 1) g := by
  have h := lt_add_floor_neg_add_one (μ + 1)
  have hxg : ContDiff ℝ ∞ (fun x : ℝ => x * g x) := contDiff_id.mul hg
  rw [finitePartPow_eq_finitePartTrunc hg hc h,
    finitePartPow_eq_finitePartTrunc hxg hc.mul_left (N := ⌊-(μ + 1)⌋₊ + 1 + 1)
      (by push_cast at h ⊢; linarith),
    finitePartTrunc_mul_id hg]

/-! ## Linearity and locality -/

/-- **The finite part is additive** on smooth compactly supported functions, every `μ`. -/
theorem finitePartPow_add {g₁ g₂ : ℝ → ℝ} (h₁ : ContDiff ℝ ∞ g₁) (c₁ : HasCompactSupport g₁)
    (h₂ : ContDiff ℝ ∞ g₂) (c₂ : HasCompactSupport g₂) (μ : ℝ) :
    finitePartPow μ (fun y => g₁ y + g₂ y) = finitePartPow μ g₁ + finitePartPow μ g₂ := by
  have h := lt_add_floor_neg_add_one μ
  rw [finitePartPow_eq_finitePartTrunc (h₁.add h₂) (c₁.add c₂) h,
    finitePartPow_eq_finitePartTrunc h₁ c₁ h, finitePartPow_eq_finitePartTrunc h₂ c₂ h]
  exact finitePartTrunc_add h₁ c₁ h₂ c₂ h

/-- The finite part is homogeneous. -/
theorem finitePartPow_const_mul (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (c : ℝ)
    (μ : ℝ) : finitePartPow μ (fun y => c * g y) = c * finitePartPow μ g := by
  have h := lt_add_floor_neg_add_one μ
  rw [finitePartPow_eq_finitePartTrunc (contDiff_const.mul hg) hc.mul_left h,
    finitePartPow_eq_finitePartTrunc hg hc h]
  exact finitePartTrunc_const_mul hg c _ μ

/-- The finite part of a finite sum. -/
theorem finitePartPow_finsetSum {ι : Type*} (I : Finset ι) {g : ι → ℝ → ℝ}
    (hg : ∀ i ∈ I, ContDiff ℝ ∞ (g i)) (hc : ∀ i ∈ I, HasCompactSupport (g i)) (μ : ℝ) :
    finitePartPow μ (fun y => ∑ i ∈ I, g i y) = ∑ i ∈ I, finitePartPow μ (g i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simpa using finitePartPow_const_mul (g := fun _ => (0 : ℝ)) contDiff_const
      HasCompactSupport.zero 0 μ
  | insert a I ha ih =>
    have hsm : ContDiff ℝ ∞ (fun y => ∑ i ∈ I, g i y) :=
      ContDiff.sum fun i hi => hg i (Finset.mem_insert_of_mem hi)
    have hsc := hasCompactSupport_finsetSum I fun i hi => hc i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    rw [finitePartPow_add (hg a (Finset.mem_insert_self a I)) (hc a (Finset.mem_insert_self a I))
      hsm hsc, ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))
      (fun i hi => hc i (Finset.mem_insert_of_mem hi))]

/-- **The finite part sees only `(0, ∞)`**: smooth functions equal there have equal finite
parts. -/
theorem finitePartPow_congr_Ioi {g₁ g₂ : ℝ → ℝ} (h₁ : ContDiff ℝ ∞ g₁) (c₁ : HasCompactSupport g₁)
    (h₂ : ContDiff ℝ ∞ g₂) (c₂ : HasCompactSupport g₂) (h : EqOn g₁ g₂ (Ioi 0)) (μ : ℝ) :
    finitePartPow μ g₁ = finitePartPow μ g₂ := by
  rw [finitePartPow_eq_finitePartTrunc_floor h₁ c₁, finitePartPow_eq_finitePartTrunc_floor h₂ c₂,
    finitePartTrunc, finitePartTrunc]
  simp only [taylorAtZero, iteratedDeriv_zero_eq_of_eqOn_Ioi h₁ h₂ h]
  congr 2
  · refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
    simp only [h hx.1]
  · refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    simp only [h (zero_lt_one.trans hx)]

/-! ## The derivative rule -/

/-- **Integration by parts on `(0, 1]`**: for `ψ = g − ∑_{j≤N} cⱼxʲ`,
`∫₀¹ x^μ ψ′ = ψ(1) − μ ∫₀¹ x^{μ−1} ψ`, `μ + N > −1`. -/
theorem integral_Ioc_rpow_mul_deriv_sub_taylor (hg : ContDiff ℝ ∞ g) {N : ℕ} {μ : ℝ}
    (h : -1 < μ + N) :
    ∫ x in Ioc 0 1, x ^ μ * (deriv g x - taylorAtZero (deriv g) N x) =
      (g 1 - taylorAtZero g (N + 1) 1) -
        μ * ∫ x in Ioc 0 1, x ^ (μ - 1) * (g x - taylorAtZero g (N + 1) x) := by
  set ψ := fun x => g x - taylorAtZero g (N + 1) x with hψ
  set ψ' := fun x => deriv g x - taylorAtZero (deriv g) N x with hψ'
  have hdψ : ∀ x, HasDerivAt ψ (ψ' x) x := fun x => by
    have := ((hg.differentiable (by simp)) x).hasDerivAt.sub (hasDerivAt_taylorAtZero g (N + 1) x)
    rw [Nat.add_sub_cancel] at this
    exact this
  set f := fun x : ℝ => x ^ μ * ψ x with hf
  have hNμ : 0 < μ + (N + 1 : ℕ) := by push_cast; linarith
  have hψ0 : ψ 0 = 0 := by
    simp [hψ, taylorAtZero, Finset.sum_range_succ']
  have hf0 : f 0 = 0 := by simp [hf, hψ0]
  obtain ⟨C, hC⟩ := exists_abs_sub_taylorAtZero_le hg (N + 1)
  have hcont0 : ContinuousWithinAt f (Ici 0) 0 := by
    rw [ContinuousWithinAt, hf0]
    have hlim : Tendsto (fun x : ℝ => |C| * x ^ (μ + (N + 1 : ℕ))) (𝓝[Ici 0] 0) (𝓝 0) := by
      have := ((continuousAt_rpow_const 0 (μ + (N + 1 : ℕ)) (Or.inr hNμ.le)).const_mul |C|).tendsto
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
  have hcont : ContinuousOn f (Icc 0 1) := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with h | h
    · subst h; exact hcont0.mono Icc_subset_Ici_self
    · exact (((continuousAt_rpow_const x μ (Or.inl (ne_of_gt h)))).mul
        (hdψ x).continuousAt).continuousWithinAt
  have hderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt f (μ * x ^ (μ - 1) * ψ x + x ^ μ * ψ' x) x :=
    fun x hx => (hasDerivAt_rpow_const (Or.inl (ne_of_gt hx))).mul (hdψ x)
  have int1 : IntegrableOn (fun x => x ^ (μ - 1) * ψ x) (Ioc 0 1) :=
    integrableOn_Ioc_finitePartTrunc hg (by push_cast; linarith)
  have hg' : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.1 hg).2
  have int2 : IntegrableOn (fun x => x ^ μ * ψ' x) (Ioc 0 1) :=
    integrableOn_Ioc_finitePartTrunc hg' h
  have hint : IntegrableOn (fun x => μ * x ^ (μ - 1) * ψ x + x ^ μ * ψ' x) (Ioc 0 1) := by
    refine IntegrableOn.congr_fun ((int1.const_mul μ).add int2) (fun x _ => ?_) measurableSet_Ioc
    simp only [Pi.add_apply]; ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le zero_le_one hcont
    (fun x hx => (hderiv x hx.1).hasDerivWithinAt)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 hint)
  rw [intervalIntegral.integral_of_le zero_le_one, integral_add
    (IntegrableOn.congr_fun (int1.const_mul μ) (fun x _ => by ring) measurableSet_Ioc) int2,
    hf0, sub_zero] at hFTC
  simp only [mul_assoc] at hFTC
  rw [integral_const_mul] at hFTC
  have h1 : f 1 = ψ 1 := by simp [hf]
  rw [h1] at hFTC
  simp only [hψ, hψ'] at hFTC ⊢
  linarith

/-- **Integration by parts on `(1, ∞)`**: `∫₁^∞ x^μ g′ = −g(1) − μ ∫₁^∞ x^{μ−1} g`. -/
theorem integral_Ioi_one_rpow_mul_deriv (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (μ : ℝ) :
    ∫ x in Ioi 1, x ^ μ * deriv g x = -g 1 - μ * ∫ x in Ioi 1, x ^ (μ - 1) * g x := by
  set f := fun x : ℝ => x ^ μ * g x with hf
  have hd : ∀ x, HasDerivAt g (deriv g x) x := fun x =>
    ((hg.differentiable (by simp)) x).hasDerivAt
  have hderiv : ∀ x ∈ Ioi (1 : ℝ), HasDerivAt f (μ * x ^ (μ - 1) * g x + x ^ μ * deriv g x) x :=
    fun x hx => (hasDerivAt_rpow_const (Or.inl (ne_of_gt (zero_lt_one.trans hx)))).mul (hd x)
  have hg' : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.1 hg).2
  have int1 := integrableOn_Ioi_one_rpow_mul hg.continuous hc (μ - 1)
  have int2 := integrableOn_Ioi_one_rpow_mul hg'.continuous hc.deriv μ
  have hint : IntegrableOn (fun x => μ * x ^ (μ - 1) * g x + x ^ μ * deriv g x) (Ioi 1) := by
    refine IntegrableOn.congr_fun ((int1.const_mul μ).add int2) (fun x _ => ?_) measurableSet_Ioi
    simp only [Pi.add_apply]; ring
  have hlim : Tendsto f atTop (𝓝 0) := by
    obtain ⟨R, -, hR⟩ := exists_eq_zero_of_lt_of_hasCompactSupport hc
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop R] with x hx
    simp [hf, hR x hx]
  have hcont : ContinuousWithinAt f (Ici 1) 1 :=
    ((continuousAt_rpow_const 1 μ (Or.inl one_ne_zero)).mul
      (hd 1).continuousAt).continuousWithinAt
  have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint hlim
  rw [integral_add (IntegrableOn.congr_fun (int1.const_mul μ) (fun x _ => by ring)
    measurableSet_Ioi) int2] at hFTC
  simp only [mul_assoc] at hFTC
  rw [integral_const_mul] at hFTC
  simp only [hf, one_rpow, one_mul] at hFTC
  linarith

/-- The coefficient identity behind the derivative rule:
`∑_{i≤N} cᵢ − ∑_{j<N} c_{j+1}(j + 1)/(μ + j + 1) = μ ∑_{i≤N} cᵢ/(μ + i) + ∑_{i≤N, μ+i=0} cᵢ`. -/
theorem sum_taylorCoeff_identity (d : ℕ → ℝ) (μ : ℝ) (N : ℕ) :
    ∑ i ∈ Finset.range (N + 1), d i / (i.factorial : ℝ) -
        ∑ j ∈ Finset.range N, d (j + 1) / (j.factorial : ℝ) / (μ + j + 1) =
      μ * ∑ i ∈ Finset.range (N + 1), d i / (i.factorial : ℝ) / (μ + i) +
        ∑ i ∈ Finset.range (N + 1), d i / (i.factorial : ℝ) * (1 - (μ + i) / (μ + i)) := by
  have h1 : ∀ i : ℕ, d i / (i.factorial : ℝ) - μ * (d i / (i.factorial : ℝ) / (μ + i)) -
      d i / (i.factorial : ℝ) * (1 - (μ + i) / (μ + i)) =
      d i / (i.factorial : ℝ) * i / (μ + i) := fun i => by ring
  have h2 : ∑ i ∈ Finset.range (N + 1), d i / (i.factorial : ℝ) * i / (μ + i) =
      ∑ j ∈ Finset.range N, d (j + 1) / (j.factorial : ℝ) / (μ + j + 1) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, zero_div, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.factorial_succ]
    push_cast
    have : (j.factorial : ℝ) ≠ 0 := by positivity
    have : (j : ℝ) + 1 ≠ 0 := by positivity
    rw [show μ + (j + 1) = μ + j + 1 by ring]
    field_simp
  rw [Finset.mul_sum, ← h2, ← sub_eq_zero]
  rw [show ∀ a b c d : ℝ, a - b - (c + d) = a - c - d - b by intros; ring,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_eq_zero fun i _ => by rw [h1]; ring

/-- **The derivative rule with `N` terms**: `−⟨Fp x₊^μ, g′⟩ = μ⟨Fp x₊^{μ−1}, g⟩ + ∑ᵢ cᵢ`, the sum
over the `i ≤ N` with `μ + i = 0`, written `cᵢ (1 − (μ + i)/(μ + i))`; `μ + N > −1`. -/
theorem neg_finitePartTrunc_deriv (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) {N : ℕ}
    {μ : ℝ} (h : -1 < μ + N) :
    -finitePartTrunc N μ (deriv g) = μ * finitePartTrunc (N + 1) (μ - 1) g +
      ∑ i ∈ Finset.range (N + 1),
        iteratedDeriv i g 0 / (i.factorial : ℝ) * (1 - (μ + i) / (μ + i)) := by
  rw [finitePartTrunc, finitePartTrunc, integral_Ioc_rpow_mul_deriv_sub_taylor hg h,
    integral_Ioi_one_rpow_mul_deriv hg hc]
  simp only [← iteratedDeriv_succ']
  have hT : taylorAtZero g (N + 1) 1 = ∑ i ∈ Finset.range (N + 1),
      iteratedDeriv i g 0 / (i.factorial : ℝ) := by
    simp [taylorAtZero]
  rw [hT]
  have hs := sum_taylorCoeff_identity (fun i => iteratedDeriv i g 0) μ N
  have hc' : ∀ i : ℕ, μ - 1 + (i : ℝ) + 1 = μ + i := fun i => by ring
  simp only [hc'] at hs ⊢
  linear_combination hs

/-- **The derivative rule for every real `μ`** [BDS04, §1]:
`−⟨Fp x₊^μ, g′⟩ = μ⟨Fp x₊^{μ−1}, g⟩ + ∑_{i ≤ N, μ + i = 0} g^{(i)}(0)/i!`, for any `N` with
`μ + N > −1`. -/
theorem neg_finitePartPow_deriv (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) {N : ℕ}
    {μ : ℝ} (h : -1 < μ + N) :
    -finitePartPow μ (deriv g) = μ * finitePartPow (μ - 1) g +
      ∑ i ∈ Finset.range (N + 1),
        iteratedDeriv i g 0 / (i.factorial : ℝ) * (1 - (μ + i) / (μ + i)) := by
  have hg' : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.1 hg).2
  rw [finitePartPow_eq_finitePartTrunc hg' hc.deriv h,
    finitePartPow_eq_finitePartTrunc hg hc (N := N + 1) (by push_cast; linarith),
    neg_finitePartTrunc_deriv hg hc h]

/-- **The derivative rule off the poles** [BDS04, §1]: `(d/dx) Fp x₊^μ = μ Fp x₊^{μ−1}`,
`−⟨Fp x₊^μ, g′⟩ = μ⟨Fp x₊^{μ−1}, g⟩`, for `μ ∉ {0, −1, −2, …}`. -/
theorem neg_finitePartPow_deriv_of_ne (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    {μ : ℝ} (hμ : ∀ n : ℕ, μ ≠ -n) :
    -finitePartPow μ (deriv g) = μ * finitePartPow (μ - 1) g := by
  rw [neg_finitePartPow_deriv hg hc (lt_add_floor_neg_add_one μ), Finset.sum_eq_zero, add_zero]
  intro i _
  have : μ + i ≠ 0 := fun h' => hμ i (by linarith)
  rw [div_self this, sub_self, mul_zero]

/-! ## The principal value -/

/-- **At `μ = −1` and for `g(0) = 0` it is the integral** `∫₀^∞ g(x)/x dx`, absolutely
convergent. -/
theorem finitePartPow_neg_one_of_eq_zero (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (h0 : g 0 = 0) :
    IntegrableOn (fun x => x ^ (-1 : ℝ) * g x) (Ioi 0) ∧
      finitePartPow (-1) g = ∫ x in Ioi 0, x ^ (-1 : ℝ) * g x := by
  have hT : ∀ x, taylorAtZero g 1 x = 0 := fun x => by simp [taylorAtZero, h0]
  have i1 : IntegrableOn (fun x => x ^ (-1 : ℝ) * g x) (Ioc 0 1) := by
    have := integrableOn_Ioc_finitePartTrunc hg (N := 1) (μ := -1) (by norm_num)
    simpa [hT] using this
  have i2 := integrableOn_Ioi_one_rpow_mul hg.continuous hc (-1)
  have hi : IntegrableOn (fun x => x ^ (-1 : ℝ) * g x) (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]; exact i1.union i2
  refine ⟨hi, ?_⟩
  rw [finitePartPow_eq_finitePartTrunc hg hc (N := 1) (by norm_num), finitePartTrunc]
  simp only [hT, sub_zero, Finset.sum_range_one, iteratedDeriv_zero, h0, zero_div, add_zero]
  rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi i1 i2, Ioc_union_Ioi_eq_Ioi
    zero_le_one]

/-- **The principal value**: for `g(0) = 0`, `∫_ε^∞ g(x)/x dx → ⟨Fp x₊^{−1}, g⟩` as `ε → 0⁺`. -/
theorem tendsto_setIntegral_Ioi_finitePartPow_neg_one (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) (h0 : g 0 = 0) :
    Tendsto (fun ε : ℝ => ∫ x in Ioi ε, x ^ (-1 : ℝ) * g x) (𝓝[>] 0)
      (𝓝 (finitePartPow (-1) g)) := by
  obtain ⟨hFi, heq⟩ := finitePartPow_neg_one_of_eq_zero hg hc h0
  set F := fun x : ℝ => x ^ (-1 : ℝ) * g x with hF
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
  have hsum : ∀ ε : ℝ, 0 < ε →
      ∫ x in Ioi ε, F x = (∫ x in Ioi 0, F x) - ∫ x in (0 : ℝ)..ε, F x := by
    intro ε hε
    rw [← Ioc_union_Ioi_eq_Ioi hε.le, setIntegral_union Ioc_disjoint_Ioi_same
      measurableSet_Ioi (hFi.mono_set Ioc_subset_Ioi_self) (hFi.mono_set (Ioi_subset_Ioi hε.le)),
      intervalIntegral.integral_of_le hε.le]
    ring
  have := (tendsto_const_nhds (x := ∫ x in Ioi 0, F x)).sub hprim
  rw [sub_zero, ← heq] at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [hsum ε hε, heq]

/-! ## Taylor coefficients of `xˢ g` -/

/-- **The Taylor coefficients of `xˢ g`**: `(xˢg)^{(n+s)}(0)/(n + s)! = g^{(n)}(0)/n!`. -/
theorem iteratedDeriv_pow_mul_zero_div (hg : ContDiff ℝ ∞ g) (s n : ℕ) :
    iteratedDeriv (n + s) (fun x => x ^ s * g x) 0 / ((n + s).factorial : ℝ) =
      iteratedDeriv n g 0 / (n.factorial : ℝ) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hs : ContDiff ℝ ∞ (fun x : ℝ => x ^ s * g x) := (contDiff_id.pow s).mul hg
    have := iteratedDeriv_succ_id_mul_zero_div hs (n + s)
    rw [← ih, ← this, ← add_assoc]
    congr 2
    funext x
    ring

/-- If `S = xˢ g` on `(0, ∞)`, both smooth, then `S^{(n+s)}(0)/(n + s)! = g^{(n)}(0)/n!`. -/
theorem iteratedDeriv_zero_div_of_eqOn_pow_mul {S : ℝ → ℝ} (hS : ContDiff ℝ ∞ S)
    (hg : ContDiff ℝ ∞ g) {s : ℕ} (h : EqOn S (fun x => x ^ s * g x) (Ioi 0)) (n : ℕ) :
    iteratedDeriv (n + s) S 0 / ((n + s).factorial : ℝ) =
      iteratedDeriv n g 0 / (n.factorial : ℝ) := by
  rw [iteratedDeriv_zero_eq_of_eqOn_Ioi hS ((contDiff_id.pow s).mul hg) h]
  exact iteratedDeriv_pow_mul_zero_div hg s n

/-! ## The derivative rule -/

/-- **The derivative rule of the pseudofunctions** [BDS04, §1]:
`(d/dx) Fp x₊^{−n} = −n Fp x₊^{−n−1} + (−1)ⁿ/n! δ⁽ⁿ⁾`, `⟨δ⁽ⁿ⁾, g⟩ = (−1)ⁿg⁽ⁿ⁾(0)`, in the form
`−⟨Fp x₊^{−n}, g′⟩ = −n⟨Fp x₊^{−n−1}, g⟩ + g⁽ⁿ⁾(0)/n!`; at `n = 0`, `Y′ = δ`. -/
theorem pseudofunction_deriv {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (n : ℕ) :
    -pseudofunction n (deriv g) =
      -(n : ℝ) * pseudofunction (n + 1) g + iteratedDeriv n g 0 / (n.factorial : ℝ) := by
  have h := neg_finitePartTrunc_deriv hg hc (N := n) (μ := -(n : ℝ)) (by simp)
  rw [finitePartTrunc_neg_natCast, show -(n : ℝ) - 1 = -((n + 1 : ℕ) : ℝ) by push_cast; ring,
    finitePartTrunc_neg_natCast, Finset.sum_range_succ,
    Finset.sum_eq_zero fun i hi => ?_] at h
  · simpa using h
  · have hi : (i : ℝ) < n := by exact_mod_cast Finset.mem_range.1 hi
    rw [div_self (by linarith), sub_self, mul_zero]

/-- **The derivative rule with the delta distribution** [BDS04, §1]:
`(d/dx) Fp x₊^{−n} = −n Fp x₊^{−n−1} + (−1)ⁿ/n! δ⁽ⁿ⁾`, `⟨δ⁽ⁿ⁾, g⟩ = (−1)ⁿ g⁽ⁿ⁾(0)`. -/
theorem pseudofunction_deriv_delta {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (n : ℕ) :
    -pseudofunction n (deriv g) = -(n : ℝ) * pseudofunction (n + 1) g +
      (-1) ^ n / (n.factorial : ℝ) * ((-1) ^ n * iteratedDeriv n g 0) := by
  have hsq : ((-1 : ℝ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
  rw [pseudofunction_deriv hg hc n]
  have : ((-1 : ℝ) ^ n / (n.factorial : ℝ)) * ((-1) ^ n * iteratedDeriv n g 0) =
      iteratedDeriv n g 0 / (n.factorial : ℝ) := by
    rw [div_mul_eq_mul_div, ← mul_assoc, hsq, one_mul]
  rw [this]

end Trunc

/-! ## The pole term of the derivative rule -/

/-- The pole term of the derivative rule at `Fp r₊^ν` applied to `G`, with `N` terms:
`∑_{i ≤ N, ν + i = 0} G^{(i)}(0)/i!`. -/
def finitePartPoleTerm (N : ℕ) (ν : ℝ) (G : ℝ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range (N + 1), iteratedDeriv i G 0 / (i.factorial : ℝ) * (1 - (ν + i) / (ν + i))

theorem finitePartPoleTerm_neg_nat {N n : ℕ} (hn : n ≤ N) (G : ℝ → ℝ) :
    finitePartPoleTerm N (-(n : ℝ)) G = iteratedDeriv n G 0 / (n.factorial : ℝ) := by
  rw [finitePartPoleTerm, Finset.sum_eq_single n]
  · simp
  · intro i _ hi
    have : -(n : ℝ) + i ≠ 0 := fun h' => hi (by exact_mod_cast (by linarith : (i : ℝ) = n))
    rw [div_self this, sub_self, mul_zero]
  · intro h
    exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hn)) h

/-- The pole term is linear in `G`. -/
theorem finitePartPoleTerm_add {G₁ G₂ : ℝ → ℝ} (h₁ : ContDiff ℝ ∞ G₁) (h₂ : ContDiff ℝ ∞ G₂)
    (N : ℕ) (ν : ℝ) :
    finitePartPoleTerm N ν (fun r => G₁ r + G₂ r) =
      finitePartPoleTerm N ν G₁ + finitePartPoleTerm N ν G₂ := by
  rw [finitePartPoleTerm, finitePartPoleTerm, finitePartPoleTerm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (fun r => G₁ r + G₂ r) = G₁ + G₂ from rfl,
    iteratedDeriv_add (h₁.contDiffAt.of_le (mod_cast le_top))
      (h₂.contDiffAt.of_le (mod_cast le_top))]
  ring

theorem finitePartPoleTerm_const_mul {G : ℝ → ℝ} (h : ContDiff ℝ ∞ G) (a : ℝ) (N : ℕ) (ν : ℝ) :
    finitePartPoleTerm N ν (fun r => a * G r) = a * finitePartPoleTerm N ν G := by
  rw [finitePartPoleTerm, finitePartPoleTerm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedDeriv_const_mul a (h.contDiffAt.of_le (mod_cast le_top))]
  ring

/-- The pole term vanishes when the Taylor coefficients at the poles do. -/
theorem finitePartPoleTerm_eq_zero {N : ℕ} {ν : ℝ} {G : ℝ → ℝ}
    (h : ∀ i : ℕ, ν + i = 0 → iteratedDeriv i G 0 = 0) : finitePartPoleTerm N ν G = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  rcases eq_or_ne (ν + i) 0 with h0 | h0
  · rw [h i h0, zero_div, zero_mul]
  · rw [div_self h0, sub_self, mul_zero]

/-- A smooth function of parity `(−1)^d` has vanishing derivatives at `0` of the opposite
parity. -/
theorem iteratedDeriv_zero_eq_zero_of_parity {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {d : ℕ}
    (h : ∀ x, f (-x) = (-1) ^ d * f x) {n : ℕ} (hn : Odd (n + d)) :
    iteratedDeriv n f 0 = 0 := by
  have h1 := iteratedDeriv_comp_neg n f 0
  have hfun : (fun x => f (-x)) = fun x => (-1) ^ d * f x := funext h
  rw [hfun, iteratedDeriv_const_mul _ (hf.contDiffAt.of_le (mod_cast le_top)), neg_zero,
    smul_eq_mul] at h1
  have h2 : ((-1 : ℝ) ^ n) = -(-1) ^ d := by
    rcases Nat.even_or_odd d with hd | hd
    · have : Odd n := by
        rcases hd with ⟨a, ha⟩
        rcases hn with ⟨b, hb⟩
        exact ⟨b - a, by omega⟩
      rw [this.neg_one_pow, hd.neg_one_pow]
    · have : Even n := by
        rcases hd with ⟨a, ha⟩
        rcases hn with ⟨b, hb⟩
        exact ⟨b - a, by omega⟩
      rw [this.neg_one_pow, hd.neg_one_pow, neg_neg]
  rw [h2] at h1
  have h3 : (2 * (-1 : ℝ) ^ d) * iteratedDeriv n f 0 = 0 := by linarith
  have hne : (2 * (-1 : ℝ) ^ d) ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero d (by norm_num))
  exact (mul_eq_zero.1 h3).resolve_left hne

end ClassicalAnalysis
