/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DistributionTheory.HalfLinePowerResidues
public import ClassicalAnalysis.SpecialFunctions.ComplexPochhammer

/-!
# `Fp x₊^μ` and `x₊^μ/Γ(μ + 1)` in the complex `μ`

[BDS04, §1]: as a function of `μ ∈ ℂ`, `x₊^μ` is holomorphic in `Re μ > −1`, by analytic
continuation `Fp x₊^μ` is holomorphic in `ℂ ∖ {−1, −2, …}` with simple poles at `μ = −n`, and
`⟨x₊^μ/Γ(μ + 1), φ⟩` is an entire function, equal to `⟨δ^{(n−1)}, φ⟩ = (−1)^{n−1}φ^{(n−1)}(0)` at
`μ = −n`. The continuations `F_N(s)` of `ClassicalAnalysis/DistributionTheory/HalfLinePowerResidues.lean`, in the
Mellin variable `s = μ + 1`, live on the half-planes `Re s > −N`; here they are glued:

* `gammaNormalizedCont φ N` — `F_N(μ + 1)/Γ(μ + 1)` written without division by the poles,
  `mellin R_N(μ + 1)/Γ(μ + 1) + ∑_{k≤N} c_k (μ + 1)(μ + 2)⋯(μ + k)/Γ(μ + k + 2)`, holomorphic on
  `Re μ > −N − 1` (`differentiableOn_gammaNormalizedCont`);
* `gammaNormalizedCont_eqOn` — for `N ≤ N'` the two agree on `Re μ > −N − 1`, by the identity
  theorem;
* `finitePartGammaCont`, `differentiable_finitePartGammaCont` — **the entire function
  `⟨x₊^μ/Γ(μ + 1), φ⟩`**, with `finitePartGammaCont_neg_natCast_sub_one`, its value
  `(−1)ᵏφ^{(k)}(0)` at `μ = −k − 1`;
* `finitePartCont` — `Γ(μ + 1)` times it, **the continuation of `⟨x₊^μ, φ⟩`**, holomorphic off
  `{−1, −2, …}` (`analyticAt_finitePartCont`, `differentiableAt_finitePartCont`), equal to `F_N(μ + 1)`
  (`finitePartCont_eq_halfLinePowerCont`) and to `∫₀^∞ x^μφ` for `Re μ > −1`, with residue
  `φ^{(k)}(0)/k!` at `μ = −k − 1` (`tendsto_mul_finitePartCont`).

Here `φ : ℝ → ℂ` is smooth with `φ = O(x^{−a})` at `+∞` for every `a`.

`eventually_add_ne_neg_natCast_sub_one`: near a pole, no other point is a pole.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Asymptotics Finset MeasureTheory Complex
open scoped ContDiff

namespace ClassicalAnalysis

/-- `F_N(μ + 1)/Γ(μ + 1)` in a form holomorphic on `Re μ > −N − 1`:
`mellin R_N(μ + 1)/Γ(μ + 1) + ∑_{k≤N} c_k (μ + 1)⋯(μ + k)/Γ(μ + k + 2)`. -/
def gammaNormalizedCont (φ : ℝ → ℂ) (N : ℕ) (μ : ℂ) : ℂ :=
  mellin (halfLineRemainder φ N) (μ + 1) * (Gamma (μ + 1))⁻¹ +
    ∑ k ∈ range (N + 1), halfLineTaylorCoeff φ k *
      ((∏ i ∈ range k, (μ + 1 + i)) * (Gamma (μ + 1 + k + 1))⁻¹)

/-- **`⟨x₊^μ/Γ(μ + 1), φ⟩`** [BDS04, §1], the entire function. -/
def finitePartGammaCont (φ : ℝ → ℂ) (μ : ℂ) : ℂ :=
  gammaNormalizedCont φ (⌊-μ.re⌋₊ + 1) μ

/-- **`⟨Fp x₊^μ, φ⟩` for complex `μ`** [BDS04, §1], `Γ(μ + 1)⟨x₊^μ/Γ(μ + 1), φ⟩`. -/
def finitePartCont (φ : ℝ → ℂ) (μ : ℂ) : ℂ :=
  Gamma (μ + 1) * finitePartGammaCont φ μ

/-- `Γ(s + k + 1) = s(s + 1)⋯(s + k) Γ(s)` off the poles. -/
theorem Gamma_add_nat_add_one {s : ℂ} (hs : ∀ m : ℕ, s ≠ -m) (k : ℕ) :
    Gamma (s + k + 1) = (∏ i ∈ range (k + 1), (s + i)) * Gamma s := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero, add_zero, zero_add, Finset.prod_range_one]
    exact Gamma_add_one s (by simpa using hs 0)
  | succ k ih =>
    have hne : s + ((k + 1 : ℕ) : ℂ) ≠ 0 := fun h => hs (k + 1) (by linear_combination h)
    rw [show s + ((k + 1 : ℕ) : ℂ) + 1 = (s + ((k + 1 : ℕ) : ℂ)) + 1 by ring, Gamma_add_one _ hne,
      prod_range_succ (n := k + 1), show s + ((k + 1 : ℕ) : ℂ) = s + k + 1 by push_cast; ring, ih]
    ring

/-- `∏_{i<k} (i − k) = (−1)ᵏ k!`. -/
theorem prod_range_neg_add (k : ℕ) :
    ∏ i ∈ range k, (-(k : ℂ) + i) = (-1) ^ k * k.factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ', Nat.factorial_succ]
    have : ∀ i ∈ range k, -((k + 1 : ℕ) : ℂ) + ((i + 1 : ℕ) : ℂ) = -(k : ℂ) + i := fun i _ => by
      push_cast; ring
    rw [prod_congr rfl this, ih]
    push_cast
    ring

variable {φ : ℝ → ℂ}

/-- At `μ = −k − 1`, `k ≤ N`: `F_N/Γ` has the value `(−1)ᵏφ^{(k)}(0) = ⟨δ^{(k)}, φ⟩`. -/
theorem gammaNormalizedCont_neg_natCast_sub_one {N k : ℕ} (hk : k ≤ N) :
    gammaNormalizedCont φ N (-(k : ℂ) - 1) = (-1) ^ k * iteratedDeriv k φ 0 := by
  have hs : -(k : ℂ) - 1 + 1 = -(k : ℂ) := by ring
  rw [gammaNormalizedCont, hs, Gamma_neg_nat_eq_zero, inv_zero, mul_zero, zero_add,
    sum_eq_single k]
  · rw [show -(k : ℂ) + k + 1 = 1 by ring, Gamma_one, inv_one, mul_one, prod_range_neg_add,
      halfLineTaylorCoeff]
    have : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    field_simp
  · intro j _ hjk
    rcases lt_or_gt_of_ne hjk with h | h
    · rw [show -(k : ℂ) + j + 1 = -((k - j - 1 : ℕ) : ℂ) by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring,
        Gamma_neg_nat_eq_zero, inv_zero, mul_zero, mul_zero]
    · rw [prod_eq_zero (i := k) (Finset.mem_range.2 h) (by ring), zero_mul, mul_zero]
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

/-- Off the poles, `gammaNormalizedCont φ N μ = F_N(μ + 1)/Γ(μ + 1)`. -/
theorem gammaNormalizedCont_eq {N : ℕ} {μ : ℂ} (hμ : ∀ m : ℕ, μ + 1 ≠ -m) :
    gammaNormalizedCont φ N μ = halfLinePowerCont φ N (μ + 1) / Gamma (μ + 1) := by
  have hΓ := Gamma_ne_zero hμ
  rw [gammaNormalizedCont, halfLinePowerCont, add_div, sum_div, div_eq_mul_inv]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  have hP := Gamma_add_nat_add_one hμ k
  rw [prod_range_succ] at hP
  have hk : μ + 1 + k ≠ 0 := fun h => hμ k (by linear_combination h)
  have hprod : ∏ i ∈ range k, (μ + 1 + i) ≠ 0 :=
    prod_ne_zero_iff.2 fun i _ h => hμ i (by linear_combination h)
  rw [hP]
  field_simp

variable (hφ : ContDiff ℝ ∞ φ) (hφ_top : ∀ a : ℝ, φ =O[atTop] (· ^ (-a)))
include hφ hφ_top

/-- `gammaNormalizedCont φ N` is holomorphic on `Re μ > −N − 1`. -/
theorem differentiableOn_gammaNormalizedCont (N : ℕ) :
    DifferentiableOn ℂ (gammaNormalizedCont φ N) {μ | -(N : ℝ) - 1 < μ.re} := by
  intro μ hμ
  refine DifferentiableAt.differentiableWithinAt ?_
  have hμ' : -(N : ℝ) - 1 < μ.re := hμ
  have h1 := differentiableAt_mellin_halfLineRemainder (hφ.of_le (by exact_mod_cast le_top)) hφ_top
      (s := μ + 1) (by simp only [add_re, one_re]; linarith)
  have hm : DifferentiableAt ℂ (fun μ : ℂ => mellin (halfLineRemainder φ N) (μ + 1)) μ :=
    DifferentiableAt.comp (g := mellin (halfLineRemainder φ N)) (f := fun μ : ℂ => μ + 1) μ h1
      (by fun_prop)
  refine (hm.mul ((differentiable_one_div_Gamma).differentiableAt.comp μ
    (by fun_prop : DifferentiableAt ℂ (fun μ : ℂ => μ + 1) μ))).add ?_
  refine DifferentiableAt.fun_sum fun k _ => (differentiableAt_const _).mul ?_
  refine (DifferentiableAt.fun_finsetProd fun i _ => ((differentiableAt_id).add_const _).add_const _).mul
    ((differentiable_one_div_Gamma).differentiableAt.comp μ ?_)
  fun_prop

/-- For `Re μ > −1`, `gammaNormalizedCont φ N μ = (∫₀^∞ x^μφ)/Γ(μ + 1)`. -/
theorem gammaNormalizedCont_eq_integral (N : ℕ) {μ : ℂ} (hμ : -1 < μ.re) :
    gammaNormalizedCont φ N μ = (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ μ * φ t) / Gamma (μ + 1) := by
  have hpole : ∀ m : ℕ, μ + 1 ≠ -m := fun m h => by
    have := congrArg re h
    simp at this
    have : (0 : ℝ) ≤ m := m.cast_nonneg
    linarith
  rw [gammaNormalizedCont_eq hpole,
    integral_cpow_mul_eq_halfLinePowerCont (hφ.of_le (by exact_mod_cast le_top)) hφ_top hμ]

/-- **The continuations agree**: for `N ≤ N'`, `gammaNormalizedCont φ N = gammaNormalizedCont φ N'`
on `Re μ > −N − 1`, by the identity theorem from `Re μ > −1`. -/
theorem gammaNormalizedCont_eqOn {N N' : ℕ} (hNN : N ≤ N') :
    EqOn (gammaNormalizedCont φ N) (gammaNormalizedCont φ N') {μ | -(N : ℝ) - 1 < μ.re} := by
  have hU : IsOpen {μ : ℂ | -(N : ℝ) - 1 < μ.re} := isOpen_lt continuous_const continuous_re
  have hsub : {μ : ℂ | -(N : ℝ) - 1 < μ.re} ⊆ {μ : ℂ | -(N' : ℝ) - 1 < μ.re} := fun μ hμ => by
    simp only [mem_ofPred_eq] at hμ ⊢
    have : (N : ℝ) ≤ N' := by exact_mod_cast hNN
    linarith
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    ((differentiableOn_gammaNormalizedCont hφ hφ_top N).analyticOnNhd hU)
    (((differentiableOn_gammaNormalizedCont hφ hφ_top N').mono hsub).analyticOnNhd hU)
    (convex_halfSpace_re_gt _).isPreconnected (z₀ := 0) (by simp only [mem_ofPred_eq, zero_re]; linarith) ?_
  filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
    (show (0 : ℂ) ∈ {μ : ℂ | -1 < μ.re} by simp)] with μ hμ
  rw [gammaNormalizedCont_eq_integral hφ hφ_top N hμ, gammaNormalizedCont_eq_integral hφ hφ_top N' hμ]

/-- `⟨x₊^μ/Γ(μ + 1), φ⟩` is `gammaNormalizedCont φ N μ` wherever `Re μ > −N − 1`. -/
theorem finitePartGammaCont_eq {N : ℕ} {μ : ℂ} (hμ : -(N : ℝ) - 1 < μ.re) :
    finitePartGammaCont φ μ = gammaNormalizedCont φ N μ := by
  set M := ⌊-μ.re⌋₊ + 1
  have hM : -(M : ℝ) - 1 < μ.re := by
    have := Nat.lt_floor_add_one (-μ.re)
    push_cast [M]
    linarith
  have hmin : -((min N M : ℕ) : ℝ) - 1 < μ.re := by
    rcases le_total N M with h | h
    · rw [min_eq_left h]; exact hμ
    · rw [min_eq_right h]; exact hM
  rw [finitePartGammaCont, ← gammaNormalizedCont_eqOn hφ hφ_top (min_le_right N M) hmin,
    gammaNormalizedCont_eqOn hφ hφ_top (min_le_left N M) hmin]

/-- **`⟨x₊^μ/Γ(μ + 1), φ⟩` is an entire function** [BDS04, §1]. -/
theorem differentiable_finitePartGammaCont : Differentiable ℂ (finitePartGammaCont φ) := by
  intro μ₀
  set M := ⌊-μ₀.re⌋₊ + 1
  have hM : -(M : ℝ) - 1 < μ₀.re := by
    have := Nat.lt_floor_add_one (-μ₀.re)
    push_cast [M]
    linarith
  have hU : IsOpen {μ : ℂ | -(M : ℝ) - 1 < μ.re} := isOpen_lt continuous_const continuous_re
  have heq : finitePartGammaCont φ =ᶠ[𝓝 μ₀] gammaNormalizedCont φ M := by
    filter_upwards [hU.mem_nhds hM] with μ hμ using finitePartGammaCont_eq hφ hφ_top hμ
  exact (((differentiableOn_gammaNormalizedCont hφ hφ_top M).differentiableAt
    (hU.mem_nhds hM))).congr_of_eventuallyEq heq

/-- **`[x₊^μ/Γ(μ + 1)]_{μ=−n} = δ^{(n−1)}`** [BDS04, §1]: at `μ = −k − 1` the entire function is
`(−1)ᵏφ^{(k)}(0)`. -/
theorem finitePartGammaCont_neg_natCast_sub_one (k : ℕ) :
    finitePartGammaCont φ (-(k : ℂ) - 1) = (-1) ^ k * iteratedDeriv k φ 0 := by
  rw [finitePartGammaCont_eq hφ hφ_top (N := k + 1) (by simp),
    gammaNormalizedCont_neg_natCast_sub_one (Nat.le_succ k)]

/-- `⟨x₊^μ/Γ(μ + 1), φ⟩ = (∫₀^∞ x^μφ)/Γ(μ + 1)` for `Re μ > −1`. -/
theorem finitePartGammaCont_eq_integral {μ : ℂ} (hμ : -1 < μ.re) :
    finitePartGammaCont φ μ = (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ μ * φ t) / Gamma (μ + 1) := by
  rw [finitePartGammaCont_eq hφ hφ_top (N := 0) (by simpa using hμ),
    gammaNormalizedCont_eq_integral hφ hφ_top 0 hμ]

/-- `⟨Fp x₊^μ, φ⟩ = F_N(μ + 1)` for `Re μ > −N − 1` off the poles. -/
theorem finitePartCont_eq_halfLinePowerCont {N : ℕ} {μ : ℂ} (hμ : -(N : ℝ) - 1 < μ.re)
    (hpole : ∀ m : ℕ, μ + 1 ≠ -m) :
    finitePartCont φ μ = halfLinePowerCont φ N (μ + 1) := by
  rw [finitePartCont, finitePartGammaCont_eq hφ hφ_top hμ, gammaNormalizedCont_eq hpole,
    mul_div_cancel₀ _ (Gamma_ne_zero hpole)]

/-- **`⟨Fp x₊^μ, φ⟩` continues `∫₀^∞ x^μφ`** from `Re μ > −1`. -/
theorem finitePartCont_eq_integral {μ : ℂ} (hμ : -1 < μ.re) :
    finitePartCont φ μ = ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ μ * φ t := by
  have hpole : ∀ m : ℕ, μ + 1 ≠ -m := fun m h => by
    have := congrArg re h
    simp at this
    have : (0 : ℝ) ≤ m := m.cast_nonneg
    linarith
  rw [finitePartCont, finitePartGammaCont_eq_integral hφ hφ_top hμ,
    mul_div_cancel₀ _ (Gamma_ne_zero hpole)]

/-- `Fp x₊^μ` is analytic off its poles `μ = −1, −2, …`. -/
theorem analyticAt_finitePartCont {μ : ℂ} (h : ∀ n : ℕ, μ ≠ -(n : ℂ) - 1) :
    AnalyticAt ℂ (finitePartCont φ) μ := by
  have hpole : ∀ n : ℕ, μ + 1 ≠ -n := fun n hn => h n (by linear_combination hn)
  show AnalyticAt ℂ (fun μ => Complex.Gamma (μ + 1) * finitePartGammaCont φ μ) μ
  exact ((analyticAt_complexGamma hpole).comp (f := fun μ : ℂ => μ + 1) (by fun_prop)).mul
    ((differentiable_finitePartGammaCont hφ hφ_top).analyticAt μ)

/-- **`⟨Fp x₊^μ, φ⟩` is holomorphic in `ℂ ∖ {−1, −2, …}`** [BDS04, §1]. -/
theorem differentiableAt_finitePartCont {μ : ℂ} (hμ : ∀ n : ℕ, μ ≠ -(n : ℂ) - 1) :
    DifferentiableAt ℂ (finitePartCont φ) μ :=
  (analyticAt_finitePartCont hφ hφ_top hμ).differentiableAt

/-- **The residues** [BDS04, §1]: `(μ + k + 1)⟨Fp x₊^μ, φ⟩ → φ^{(k)}(0)/k!` as `μ → −k − 1`, the
simple pole at `μ = −n` having residue `(−1)^{n−1}/(n − 1)! δ^{(n−1)}`. -/
theorem tendsto_mul_finitePartCont (k : ℕ) :
    Tendsto (fun μ : ℂ => (μ + k + 1) * finitePartCont φ μ) (𝓝[≠] (-(k : ℂ) - 1))
      (𝓝 (halfLineTaylorCoeff φ k)) := by
  have hres := tendsto_mul_halfLinePowerCont (hφ.of_le (by exact_mod_cast le_top)) hφ_top
    (N := k + 1) (k := k) (by omega)
  have hshift : Tendsto (fun μ : ℂ => μ + 1) (𝓝[≠] (-(k : ℂ) - 1)) (𝓝[≠] (-(k : ℂ))) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hc : Continuous fun μ : ℂ => μ + 1 := by fun_prop
      have := (hc.tendsto (-(k : ℂ) - 1)).mono_left (nhdsWithin_le_nhds (s := {-(k : ℂ) - 1}ᶜ))
      rwa [show -(k : ℂ) - 1 + 1 = -(k : ℂ) by ring] at this
    · filter_upwards [self_mem_nhdsWithin] with μ hμ h
      exact hμ (by simp only [mem_singleton_iff] at h ⊢; linear_combination h)
  refine (hres.comp hshift).congr' ?_
  have hball : Metric.ball (-(k : ℂ) - 1) (1 / 2) ∈ 𝓝[≠] (-(k : ℂ) - 1) :=
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ (by norm_num))
  filter_upwards [hball, self_mem_nhdsWithin] with μ hμb hμ
  have hpole : ∀ m : ℕ, μ + 1 ≠ -m := fun m h => by
    have hd : dist μ (-(k : ℂ) - 1) = ‖((k : ℂ) - m)‖ := by
      rw [dist_eq_norm]; congr 1; linear_combination h
    have hlt : ‖((k : ℂ) - m)‖ < 1 / 2 := hd ▸ Metric.mem_ball.1 hμb
    have hkm : (k : ℂ) - m = (((k : ℤ) - m : ℤ) : ℂ) := by push_cast; ring
    rw [hkm, Complex.norm_intCast] at hlt
    have hint : ((k : ℤ) - m) = 0 := by
      by_contra hne
      have : (1 : ℝ) ≤ |(((k : ℤ) - m : ℤ) : ℝ)| := by
        exact_mod_cast Int.one_le_abs hne
      linarith
    have hmk : m = k := by omega
    subst hmk
    exact hμ (by simp only [mem_singleton_iff]; linear_combination h)
  have hre : -((k + 1 : ℕ) : ℝ) - 1 < μ.re := by
    have h1 := Metric.mem_ball.1 hμb
    rw [dist_eq_norm] at h1
    have h2 := abs_re_le_norm (μ - (-(k : ℂ) - 1))
    simp only [sub_re, neg_re, natCast_re, one_re] at h2
    have := neg_abs_le (μ.re - (-(k : ℝ) - 1))
    push_cast
    linarith
  simp only [Function.comp, finitePartCont_eq_halfLinePowerCont hφ hφ_top hre hpole]
  ring_nf

/-! ## The poles near a pole -/

omit hφ hφ_top in
/-- Near `s₀` with `s₀ + a = −n`, no other `s` has `s + a` a negative integer. -/
theorem eventually_add_ne_neg_natCast_sub_one {s₀ a : ℂ} {n : ℕ} (h : s₀ + a = -(n : ℂ)) :
    ∀ᶠ z in 𝓝[≠] s₀, ∀ k : ℕ, z + a ≠ -(k : ℂ) - 1 := by
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds s₀ one_pos)] with
    z hne hb k hk
  have hz : z - s₀ = ((n - k - 1 : ℤ) : ℂ) := by push_cast; linear_combination hk - h
  rcases eq_or_ne ((n : ℤ) - k - 1) 0 with h0 | h0
  · rw [h0] at hz
    exact hne (by simpa [sub_eq_zero] using hz)
  · rw [Metric.mem_ball, Complex.dist_eq, hz, Complex.norm_intCast] at hb
    have : (1 : ℝ) ≤ |(((n : ℤ) - k - 1 : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h0
    linarith

end ClassicalAnalysis
