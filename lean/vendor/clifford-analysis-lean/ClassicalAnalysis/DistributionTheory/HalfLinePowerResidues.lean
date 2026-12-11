/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.Calculus.Taylor

/-!
# The distribution `x₊^λ`: continuation and residues

[DSS92, III.5.2, p. 349] recalls, for the definition of `ρ^α` and of the Riesz symbol
`(−iy)^α`, the distribution `x₊^λ` on the real line: for `Re λ > −1`,
`⟨x₊^λ, φ⟩ = ∫_0^{+∞} x^λ φ(x) dx`; it extends holomorphically to `λ ∈ ℂ ∖ {−1, −2, …}`, and

`Res(x₊^λ, −n) = (−1)^{n−1} δ^{(n−1)}/(n − 1)!`,  `n ≥ 1`,

that is, the residue applied to `φ` is `φ^{(n−1)}(0)/(n − 1)!`. Here this is proved for test
functions in the sense of rapid decay at `+∞`: `φ : ℝ → ℂ` of class `C^N` with
`φ = O(x^{−a})` at `+∞` for every `a`. In the variable `s = λ + 1`, `⟨x₊^λ, φ⟩` is the Mellin
transform `mellin φ s`, and the continuation is the classical subtraction of the Taylor
polynomial on `(0, 1]`:

`mellin φ s = mellin R_N s + ∑_{k ≤ N} (φ^{(k)}(0)/k!)/(s + k)`,
`R_N = φ − 1_{(0,1]} ∑_{k ≤ N} φ^{(k)}(0) x^k/k!`,

where `R_N = O(x^N)` at `0` (Taylor's theorem), so `mellin R_N` is holomorphic on `Re s > −N`.

* `halfLineTaylorCoeff`, `halfLineMonomial`, `halfLineRemainder`, `halfLinePowerCont` — the
  coefficients `c_k = φ^{(k)}(0)/k!`, `1_{(0,1]} x^k`, `R_N`, and the continuation
  `F_N(s) = mellin R_N s + ∑_{k ≤ N} c_k/(s + k)`.
* `mellin_eq_halfLinePowerCont` — `mellin φ s = F_N(s)` for `Re s > 0`, i.e.
  `∫_0^∞ x^λ φ(x) dx = F_N(λ + 1)` for `Re λ > −1` (`integral_cpow_mul_eq_halfLinePowerCont`).
* `differentiableAt_mellin_halfLineRemainder` — `mellin R_N` is holomorphic on `Re s > −N`; so
  `F_N` is holomorphic on `Re s > −N` off `s = 0, −1, …, −N`
  (`differentiableAt_halfLinePowerCont`).
* `halfLinePowerCont_eq_of_le` — the continuations for `N ≤ N'` agree where both are defined.
* `tendsto_mul_halfLinePowerCont` — **the residues**: `(s + k) F_N(s) → φ^{(k)}(0)/k!` as
  `s → −k`, `k < N`; in `λ = s − 1`, `Res(x₊^λ, −(k + 1)) φ = φ^{(k)}(0)/k!`.

## Deviations from the source

The source works with `φ ∈ S(ℝ)` and states the residues as distributions; here the residue is
the limit `(s + k) F_N(s) → c_k` for one `φ` at a time, the continuation is the explicit `F_N`,
and the decay hypothesis replaces the Schwartz class.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Asymptotics Finset MeasureTheory

namespace ClassicalAnalysis

variable {φ : ℝ → ℂ}

/-- The Taylor coefficient `c_k = φ^{(k)}(0)/k!`. -/
def halfLineTaylorCoeff (φ : ℝ → ℂ) (k : ℕ) : ℂ :=
  iteratedDeriv k φ 0 / (k.factorial : ℂ)

/-- `1_{(0,1]}(x) x^k`. -/
def halfLineMonomial (k : ℕ) : ℝ → ℂ :=
  indicator (Ioc 0 1) fun t => (t : ℂ) ^ k

/-- The remainder `R_N = φ − 1_{(0,1]} ∑_{k ≤ N} c_k x^k`. -/
def halfLineRemainder (φ : ℝ → ℂ) (N : ℕ) : ℝ → ℂ :=
  fun t => φ t - ∑ k ∈ range (N + 1), halfLineTaylorCoeff φ k * halfLineMonomial k t

/-- **The continuation** `F_N(s) = mellin R_N s + ∑_{k ≤ N} c_k/(s + k)` of `s ↦ ⟨x₊^{s−1}, φ⟩`. -/
def halfLinePowerCont (φ : ℝ → ℂ) (N : ℕ) (s : ℂ) : ℂ :=
  mellin (halfLineRemainder φ N) s + ∑ k ∈ range (N + 1), halfLineTaylorCoeff φ k / (s + k)

theorem hasMellin_halfLineMonomial (k : ℕ) {s : ℂ} (hs : 0 < s.re + k) :
    HasMellin (halfLineMonomial k) s (1 / (s + k)) := by
  have h := hasMellin_cpow_Ioc (k : ℂ) (s := s) (by simpa using hs)
  have hfun : (indicator (Ioc 0 1) fun t : ℝ => (t : ℂ) ^ (k : ℂ)) = halfLineMonomial k := by
    funext t
    simp only [halfLineMonomial, indicator, Complex.cpow_natCast]
  rwa [hfun] at h

theorem hasMellin_finsetSum {ι : Type*} (T : Finset ι) {g : ι → ℝ → ℂ} {s : ℂ}
    (hg : ∀ i ∈ T, MellinConvergent (g i) s) :
    HasMellin (fun t => ∑ i ∈ T, g i t) s (∑ i ∈ T, mellin (g i) s) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨by simp [MellinConvergent], by simp [mellin]⟩
  | insert a T ha ih =>
    have ih' := ih fun i hi => hg i (mem_insert_of_mem hi)
    have h := hasMellin_add (hg a (mem_insert_self a T)) ih'.1
    simp only [sum_insert ha]
    exact ⟨h.1, by rw [h.2, ih'.2]⟩

/-- The Taylor polynomial of `φ` at `0` is `∑_{k ≤ N} c_k x^k`. -/
theorem taylorWithinEval_univ_eq (φ : ℝ → ℂ) (N : ℕ) (t : ℝ) :
    taylorWithinEval φ N univ 0 t = ∑ k ∈ range (N + 1), halfLineTaylorCoeff φ k * (t : ℂ) ^ k := by
  rw [taylor_within_apply]
  refine sum_congr rfl fun k _ => ?_
  rw [iteratedDerivWithin_univ, halfLineTaylorCoeff, Complex.real_smul, sub_zero]
  push_cast
  field_simp

/-- The Mellin transform of `c_k 1_{(0,1]} x^k` is `c_k/(s + k)`. -/
private theorem hasMellin_taylorTerm (k : ℕ) {s : ℂ} (hs : 0 < s.re + k) :
    HasMellin (fun t => halfLineTaylorCoeff φ k * halfLineMonomial k t) s
      (halfLineTaylorCoeff φ k / (s + k)) := by
  have h := hasMellin_halfLineMonomial k hs
  have h2 := hasMellin_const_smul h.1 (halfLineTaylorCoeff φ k)
  simp only [smul_eq_mul, h.2] at h2
  exact ⟨h2.1, by rw [h2.2]; ring⟩

variable {N : ℕ} (hφ : ContDiff ℝ N φ) (hφ_top : ∀ a : ℝ, φ =O[atTop] (· ^ (-a)))
include hφ hφ_top

omit hφ_top in
theorem locallyIntegrableOn_halfLineRemainder :
    LocallyIntegrableOn (halfLineRemainder φ N) (Ioi 0) := by
  have hφi : MeasureTheory.LocallyIntegrable φ := hφ.continuous.locallyIntegrable
  have hm : ∀ k : ℕ, MeasureTheory.LocallyIntegrable (fun t => halfLineTaylorCoeff φ k *
      halfLineMonomial k t) := fun k => by
    have h1 : MeasureTheory.LocallyIntegrable (fun t : ℝ => (t : ℂ) ^ k) :=
      (Complex.continuous_ofReal.pow k).locallyIntegrable
    exact (h1.indicator measurableSet_Ioc).smul (halfLineTaylorCoeff φ k)
  exact (hφi.sub (locallyIntegrable_finsetSum _ fun k _ => hm k)).locallyIntegrableOn _

omit hφ in
theorem halfLineRemainder_isBigO_atTop (a : ℝ) :
    halfLineRemainder φ N =O[atTop] (· ^ (-a)) := by
  refine (hφ_top a).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop 1] with t ht
  have : ∀ k, halfLineMonomial k t = 0 := fun k => by
    simp [halfLineMonomial, indicator, not_le.2 ht]
  simp [halfLineRemainder, this]

omit hφ_top in
theorem halfLineRemainder_isBigO_zero :
    halfLineRemainder φ N =O[𝓝[>] 0] (· ^ (-(-(N : ℝ)))) := by
  have ht := (taylor_isLittleO_univ (x₀ := 0) hφ).isBigO.mono (nhdsWithin_le_nhds (s := Ioi 0))
  refine ht.congr' ?_ ?_
  · filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with t htI
    have : ∀ k, halfLineMonomial k t = (t : ℂ) ^ k := fun k => by
      simp [halfLineMonomial, indicator, htI]
    simp only [halfLineRemainder, this, taylorWithinEval_univ_eq]
  · filter_upwards [self_mem_nhdsWithin] with t ht
    rw [neg_neg, sub_zero, Real.rpow_natCast]

/-- **`mellin R_N` is holomorphic on `Re s > −N`**: `R_N = O(x^N)` at `0` and `O(x^{−a})` at
`+∞` for every `a`. -/
theorem differentiableAt_mellin_halfLineRemainder {s : ℂ} (hs : -(N : ℝ) < s.re) :
    DifferentiableAt ℂ (mellin (halfLineRemainder φ N)) s :=
  mellin_differentiableAt_of_isBigO_rpow (a := s.re + 1)
    (locallyIntegrableOn_halfLineRemainder hφ)
    (halfLineRemainder_isBigO_atTop hφ_top _) (lt_add_one _)
    (halfLineRemainder_isBigO_zero hφ) hs

theorem mellinConvergent_halfLineRemainder {s : ℂ} (hs : -(N : ℝ) < s.re) :
    MellinConvergent (halfLineRemainder φ N) s :=
  mellinConvergent_of_isBigO_rpow (a := s.re + 1)
    (locallyIntegrableOn_halfLineRemainder hφ)
    (halfLineRemainder_isBigO_atTop hφ_top _) (lt_add_one _)
    (halfLineRemainder_isBigO_zero hφ) hs

/-- **The continuation agrees with `⟨x₊^{s−1}, φ⟩`** for `Re s > 0`. -/
theorem mellin_eq_halfLinePowerCont {s : ℂ} (hs : 0 < s.re) :
    mellin φ s = halfLinePowerCont φ N s := by
  have hR := mellinConvergent_halfLineRemainder hφ hφ_top
    (s := s) (by have : (0 : ℝ) ≤ N := N.cast_nonneg; linarith)
  have hmono : ∀ k ∈ range (N + 1), HasMellin (fun t => halfLineTaylorCoeff φ k *
      halfLineMonomial k t) s (halfLineTaylorCoeff φ k / (s + k)) := fun k _ =>
    hasMellin_taylorTerm k (by positivity)
  have hsum := hasMellin_finsetSum (range (N + 1)) fun k hk => (hmono k hk).1
  have hadd := hasMellin_add hR hsum.1
  have hfun : (fun t => halfLineRemainder φ N t + ∑ k ∈ range (N + 1),
      halfLineTaylorCoeff φ k * halfLineMonomial k t) = φ := by
    funext t
    simp [halfLineRemainder]
  rw [hfun] at hadd
  rw [hadd.2, hsum.2, halfLinePowerCont]
  congr 1
  exact sum_congr rfl fun k hk => (hmono k hk).2

/-- `∫_0^∞ x^λ φ(x) dx = F_N(λ + 1)` for `Re λ > −1`. -/
theorem integral_cpow_mul_eq_halfLinePowerCont {μ : ℂ} (hμ : -1 < μ.re) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ μ * φ t = halfLinePowerCont φ N (μ + 1) := by
  rw [← mellin_eq_halfLinePowerCont hφ hφ_top (by simp; linarith), mellin]
  simp only [add_sub_cancel_right, smul_eq_mul]

/-- **`F_N` is holomorphic** on `Re s > −N` off the poles `s = 0, −1, …, −N`. -/
theorem differentiableAt_halfLinePowerCont {s : ℂ} (hs : -(N : ℝ) < s.re)
    (hpole : ∀ k ∈ range (N + 1), s + k ≠ 0) :
    DifferentiableAt ℂ (halfLinePowerCont φ N) s := by
  refine (differentiableAt_mellin_halfLineRemainder hφ hφ_top hs).add ?_
  exact DifferentiableAt.fun_sum fun k hk =>
    (differentiableAt_const _).div ((differentiableAt_id).add_const _) (hpole k hk)

/-- **The residues** ([DSS92, III.5.2, p. 349]): for `k < N`, `(s + k) F_N(s) → φ^{(k)}(0)/k!` as
`s → −k`, `s ≠ −k`; in `λ = s − 1`, `Res(x₊^λ, −(k + 1))` applied to `φ` is `φ^{(k)}(0)/k!`, the
value of `(−1)^k δ^{(k)}/k!` on `φ`. -/
theorem tendsto_mul_halfLinePowerCont {k : ℕ} (hk : k < N) :
    Tendsto (fun s : ℂ => (s + k) * halfLinePowerCont φ N s) (𝓝[≠] (-(k : ℂ)))
      (𝓝 (halfLineTaylorCoeff φ k)) := by
  obtain ⟨G, hG⟩ : ∃ G : ℂ → ℂ, G = fun s => (s + k) * mellin (halfLineRemainder φ N) s +
      ∑ l ∈ range (N + 1), (if l = k then halfLineTaylorCoeff φ k
        else halfLineTaylorCoeff φ l * ((s + k) / (s + l))) := ⟨_, rfl⟩
  have hk' : -(N : ℝ) < (-(k : ℂ)).re := by simpa using hk
  have hcont : ContinuousAt G (-(k : ℂ)) := by
    rw [hG]
    refine ((continuousAt_id.add continuousAt_const).mul
      (differentiableAt_mellin_halfLineRemainder hφ hφ_top hk').continuousAt).add ?_
    refine tendsto_finsetSum _ fun l _ => ?_
    split_ifs with hl
    · exact continuousAt_const
    · exact continuousAt_const.mul ((continuousAt_id.add continuousAt_const).div
        (continuousAt_id.add continuousAt_const)
        fun h => hl (by exact_mod_cast (by linear_combination h : (l : ℂ) = k)))
  have hval : G (-(k : ℂ)) = halfLineTaylorCoeff φ k := by
    rw [hG]
    simp [show k < N + 1 by omega]
  have hlim : Tendsto G (𝓝[≠] (-(k : ℂ))) (𝓝 (halfLineTaylorCoeff φ k)) :=
    hval ▸ hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : s + k ≠ 0 := fun h => hs (Set.mem_singleton_iff.2 (by linear_combination h))
  rw [hG]
  dsimp only
  rw [halfLinePowerCont, mul_add, mul_sum]
  congr 1
  refine sum_congr rfl fun l _ => ?_
  split_ifs with hl
  · subst hl
    field_simp
  · ring

omit hφ in
/-- **The continuations agree**: for `N ≤ N'`, `F_N = F_{N'}` on `Re s > −N`. -/
theorem halfLinePowerCont_eq_of_le {N' : ℕ} (hφ' : ContDiff ℝ N' φ) (hNN : N ≤ N') {s : ℂ}
    (hs : -(N : ℝ) < s.re) :
    halfLinePowerCont φ N s = halfLinePowerCont φ N' s := by
  have hs' : -(N' : ℝ) < s.re := lt_of_le_of_lt (neg_le_neg (by exact_mod_cast hNN)) hs
  have hR' := mellinConvergent_halfLineRemainder hφ' hφ_top hs'
  have hmono : ∀ k ∈ Finset.Ico (N + 1) (N' + 1), HasMellin (fun t => halfLineTaylorCoeff φ k *
      halfLineMonomial k t) s (halfLineTaylorCoeff φ k / (s + k)) := fun k hk =>
    hasMellin_taylorTerm k (by
      have hkN : (N : ℝ) + 1 ≤ k := by exact_mod_cast (Finset.mem_Ico.1 hk).1
      linarith)
  have hsum := hasMellin_finsetSum (Finset.Ico (N + 1) (N' + 1)) fun k hk => (hmono k hk).1
  have hadd := hasMellin_add hR' hsum.1
  have hsplit : range (N' + 1) = range (N + 1) ∪ Finset.Ico (N + 1) (N' + 1) := by
    rw [range_eq_Ico, range_eq_Ico, Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _) (by omega)]
  have hdisj : Disjoint (range (N + 1)) (Finset.Ico (N + 1) (N' + 1)) := by
    rw [range_eq_Ico]
    exact Finset.Ico_disjoint_Ico_consecutive _ _ _
  have hfun : (fun t => halfLineRemainder φ N' t + ∑ k ∈ Finset.Ico (N + 1) (N' + 1),
      halfLineTaylorCoeff φ k * halfLineMonomial k t) = halfLineRemainder φ N := by
    funext t
    simp only [halfLineRemainder, hsplit, sum_union hdisj]
    ring
  rw [hfun] at hadd
  rw [halfLinePowerCont, halfLinePowerCont, hadd.2, hsum.2, hsplit, sum_union hdisj]
  rw [sum_congr rfl fun k hk => (hmono k hk).2]
  ring

open scoped ContDiff in
omit hφ hφ_top in
/-- The iterated derivatives of `r ↦ (g r : ℂ)` are those of `g`, for `g` smooth. -/
theorem iteratedDeriv_ofReal_comp {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun r => (g r : ℂ)) x = ((iteratedDeriv k g x : ℝ) : ℂ) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, funext ih, iteratedDeriv_succ]
    exact ((hg.differentiable_iteratedDeriv k (by exact_mod_cast WithTop.coe_lt_top _)) x
      ).hasDerivAt.ofReal_comp.deriv

end ClassicalAnalysis
