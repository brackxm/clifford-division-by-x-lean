/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Functions of one variable with a vanishing derivative of order `k + 1`

Clifford-free, offered to mathlib as it stands (`plan.md` §4, M2): a smooth `g : ℝ → ℝ` with
`g^{(k+1)} ≡ 0` is its Taylor polynomial of degree `k` at `0`
(`eq_sum_iteratedDeriv_of_iteratedDeriv_succ_eq_zero`), by induction on `k`: the difference with
the Taylor polynomial has zero derivative and vanishes at `0`.  The same induction, with mathlib's
fencing inequality in place of constancy, bounds the remainder, `|g(t) − T_m(t)| ≤ B t^{m+1}/(m+1)!`
when `|g^{(m+1)}| ≤ B` on `[0, t]` (`abs_sub_taylorSum_le`); the derivative of the Taylor sum is the
Taylor sum of the derivative (`hasDerivAt_taylorSum`).

See the reference key in `references.md`.
-/

@[expose] public section

open Filter Topology Set
open scoped ContDiff Nat

namespace ClassicalAnalysis

/-- The derivative of the Taylor sum of degree `m + 1` of `g` at `0` is the Taylor sum of degree
`m` of `g'`. -/
theorem hasDerivAt_taylorSum (g : ℝ → ℝ) (m : ℕ) (s : ℝ) :
    HasDerivAt (fun s => ∑ j ∈ Finset.range (m + 2), iteratedDeriv j g 0 * s ^ j / j.factorial)
      (∑ j ∈ Finset.range (m + 1), iteratedDeriv j (deriv g) 0 * s ^ j / j.factorial) s := by
  have hsum : HasDerivAt (fun s => ∑ j ∈ Finset.range (m + 2),
      iteratedDeriv j g 0 * s ^ j / j.factorial)
      (∑ j ∈ Finset.range (m + 2), iteratedDeriv j g 0 * (j * s ^ (j - 1)) / j.factorial) s := by
    apply HasDerivAt.fun_sum
    intro j _
    exact ((hasDerivAt_pow j s).const_mul _).div_const _
  convert hsum using 1
  rw [Finset.sum_range_succ' _ (m + 1)]
  simp only [Nat.cast_zero, zero_mul, mul_zero, zero_div, add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [iteratedDeriv_succ']
  simp only [Nat.add_sub_cancel, Nat.factorial_succ]
  push_cast
  field_simp

/-- A smooth function of one variable whose `(k+1)`-th derivative vanishes is its Taylor
polynomial of degree `k` at `0`. -/
theorem eq_sum_iteratedDeriv_of_iteratedDeriv_succ_eq_zero {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    {k : ℕ} (h0 : ∀ t, iteratedDeriv (k + 1) g t = 0) (t : ℝ) :
    g t = ∑ j ∈ Finset.range (k + 1), iteratedDeriv j g 0 * t ^ j / j.factorial := by
  induction k generalizing g t with
  | zero =>
    have hd : ∀ s, deriv g s = 0 := fun s => by simpa using h0 s
    have := is_const_of_deriv_eq_zero (hg.differentiable (by simp)) hd t 0
    simp [this]
  | succ k ih =>
    have hg' : ContDiff ℝ ∞ (deriv g) := hg.iterate_deriv 1
    have h0' : ∀ s, iteratedDeriv (k + 1) (deriv g) s = 0 := fun s => by
      rw [← iteratedDeriv_succ']; exact h0 s
    -- `p(s) = ∑_{j ≤ k+1} g^{(j)}(0) s^j / j!`
    set p : ℝ → ℝ := fun s => ∑ j ∈ Finset.range (k + 2), iteratedDeriv j g 0 * s ^ j / j.factorial
    have hp : ∀ s, HasDerivAt p (deriv g s) s := fun s => by
      have := hasDerivAt_taylorSum g k s
      rwa [← ih hg' h0' s] at this
    have hdiff : ∀ s, HasDerivAt (fun s => g s - p s) 0 s := fun s => by
      have := ((hg.differentiable (by simp)) s).hasDerivAt.sub (hp s)
      rwa [sub_self] at this
    have hconst := is_const_of_deriv_eq_zero (fun s => (hdiff s).differentiableAt)
      (fun s => (hdiff s).deriv) t 0
    have hp0 : p 0 = g 0 := by
      simp only [p]
      rw [Finset.sum_range_succ']
      simp
    simp only [hp0, sub_self] at hconst
    linarith [hconst]

/-- **The Taylor remainder**: for `g : ℝ → ℝ` whose iterated derivatives are differentiable on
`[0, t]`, with `|g^{(m+1)}| ≤ B` there, `|g(t) − ∑_{j ≤ m} g^{(j)}(0) tʲ/j!| ≤ B t^{m+1}/(m+1)!`. -/
theorem abs_sub_taylorSum_le {g : ℝ → ℝ} {t : ℝ}
    (hg : ∀ j, ∀ s ∈ Icc 0 t, DifferentiableAt ℝ (iteratedDeriv j g) s) (m : ℕ) {B : ℝ}
    (ht : 0 ≤ t) (hB : ∀ s ∈ Icc 0 t, |iteratedDeriv (m + 1) g s| ≤ B) :
    |g t - ∑ j ∈ Finset.range (m + 1), iteratedDeriv j g 0 * t ^ j / j.factorial| ≤
      B * t ^ (m + 1) / (m + 1).factorial := by
  induction m generalizing g t B with
  | zero =>
    have hd : ∀ s ∈ Icc 0 t, DifferentiableAt ℝ g s := fun s hs => by simpa using hg 0 s hs
    have := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (f := fun s => g s - g 0)
      (a := 0) (b := t) (f' := deriv g) (B := fun s => B * s) (B' := fun _ => B)
      (fun s hs => ((hd s hs).continuousAt.sub continuousAt_const).continuousWithinAt)
      (fun s hs => ((hd s (Ico_subset_Icc_self hs)).hasDerivAt.sub_const (g 0)).hasDerivWithinAt)
      (by simp) (by fun_prop)
      (fun s _ => by simpa using ((hasDerivAt_id s).const_mul B).hasDerivWithinAt)
      (fun s hs => by simpa using hB s (Ico_subset_Icc_self hs)) (right_mem_Icc.2 ht)
    simpa [Real.norm_eq_abs] using this
  | succ m ih =>
    have hd : ∀ s ∈ Icc 0 t, DifferentiableAt ℝ g s := fun s hs => by simpa using hg 0 s hs
    have hg' : ∀ j, ∀ s ∈ Icc 0 t, DifferentiableAt ℝ (iteratedDeriv j (deriv g)) s :=
      fun j s hs => by rw [← iteratedDeriv_succ']; exact hg (j + 1) s hs
    set f : ℝ → ℝ := fun s => g s - ∑ j ∈ Finset.range (m + 2),
      iteratedDeriv j g 0 * s ^ j / j.factorial
    set f' : ℝ → ℝ := fun s => deriv g s - ∑ j ∈ Finset.range (m + 1),
      iteratedDeriv j (deriv g) 0 * s ^ j / j.factorial
    have hf : ∀ s ∈ Icc 0 t, HasDerivAt f (f' s) s := fun s hs =>
      (hd s hs).hasDerivAt.sub (hasDerivAt_taylorSum g m s)
    have := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (f := f) (a := 0) (b := t)
      (f' := f') (B := fun s => B * s ^ (m + 2) / (m + 2).factorial)
      (B' := fun s => B * s ^ (m + 1) / (m + 1).factorial)
      (fun s hs => (hf s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hf s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
      (by simp [f, Finset.sum_range_succ']) (by fun_prop)
      (fun s _ => by
        have h := ((hasDerivAt_pow (m + 2) s).const_mul B).div_const ((m + 2).factorial : ℝ)
        convert h.hasDerivWithinAt using 1
        rw [Nat.factorial_succ (m + 1)]
        push_cast
        field_simp
        ring)
      (fun s hs => by
        have hs' : s ∈ Icc 0 t := Ico_subset_Icc_self hs
        have h := ih (t := s) (fun j r hr => hg' j r ⟨hr.1, hr.2.trans hs'.2⟩) hs'.1 (B := B)
          fun r hr => by
          rw [← iteratedDeriv_succ']
          exact hB r ⟨hr.1, hr.2.trans hs'.2⟩
        simpa [Real.norm_eq_abs, f'] using h)
      (right_mem_Icc.2 ht)
    simpa [Real.norm_eq_abs, f] using this

end ClassicalAnalysis
