/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import ClassicalAnalysis.Algebra.FiniteSums

/-!
# The rising factorial `(z)_p` of a complex number and the Gamma function

The rising factorial `(z)_p = z(z + 1)⋯(z + p − 1)` is mathlib's `ascPochhammer` evaluated at `z`;
`pochC z p` is that value for complex `z`, the form in which it enters the Fourier spectra of the
normalized radial distributions (`ClassicalAnalysis/Fourier/SolidHarmonicFourier.lean`,
`ClassicalAnalysis/NormalizedRadial/Convolution.lean`):

* `pochC_eq_prod_range` — the bridge to the products, through
  `ascPochhammer_eval_eq_prod_range` (`ClassicalAnalysis/Algebra/FiniteSums.lean`); `pochC_succ`, `pochC_succ'`;
* `prod_range_sub_natCast_eq` — `∏_{j<k} (z − j) = (−1)ᵏ (−z)_k`, the falling factorial;
* `analyticAt_complexGamma` — `Γ` is analytic off its poles;
* `pochC_mul_inv_Gamma` — `(z)_p/Γ(z + p) = 1/Γ(z)` for every complex `z`;
  `pochC_eq_Gamma_mul_inv` — `(z)_p = Γ(z + p)/Γ(z)` when `z + p` is not a pole;
  `Gamma_mul_prod_range`, `pochC_ofReal_eq_Gamma_div` — the real form, `z > 0`;
* `pochC_neg_sub`, `pochC_neg_natCast_self`, `pochC_neg_natCast_eq_zero` — `(−p − l)_p`, `(−k)_k`
  and the zeros `(−l)_p = 0`, `l < p`; `pochC_ne_zero_of_re_pos`, `pochC_ne_zero_of_ne`,
  `eventually_pochC_ne`, `differentiable_pochC_comp`;
* `evenDescProd`, `shiftDescProd` — the products `(2l)(2l − 2)⋯(2l − 2k + 2)` and
  `c(c − 2)⋯(c − 2k + 2)`, with `evenDescProd_self` (`2ˡl!`) and `shiftDescProd_eq_Gamma`
  (`2ˡΓ(m/2 + l)/Γ(m/2)` at `c = m + 2l − 2`); `prod_odd_eq_Gamma` —
  `(m + 1)(m + 3)⋯(m + 2k − 1) = 2ᵏΓ((m + 1)/2 + k)/Γ((m + 1)/2)`.

Clifford-free.
-/

@[expose] public section

noncomputable section

open Polynomial Finset Filter Topology

namespace ClassicalAnalysis

/-- `1/Γ(z + 1) · z = 1/Γ(z)` for every complex `z` (both sides vanish at the poles). -/
theorem inv_Gamma_add_one_mul (z : ℂ) : (Complex.Gamma (z + 1))⁻¹ * z = (Complex.Gamma z)⁻¹ := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [Complex.Gamma_zero]
  · rw [Complex.Gamma_add_one z hz, mul_inv, mul_comm z⁻¹, mul_assoc, inv_mul_cancel₀ hz, mul_one]

/-- `Γ` is holomorphic off its poles: `Γ = 1/(1/Γ)` with `1/Γ` entire. -/
theorem analyticAt_complexGamma {s : ℂ} (hs : ∀ m : ℕ, s ≠ -m) :
    AnalyticAt ℂ Complex.Gamma s := by
  have h : AnalyticAt ℂ (fun s : ℂ => ((Complex.Gamma s)⁻¹)⁻¹) s :=
    (Complex.differentiable_one_div_Gamma.analyticAt s).inv
      (inv_ne_zero (Complex.Gamma_ne_zero hs))
  simpa only [inv_inv] using h

/-- `Γ(z) ∏_{i<n} (z + i) = Γ(z + n)` for `z > 0`. -/
theorem Gamma_mul_prod_range {z : ℝ} (hz : 0 < z) (n : ℕ) :
    Real.Gamma z * ∏ i ∈ range n, (z + i) = Real.Gamma (z + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, ← mul_assoc, ih, Nat.cast_succ, ← add_assoc,
      Real.Gamma_add_one (by positivity), mul_comm]

/-- **The rising factorial** `(z)_p = z(z + 1)⋯(z + p − 1)` of a complex number, mathlib's
`ascPochhammer` at `z`. -/
def pochC (z : ℂ) (p : ℕ) : ℂ := (ascPochhammer ℂ p).eval z

theorem pochC_eq_prod_range (z : ℂ) (p : ℕ) : pochC z p = ∏ j ∈ range p, (z + j) :=
  ascPochhammer_eval_eq_prod_range p z

@[simp] theorem pochC_zero (z : ℂ) : pochC z 0 = 1 := by simp [pochC]

@[simp] theorem pochC_one (z : ℂ) : pochC z 1 = z := by simp [pochC]

theorem pochC_succ (z : ℂ) (p : ℕ) : pochC z (p + 1) = pochC z p * (z + p) :=
  ascPochhammer_succ_eval p z

theorem pochC_succ' (z : ℂ) (p : ℕ) : pochC z (p + 1) = z * pochC (z + 1) p := by
  rw [pochC, ascPochhammer_succ_left, eval_mul, eval_X, eval_comp, eval_add, eval_X, eval_one]
  rfl

/-- **The falling factorial**: `∏_{j<k} (z − j) = (−1)ᵏ (−z)_k`. -/
theorem prod_range_sub_natCast_eq (z : ℂ) (k : ℕ) :
    ∏ j ∈ range k, (z - j) = (-1) ^ k * pochC (-z) k := by
  have h := prod_neg (s := range k) fun j : ℕ => -z + j
  rw [card_range] at h
  rw [pochC_eq_prod_range, ← h]
  exact prod_congr rfl fun j _ => by ring

/-- `(z)_p/Γ(z + p) = 1/Γ(z)` for every complex `z`. -/
theorem pochC_mul_inv_Gamma (z : ℂ) (p : ℕ) :
    pochC z p * (Complex.Gamma (z + p))⁻¹ = (Complex.Gamma z)⁻¹ := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [pochC_succ, Nat.cast_succ, ← add_assoc, mul_assoc, mul_comm (z + p),
      inv_Gamma_add_one_mul, ih]

/-- `(z)_k = Γ(z + k)/Γ(z)` when `z + k` is not a pole. -/
theorem pochC_eq_Gamma_mul_inv (z : ℂ) (k : ℕ) (h : ∀ n : ℕ, z + k ≠ -n) :
    pochC z k = Complex.Gamma (z + k) * (Complex.Gamma z)⁻¹ := by
  rw [← pochC_mul_inv_Gamma z k, mul_left_comm,
    mul_inv_cancel₀ (Complex.Gamma_ne_zero h), mul_one]

/-- `(z)_p = Γ(z + p)/Γ(z)` for real `z > 0`. -/
theorem pochC_ofReal_eq_Gamma_div {z : ℝ} (hz : 0 < z) (p : ℕ) :
    pochC (z : ℂ) p = ((Real.Gamma (z + p) / Real.Gamma z : ℝ) : ℂ) := by
  rw [pochC_eq_prod_range, ← Gamma_mul_prod_range hz p,
    mul_div_cancel_left₀ _ (Real.Gamma_pos_of_pos hz).ne']
  push_cast
  rfl

/-- `(−p − l)_p = (−1)ᵖ (p + l)!/l!`. -/
theorem pochC_neg_sub (p l : ℕ) :
    pochC (-(p : ℂ) - l) p = (-1) ^ p * ((p + l).factorial / l.factorial : ℂ) := by
  induction p with
  | zero =>
    have hl : (l.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero l
    simp [hl]
  | succ p ih =>
    rw [pochC_succ', show -((p + 1 : ℕ) : ℂ) - l + 1 = -(p : ℂ) - l by push_cast; ring, ih,
      show p + 1 + l = (p + l) + 1 by ring, Nat.factorial_succ]
    have hl : (l.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero l
    push_cast
    field_simp
    ring

/-- `(−k)_k = (−1)ᵏ k!`. -/
theorem pochC_neg_natCast_self (k : ℕ) : pochC (-(k : ℂ)) k = (-1) ^ k * k.factorial := by
  simpa using pochC_neg_sub k 0

/-- `(−l)_p = 0` for `l < p`. -/
theorem pochC_neg_natCast_eq_zero {l p : ℕ} (h : l < p) : pochC (-(l : ℂ)) p = 0 := by
  rw [pochC_eq_prod_range, prod_eq_zero_iff]
  exact ⟨l, mem_range.2 h, by ring⟩

theorem pochC_ne_zero_of_re_pos {z : ℂ} (hz : 0 < z.re) (q : ℕ) : pochC z q ≠ 0 := by
  rw [pochC_eq_prod_range, prod_ne_zero_iff]
  intro j _ h
  have := congrArg Complex.re h
  simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at this
  have : (0 : ℝ) ≤ j := j.cast_nonneg
  linarith

/-- `(z)_q ≠ 0` when `z ≠ −l` for `l < q`. -/
theorem pochC_ne_zero_of_ne {z : ℂ} {q : ℕ} (h : ∀ l : ℕ, l < q → z ≠ -(l : ℂ)) :
    pochC z q ≠ 0 := by
  rw [pochC_eq_prod_range, prod_ne_zero_iff]
  intro j hj h0
  exact h j (mem_range.1 hj) (by linear_combination h0)

/-- The Pochhammer symbol of an affine function has no zeros near a point but the point itself. -/
theorem eventually_pochC_ne {f : ℂ → ℂ} {c a : ℂ} (hc : c ≠ 0) (hf : ∀ s, f s = c * s + a)
    (p : ℕ) (s₀ : ℂ) : ∀ᶠ s in 𝓝[≠] s₀, pochC (f s) p ≠ 0 := by
  simp only [pochC_eq_prod_range, prod_ne_zero_iff]
  refine (eventually_all_finset _).2 fun j _ => ?_
  have hz : ∀ᶠ s in 𝓝[≠] s₀, s ≠ -(a + j) / c := by
    by_cases hz : -(a + j) / c = s₀
    · rw [hz]; exact self_mem_nhdsWithin
    · exact (eventually_ne_nhds (Ne.symm hz)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hz] with s hs h
  apply hs
  rw [eq_div_iff hc]
  rw [hf] at h
  linear_combination h

theorem differentiable_pochC_comp {f : ℂ → ℂ} (hf : Differentiable ℂ f) (p : ℕ) :
    Differentiable ℂ (fun s => pochC (f s) p) := by
  simp only [pochC_eq_prod_range]
  fun_prop

/-! ## Products in steps of two -/

/-- `(2l)(2l − 2)⋯(2l − 2k + 2)`. -/
def evenDescProd (l k : ℕ) : ℝ := ∏ i ∈ Finset.range k, (2 * (l : ℝ) - 2 * i)

/-- `c(c − 2)⋯(c − 2k + 2)`. -/
def shiftDescProd (c : ℝ) (k : ℕ) : ℝ := ∏ i ∈ Finset.range k, (c - 2 * i)

theorem evenDescProd_succ (l k : ℕ) :
    evenDescProd (l + 1) (k + 1) = 2 * (l + 1 : ℕ) * evenDescProd l k := by
  rw [evenDescProd, Finset.prod_range_succ', evenDescProd, mul_comm]
  congr 1
  · push_cast; ring
  · refine Finset.prod_congr rfl fun i _ => ?_
    push_cast; ring

theorem shiftDescProd_succ (c : ℝ) (k : ℕ) :
    shiftDescProd (c + 2) (k + 1) = (c + 2) * shiftDescProd c k := by
  rw [shiftDescProd, Finset.prod_range_succ', shiftDescProd, mul_comm]
  congr 1
  · push_cast; ring
  · refine Finset.prod_congr rfl fun i _ => ?_
    push_cast; ring

/-- `c(c − 2)⋯` with `c = m + 2l − 2` and `l` factors is `2ˡ Γ(m/2 + l)/Γ(m/2)`. -/
theorem shiftDescProd_eq_Gamma {m : ℕ} (hm : 0 < m) (l : ℕ) :
    shiftDescProd (m + 2 * l - 2) l =
      2 ^ l * Real.Gamma (m / 2 + l) / Real.Gamma (m / 2) := by
  have hG : 0 < Real.Gamma (m / 2) := Real.Gamma_pos_of_pos (by positivity)
  induction l with
  | zero => simp [shiftDescProd, hG.ne']
  | succ l ih =>
    rw [show (m : ℝ) + 2 * ((l + 1 : ℕ) : ℝ) - 2 = (m + 2 * l - 2) + 2 by push_cast; ring,
      shiftDescProd_succ, ih, show (m : ℝ) / 2 + ((l + 1 : ℕ) : ℝ) = (m / 2 + l) + 1 by
        push_cast; ring, Real.Gamma_add_one (by positivity)]
    field_simp
    ring_nf

theorem evenDescProd_self (l : ℕ) : evenDescProd l l = 2 ^ l * l.factorial := by
  induction l with
  | zero => simp [evenDescProd]
  | succ l ih =>
    rw [evenDescProd_succ, ih, Nat.factorial_succ]
    push_cast; ring

/-- `(m + 1)(m + 3)⋯(m + 2k − 1) = 2ᵏΓ((m + 1)/2 + k)/Γ((m + 1)/2)`. -/
theorem prod_odd_eq_Gamma (m k : ℕ) :
    ∏ i ∈ Finset.range k, ((m : ℝ) + 2 * i + 1) =
      2 ^ k * Real.Gamma (((m : ℝ) + 1) / 2 + k) / Real.Gamma (((m : ℝ) + 1) / 2) := by
  have hG : Real.Gamma (((m : ℝ) + 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  induction k with
  | zero => simp [hG]
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, show ((m : ℝ) + 1) / 2 + ((k + 1 : ℕ) : ℝ) =
      (((m : ℝ) + 1) / 2 + k) + 1 by push_cast; ring, Real.Gamma_add_one (by positivity)]
    field_simp
    ring

end ClassicalAnalysis
