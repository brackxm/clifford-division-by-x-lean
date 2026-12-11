/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Algebra.FiniteSums
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity

/-!
# The radial Hermite and Gegenbauer polynomials and their coefficients

The real polynomials behind the Clifford–Hermite and Clifford–Gegenbauer polynomials of
[DSS92, III.1]: by the dimension shifts `H_s(M) = h(x) M` and `C^α_s(M) = g_α(x) M` for a homogeneous
monogenic `M` of degree `k` in `ℝⁿ` (`CliffordAnalysis/Polynomial/CliffordHermite.lean`,
`CliffordAnalysis/Polynomial/CliffordGegenbauer.lean`), both are real polynomials in `N = n + 2k`:

* `hermiteFactor`, `hermiteCoeff` — `a_l = 2l + 2k + n` and the coefficient
  `c_k(p, i) = C(p, i) ∏_{i ≤ l < p} a_l` of `x^{2i}` in `H_{2p}`, their recurrences and Pochhammer
  form; `hermiteRadial N s` — **the radial Hermite polynomial** `h`;
* `gegenbauerRise` — `ρ(y, j) = ∏_{l<j} (y + 2l) = 2^j (y/2)_j`; `gegenbauerEvenCoeff`,
  `gegenbauerOddCoeff` — the coefficients `e_{α,N}(p, i)`, `o_{α,N}(p, i)`, their recurrences and
  Pochhammer forms, and the printed recurrences of [DSS92] they refute; `gegenbauerRadial α N s` —
  **the radial Gegenbauer polynomial** `g_α`.

Clifford-free (D26): moved here from the two Clifford modules on 2026-12-02. See the reference key
in `references.md`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

open Finset

namespace ClassicalAnalysis

variable {n : ℕ}

/-! ### The radial Hermite polynomial -/

/-- `a_l = 2l + 2k + n`, the odd position-power constant `D(x^{2l+1} M) = −a_l x^{2l} M`. -/
def hermiteFactor (n k l : ℕ) : ℝ := ((2 * l + 2 * k + n : ℕ) : ℝ)

/-- The coefficient of `x^{2i}` in `H_{2p}` on a monogenic of degree `k`:
`C(p, i) ∏_{i ≤ l < p} (2l + 2k + n)`. -/
def hermiteCoeff (n k p i : ℕ) : ℝ :=
  (p.choose i : ℝ) * ∏ l ∈ Ico i p, hermiteFactor n k l

/-- `a_l(k + 1) = a_{l+1}(k)`. -/
theorem hermiteFactor_succ (n k l : ℕ) : hermiteFactor n (k + 1) l = hermiteFactor n k (l + 1) := by
  simp only [hermiteFactor]; congr 1; ring

/-- Shifting `k` by one shifts the product window by one. -/
theorem prod_hermiteFactor_succ (n k i p : ℕ) :
    ∏ l ∈ Ico i p, hermiteFactor n (k + 1) l = ∏ l ∈ Ico (i + 1) (p + 1), hermiteFactor n k l := by
  simp only [hermiteFactor_succ]
  exact prod_Ico_add' (fun l => hermiteFactor n k l) i p 1

/-- **The leading coefficient is `1`.** -/
theorem hermiteCoeff_self (n k p : ℕ) : hermiteCoeff n k p p = 1 := by
  simp [hermiteCoeff]

/-- Coefficients past the degree vanish. -/
theorem hermiteCoeff_of_lt {n k p i : ℕ} (h : p < i) : hermiteCoeff n k p i = 0 := by
  simp [hermiteCoeff, Nat.choose_eq_zero_of_lt h]

/-- Even to odd: `c_{k+1}(p, i) = c_k(p, i) + (2i + 2) c_k(p, i + 1)`. -/
theorem hermiteCoeff_succ_k (n k p i : ℕ) :
    hermiteCoeff n (k + 1) p i =
      hermiteCoeff n k p i + (2 * i + 2) * hermiteCoeff n k p (i + 1) := by
  rcases lt_trichotomy i p with h | rfl | h
  · simp only [hermiteCoeff, prod_hermiteFactor_succ]
    rw [prod_Ico_succ_top (by omega : i + 1 ≤ p), prod_eq_prod_Ico_succ_bot h]
    have hc : ((p.choose (i + 1) : ℕ) : ℝ) * (i + 1) = (p.choose i : ℝ) * ((p - i : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq p i
    have hpi : ((p - i : ℕ) : ℝ) = p - i := by rw [Nat.cast_sub h.le]
    rw [hpi] at hc
    simp only [hermiteFactor]
    push_cast
    linear_combination (-2 * ∏ l ∈ Ico (i + 1) p, (2 * (l : ℝ) + 2 * k + n)) * hc
  · rw [hermiteCoeff_self, hermiteCoeff_self, hermiteCoeff_of_lt (Nat.lt_succ_self i)]
    ring
  · rw [hermiteCoeff_of_lt h, hermiteCoeff_of_lt h, hermiteCoeff_of_lt (by omega)]
    ring

/-- Odd to even, the constant term: `c_k(p + 1, 0) = a_0 c_{k+1}(p, 0)`. -/
theorem hermiteCoeff_succ_zero (n k p : ℕ) :
    hermiteCoeff n k (p + 1) 0 = hermiteFactor n k 0 * hermiteCoeff n (k + 1) p 0 := by
  simp only [hermiteCoeff, Nat.choose_zero_right, Nat.cast_one, one_mul, prod_hermiteFactor_succ]
  exact prod_eq_prod_Ico_succ_bot (Nat.succ_pos p) _

/-- Odd to even: `c_k(p + 1, i + 1) = c_{k+1}(p, i) + a_{i+1} c_{k+1}(p, i + 1)`. -/
theorem hermiteCoeff_succ_succ (n k p i : ℕ) :
    hermiteCoeff n k (p + 1) (i + 1) =
      hermiteCoeff n (k + 1) p i +
        hermiteFactor n k (i + 1) * hermiteCoeff n (k + 1) p (i + 1) := by
  rcases lt_trichotomy i p with h | rfl | h
  · simp only [hermiteCoeff, prod_hermiteFactor_succ]
    rw [prod_eq_prod_Ico_succ_bot (by omega : i + 1 < p + 1), Nat.choose_succ_succ']
    push_cast
    ring
  · rw [hermiteCoeff_self, hermiteCoeff_self, hermiteCoeff_of_lt (Nat.lt_succ_self i)]
    ring
  · rw [hermiteCoeff_of_lt (by omega : p + 1 < i + 1), hermiteCoeff_of_lt h,
      hermiteCoeff_of_lt (by omega : p < i + 1)]
    ring

/-- The odd Dirac constant: `c_{k+1}(p, i) a_i = a_p c_k(p, i)`. -/
theorem hermiteCoeff_succ_k_mul_hermiteFactor (n k p i : ℕ) :
    hermiteCoeff n (k + 1) p i * hermiteFactor n k i =
      hermiteFactor n k p * hermiteCoeff n k p i := by
  rcases le_or_gt i p with h | h
  · simp only [hermiteCoeff, prod_hermiteFactor_succ]
    have h1 : ∏ l ∈ Ico i (p + 1), hermiteFactor n k l =
        hermiteFactor n k i * ∏ l ∈ Ico (i + 1) (p + 1), hermiteFactor n k l :=
      prod_eq_prod_Ico_succ_bot (by omega) _
    have h2 : ∏ l ∈ Ico i (p + 1), hermiteFactor n k l =
        (∏ l ∈ Ico i p, hermiteFactor n k l) * hermiteFactor n k p :=
      prod_Ico_succ_top h _
    linear_combination (p.choose i : ℝ) * (h2 - h1)
  · rw [hermiteCoeff_of_lt h, hermiteCoeff_of_lt h]
    ring

/-- The even Dirac constant: `c_k(p + 1, i + 1) (2i + 2) = (2p + 2) c_{k+1}(p, i)`. -/
theorem hermiteCoeff_succ_succ_mul (n k p i : ℕ) :
    hermiteCoeff n k (p + 1) (i + 1) * (2 * i + 2) = (2 * p + 2) * hermiteCoeff n (k + 1) p i := by
  simp only [hermiteCoeff, prod_hermiteFactor_succ]
  have hc : ((p + 1 : ℕ) : ℝ) * (p.choose i : ℝ) =
      ((p + 1).choose (i + 1) : ℝ) * ((i + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq p i
  push_cast at hc
  linear_combination (-2 * ∏ l ∈ Ico (i + 1) (p + 1), hermiteFactor n k l) * hc

/-- **The coefficients as Pochhammer symbols**:
`c_k(p, i) = 2^{p−i} C(p, i) (n/2 + k + i)_{p−i}`.  This is the form in which the coefficients
of `2^p (n/2 + k)_p ₁F₁(−p; n/2 + k; −x²/2)` come out, since
`(b)_p / (b)_i = (b + i)_{p−i}` and `(−p)_i (−1/2)^i 2^p / i! = C(p, i) 2^{p−i}`. -/
theorem hermiteCoeff_eq_ascPochhammer (n k p i : ℕ) :
    hermiteCoeff n k p i =
      2 ^ (p - i) * (p.choose i : ℝ) * (ascPochhammer ℝ (p - i)).eval ((n : ℝ) / 2 + k + i) := by
  rw [hermiteCoeff, ascPochhammer_eval_eq_prod_range, prod_Ico_eq_prod_range]
  have : ∀ j ∈ range (p - i), hermiteFactor n k (i + j) = 2 * ((n : ℝ) / 2 + k + i + j) :=
    fun j _ => by simp only [hermiteFactor]; push_cast; ring
  rw [prod_congr rfl this, prod_mul_distrib, prod_const, card_range]
  ring

/-- A coefficient on a monogenic of degree `k` in `ℝⁿ` is the coefficient on a constant in
`ℝ^{n+2k}`: `c_k(p, i)` depends on `n` and `k` only through `n + 2k`. -/
theorem hermiteCoeff_eq_hermiteCoeff_add (n k p i : ℕ) :
    hermiteCoeff n k p i = hermiteCoeff (n + 2 * k) 0 p i := by
  simp only [hermiteCoeff, hermiteFactor]
  congr 1
  refine Finset.prod_congr rfl fun l _ => ?_
  push_cast
  ring

/-- The odd coefficients: `c_{k+1}` in `ℝⁿ` is `c_1` in `ℝ^{n+2k}`. -/
theorem hermiteCoeff_succ_eq_hermiteCoeff_add (n k p i : ℕ) :
    hermiteCoeff n (k + 1) p i = hermiteCoeff (n + 2 * k) 1 p i := by
  simp only [hermiteCoeff, hermiteFactor]
  congr 1
  refine Finset.prod_congr rfl fun l _ => ?_
  push_cast
  ring

/-- **The radial Hermite polynomial** of `ℝ^N`: the real polynomial `h` with
`H_s(1) = h(x) · 1` in `ℝ^N`, namely `∑_{i ≤ p} c_0(p, i) t^{2i}` for `s = 2p` and
`∑_{i ≤ p} c_1(p, i) t^{2i+1}` for `s = 2p + 1` (the source's `H_{s,N,0}`). -/
def hermiteRadial (N s : ℕ) : Polynomial ℝ :=
  ∑ i ∈ range (s / 2 + 1),
    Polynomial.C (hermiteCoeff N (s % 2) (s / 2) i) * Polynomial.X ^ (2 * i + s % 2)


/-! ### The radial Gegenbauer polynomial -/

/-- The rising product with step two, `ρ(y, j) = ∏_{l < j} (y + 2l) = 2^j (y/2)_j`. -/
def gegenbauerRise (y : ℝ) (j : ℕ) : ℝ := ∏ l ∈ range j, (y + 2 * l)

@[simp]
theorem gegenbauerRise_zero (y : ℝ) : gegenbauerRise y 0 = 1 := by simp [gegenbauerRise]

/-- `ρ(y, j + 1) = ρ(y, j) (y + 2j)`. -/
theorem gegenbauerRise_succ (y : ℝ) (j : ℕ) :
    gegenbauerRise y (j + 1) = gegenbauerRise y j * (y + 2 * j) := by
  rw [gegenbauerRise, prod_range_succ]; rfl

/-- `ρ(y, j + 1) = y ρ(y + 2, j)`. -/
theorem gegenbauerRise_succ_left (y : ℝ) (j : ℕ) :
    gegenbauerRise y (j + 1) = y * gegenbauerRise (y + 2) j := by
  rw [gegenbauerRise, prod_range_succ', gegenbauerRise]
  simp only [CharP.cast_eq_zero, mul_zero, add_zero]
  rw [mul_comm]
  congr 1
  refine prod_congr rfl fun l _ => ?_
  push_cast; ring

/-- The rise is `2^j` times the Pochhammer symbol `(y/2)_j`. -/
theorem gegenbauerRise_eq_ascPochhammer (y : ℝ) (j : ℕ) :
    gegenbauerRise y j = 2 ^ j * (ascPochhammer ℝ j).eval (y / 2) := by
  rw [gegenbauerRise, ascPochhammer_eval_eq_prod_range, ← card_range j,
    ← prod_const,
    card_range, ← prod_mul_distrib]
  refine prod_congr rfl fun l _ => ?_
  ring

/-- The coefficient of `x^{2i}` in `C^α_{2p}` on a monogenic of degree `k` in `ℝⁿ`, as a function
of `N = n + 2k`: `ρ(2α + 2p + 2, p) c_N(p, i) ρ(2α + 2p + N, i)`. -/
def gegenbauerEvenCoeff (α : ℝ) (N p i : ℕ) : ℝ :=
  gegenbauerRise (2 * α + 2 * p + 2) p * hermiteCoeff N 0 p i *
    gegenbauerRise (2 * α + 2 * p + N) i

/-- The coefficient of `x^{2i+1}` in `C^α_{2p+1}`, as a function of `N = n + 2k`:
`−ρ(2α + 2p + 2, p + 1) c_{N+2}(p, i) ρ(2α + 2p + N + 2, i)`. -/
def gegenbauerOddCoeff (α : ℝ) (N p i : ℕ) : ℝ :=
  -(gegenbauerRise (2 * α + 2 * p + 2) (p + 1) * hermiteCoeff N 1 p i *
    gegenbauerRise (2 * α + 2 * p + N + 2) i)

/-- `(p − i) c_k(p, i) = (i + 1) a_i c_k(p, i + 1)`, `a_i = 2i + 2k + n`. -/
theorem hermiteCoeff_mul_sub (n k p i : ℕ) :
    hermiteCoeff n k p i * ((p : ℝ) - i) =
      ((i : ℝ) + 1) * hermiteFactor n k i * hermiteCoeff n k p (i + 1) := by
  rcases lt_trichotomy i p with h | rfl | h
  · simp only [hermiteCoeff]
    rw [prod_eq_prod_Ico_succ_bot h]
    have hc : ((p.choose (i + 1) : ℕ) : ℝ) * (i + 1) = (p.choose i : ℝ) * ((p - i : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq p i
    rw [Nat.cast_sub h.le] at hc
    linear_combination (-(hermiteFactor n k i * ∏ l ∈ Ico (i + 1) p, hermiteFactor n k l)) * hc
  · rw [hermiteCoeff_of_lt (Nat.lt_succ_self i)]
    ring
  · rw [hermiteCoeff_of_lt h, hermiteCoeff_of_lt (by omega)]
    ring

/-- `a_i` in `ℝ^N` at `k = 0` is `N + 2i`. -/
theorem hermiteFactor_zero_eq (N i : ℕ) : hermiteFactor N 0 i = (N : ℝ) + 2 * i := by
  simp only [hermiteFactor]; push_cast; ring

/-- `a_i` in `ℝ^N` at `k = 1` is `N + 2i + 2`. -/
theorem hermiteFactor_one_eq (N i : ℕ) : hermiteFactor N 1 i = (N : ℝ) + 2 * i + 2 := by
  simp only [hermiteFactor]; push_cast; ring

/-- Even to odd: `o_α(p, i) = −(2α + 2 + 2i) e_{α+1}(p, i) − (2i + 2) e_{α+1}(p, i + 1)`. -/
theorem gegenbauerOddCoeff_eq (α : ℝ) (N p i : ℕ) :
    gegenbauerOddCoeff α N p i =
      -(2 * α + 2 + 2 * i) * gegenbauerEvenCoeff (α + 1) N p i -
        (2 * i + 2) * gegenbauerEvenCoeff (α + 1) N p (i + 1) := by
  simp only [gegenbauerOddCoeff, gegenbauerEvenCoeff]
  have e1 : gegenbauerRise (2 * α + 2 * p + 2) (p + 1) =
      (2 * α + 2 * p + 2) * gegenbauerRise (2 * (α + 1) + 2 * p + 2) p := by
    rw [gegenbauerRise_succ_left]; congr 2; ring
  have e2 : gegenbauerRise (2 * (α + 1) + 2 * p + N) (i + 1) =
      gegenbauerRise (2 * α + 2 * p + N + 2) i * (2 * α + 2 * p + N + 2 + 2 * i) := by
    rw [gegenbauerRise_succ]; congr 2 <;> ring
  have e3 : gegenbauerRise (2 * (α + 1) + 2 * p + N) i =
      gegenbauerRise (2 * α + 2 * p + N + 2) i := by congr 1; ring
  rw [e1, e2, e3, hermiteCoeff_succ_k]
  have hL := hermiteCoeff_mul_sub N 0 p i
  rw [hermiteFactor_zero_eq] at hL
  linear_combination (-2 * gegenbauerRise (2 * (α + 1) + 2 * p + 2) p *
    gegenbauerRise (2 * α + 2 * p + N + 2) i) * hL

/-- Odd to even, the constant term: `e_α(p + 1, 0) = −N o_{α+1}(p, 0)`. -/
theorem gegenbauerEvenCoeff_succ_zero (α : ℝ) (N p : ℕ) :
    gegenbauerEvenCoeff α N (p + 1) 0 = -(N : ℝ) * gegenbauerOddCoeff (α + 1) N p 0 := by
  simp only [gegenbauerOddCoeff, gegenbauerEvenCoeff, gegenbauerRise_zero, mul_one,
    hermiteCoeff_succ_zero, hermiteFactor_zero_eq]
  have e : gegenbauerRise (2 * α + 2 * ((p + 1 : ℕ) : ℝ) + 2) (p + 1) =
      gegenbauerRise (2 * (α + 1) + 2 * p + 2) (p + 1) := by congr 1; push_cast; ring
  rw [e]
  ring

/-- Odd to even: `e_α(p + 1, i + 1) =
−(2α + 2i + 2 + N) o_{α+1}(p, i) − (2i + 2 + N) o_{α+1}(p, i + 1)`. -/
theorem gegenbauerEvenCoeff_succ_succ (α : ℝ) (N p i : ℕ) :
    gegenbauerEvenCoeff α N (p + 1) (i + 1) =
      -(2 * α + 2 * i + 2 + N) * gegenbauerOddCoeff (α + 1) N p i -
        (2 * i + 2 + N) * gegenbauerOddCoeff (α + 1) N p (i + 1) := by
  simp only [gegenbauerOddCoeff, gegenbauerEvenCoeff]
  have e1 : gegenbauerRise (2 * α + 2 * ((p + 1 : ℕ) : ℝ) + 2) (p + 1) =
      gegenbauerRise (2 * (α + 1) + 2 * p + 2) (p + 1) := by congr 1; push_cast; ring
  have e2 : gegenbauerRise (2 * α + 2 * ((p + 1 : ℕ) : ℝ) + N) (i + 1) =
      (2 * α + 2 * p + 2 + N) * gegenbauerRise (2 * (α + 1) + 2 * p + N + 2) i := by
    rw [gegenbauerRise_succ_left]; congr 1
    · push_cast; ring
    · congr 1; push_cast; ring
  have e3 : gegenbauerRise (2 * (α + 1) + 2 * p + N + 2) (i + 1) =
      gegenbauerRise (2 * (α + 1) + 2 * p + N + 2) i * (2 * α + 2 * p + N + 4 + 2 * i) := by
    rw [gegenbauerRise_succ]; congr 1; ring
  rw [e1, e2, e3, hermiteCoeff_succ_succ, hermiteFactor_zero_eq, zero_add]
  have hL := hermiteCoeff_mul_sub N 1 p i
  rw [hermiteFactor_one_eq] at hL
  push_cast
  linear_combination (2 * gegenbauerRise (2 * (α + 1) + 2 * p + 2) (p + 1) *
    gegenbauerRise (2 * (α + 1) + 2 * p + N + 2) i) * hL

/-- The leading even coefficient `e_α(p, p) = ρ(2α + 2p + 2, p) ρ(2α + 2p + N, p)`, i.e.
`2^{2p} (α + p + 1)_p (α + p + N/2)_p` ([DSS92, III.1.1.4, (1.15) (i), p. 289]). -/
theorem gegenbauerEvenCoeff_self (α : ℝ) (N p : ℕ) :
    gegenbauerEvenCoeff α N p p =
      gegenbauerRise (2 * α + 2 * p + 2) p * gegenbauerRise (2 * α + 2 * p + N) p := by
  simp [gegenbauerEvenCoeff, hermiteCoeff_self]

/-- The leading odd coefficient `o_α(p, p) = −ρ(2α + 2p + 2, p + 1) ρ(2α + 2p + N + 2, p)`, i.e.
`−2^{2p+1} (α + p + 1)_{p+1} (α + p + 1 + N/2)_p` ([DSS92, III.1.1.4, (1.15) (ii), p. 289]). -/
theorem gegenbauerOddCoeff_self (α : ℝ) (N p : ℕ) :
    gegenbauerOddCoeff α N p p =
      -(gegenbauerRise (2 * α + 2 * p + 2) (p + 1) * gegenbauerRise (2 * α + 2 * p + N + 2) p) := by
  simp [gegenbauerOddCoeff, hermiteCoeff_self]

theorem gegenbauerEvenCoeff_of_lt {α : ℝ} {N p i : ℕ} (h : p < i) :
    gegenbauerEvenCoeff α N p i = 0 := by
  simp [gegenbauerEvenCoeff, hermiteCoeff_of_lt h]

theorem gegenbauerOddCoeff_of_lt {α : ℝ} {N p i : ℕ} (h : p < i) :
    gegenbauerOddCoeff α N p i = 0 := by
  simp [gegenbauerOddCoeff, hermiteCoeff_of_lt h]

/-- **The recurrence of the leading coefficients**, even to odd:
`o_α(p, p) = −(2(α + 1) + 2p) e_{α+1}(p, p)` — the source's
`a(n + 1, m, α, 0) = −(2(α + 1) + n) a(n, m, α + 1, 0)` for even `n = 2p`
([DSS92, III.1.1.4, p. 288]). -/
theorem gegenbauerOddCoeff_self_eq (α : ℝ) (N p : ℕ) :
    gegenbauerOddCoeff α N p p = -(2 * (α + 1) + 2 * p) * gegenbauerEvenCoeff (α + 1) N p p := by
  rw [gegenbauerOddCoeff_eq, gegenbauerEvenCoeff_of_lt (Nat.lt_succ_self p)]
  ring

/-- **The recurrence of the leading coefficients**, odd to even:
`e_α(p + 1, p + 1) = −(2(α + 1) + (2p + 1) + N − 1) o_{α+1}(p, p)` — for odd `n = 2p + 1` the
recurrence is `a(n + 1, m, α, 0) = −(2(α + 1) + (n + m − 1)) a(n, m, α + 1, 0)`, `m = N`. -/
theorem gegenbauerEvenCoeff_succ_self (α : ℝ) (N p : ℕ) :
    gegenbauerEvenCoeff α N (p + 1) (p + 1) =
      -(2 * (α + 1) + ((2 * p + 1 : ℕ) + N - 1)) * gegenbauerOddCoeff (α + 1) N p p := by
  rw [gegenbauerEvenCoeff_succ_succ, gegenbauerOddCoeff_of_lt (Nat.lt_succ_self p)]
  push_cast
  ring

/-- **The misprint in [DSS92, III.1.1.4, p. 288]**: the recurrence for odd `n` is printed with
`(n − m − 1)` for `(n + m − 1)`.  At `n = 1` the printed form would give
`a(2, m, α, 0) = −(2(α + 1) − m) a(1, m, α + 1, 0)`, which is not the leading coefficient of `C^α_2`
for `α > −1` and `m > 0` (the source's own `2(α + 2)(2α + 2 + m)` on p. 290 is the true one). -/
theorem gegenbauerEvenCoeff_one_one_ne_printedRecurrence {α : ℝ} (hα : -1 < α) {N : ℕ}
    (hN : 0 < N) :
    gegenbauerEvenCoeff α N 1 1 ≠
      -(2 * (α + 1) + ((1 : ℕ) - (N : ℝ) - 1)) * gegenbauerOddCoeff (α + 1) N 0 0 := by
  have ho : gegenbauerOddCoeff (α + 1) N 0 0 = -(2 * α + 4) := by
    simp [gegenbauerOddCoeff, gegenbauerRise, hermiteCoeff]
    ring
  rw [gegenbauerEvenCoeff_succ_self, ho]
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  intro h
  push_cast at h
  nlinarith

/-- **The even coefficients as Pochhammer symbols**:
`e_{α,N}(p, i) = 2^{2p} (α + p + 1)_p C(p, i) (N/2 + i)_{p−i} (α + p + N/2)_i`, the coefficient of
`x^{2i}` in `2^{2p} (α + p + 1)_p (N/2)_p ₂F₁(−p, p + α + N/2; N/2; −x²)`. -/
theorem gegenbauerEvenCoeff_eq_ascPochhammer (α : ℝ) (N p i : ℕ) :
    gegenbauerEvenCoeff α N p i =
      2 ^ (2 * p) * (ascPochhammer ℝ p).eval (α + p + 1) * (p.choose i : ℝ) *
        (ascPochhammer ℝ (p - i)).eval ((N : ℝ) / 2 + i) *
          (ascPochhammer ℝ i).eval (α + p + (N : ℝ) / 2) := by
  rcases le_or_gt i p with h | h
  · rw [gegenbauerEvenCoeff, hermiteCoeff_eq_ascPochhammer, gegenbauerRise_eq_ascPochhammer,
      gegenbauerRise_eq_ascPochhammer]
    have h2 : (2 : ℝ) ^ (2 * p) = 2 ^ p * 2 ^ (p - i) * 2 ^ i := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    rw [h2]
    have a1 : (2 * α + 2 * p + 2) / 2 = α + p + 1 := by ring
    have a2 : (2 * α + 2 * p + N) / 2 = α + p + (N : ℝ) / 2 := by ring
    have a3 : ((N : ℝ) / 2 + (0 : ℕ) + i) = (N : ℝ) / 2 + i := by simp
    rw [a1, a2, a3]
    ring
  · rw [gegenbauerEvenCoeff_of_lt h, Nat.choose_eq_zero_of_lt h]
    simp

/-- **The odd coefficients as Pochhammer symbols**: `o_{α,N}(p, i) =
−2^{2p+1} (α + p + 1)_{p+1} C(p, i) (N/2 + 1 + i)_{p−i} (α + p + 1 + N/2)_i`, the coefficient of
`x^{2i+1}` in `−2^{2p+1} (α + p + 1)_{p+1} (N/2 + 1)_p x ₂F₁(−p, p + α + 1 + N/2; N/2 + 1; −x²)`. -/
theorem gegenbauerOddCoeff_eq_ascPochhammer (α : ℝ) (N p i : ℕ) :
    gegenbauerOddCoeff α N p i =
      -(2 ^ (2 * p + 1) * (ascPochhammer ℝ (p + 1)).eval (α + p + 1) * (p.choose i : ℝ) *
        (ascPochhammer ℝ (p - i)).eval ((N : ℝ) / 2 + 1 + i) *
          (ascPochhammer ℝ i).eval (α + p + 1 + (N : ℝ) / 2)) := by
  rcases le_or_gt i p with h | h
  · rw [gegenbauerOddCoeff, hermiteCoeff_eq_ascPochhammer, gegenbauerRise_eq_ascPochhammer,
      gegenbauerRise_eq_ascPochhammer]
    have h2 : (2 : ℝ) ^ (2 * p + 1) = 2 ^ (p + 1) * 2 ^ (p - i) * 2 ^ i := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    rw [h2]
    have a1 : (2 * α + 2 * p + 2) / 2 = α + p + 1 := by ring
    have a2 : (2 * α + 2 * p + N + 2) / 2 = α + p + 1 + (N : ℝ) / 2 := by ring
    have a3 : ((N : ℝ) / 2 + (1 : ℕ) + i) = (N : ℝ) / 2 + 1 + i := by simp
    rw [a1, a2, a3]
    ring
  · rw [gegenbauerOddCoeff_of_lt h, Nat.choose_eq_zero_of_lt h]
    simp

variable (n) in
/-- The constant `K_α(t)` of `∂ C^α_t(M) = K_α(t) C^{α+1}_{t−1}(M)`, for `M` of degree `k`:
`t (2α + t + 2k + n)` for even `t`, `(2α + t + 1)(t + 2k + n − 1)` for odd `t`
([DSS92, III.1.1.4, (1.22), p. 294], with `m = n`). -/
def gegenbauerDiracConstant (α : ℝ) (k t : ℕ) : ℝ :=
  if Even t then t * (2 * α + t + 2 * k + n) else (2 * α + t + 1) * (t + 2 * k + n - 1)

/-- **The radial Gegenbauer polynomial** of `ℝ^N`: the real polynomial `g` with
`C^α_s(1) = g(x) · 1` in `ℝ^N`, namely `∑_{i ≤ p} e_{α,N}(p, i) t^{2i}` for `s = 2p` and
`∑_{i ≤ p} o_{α,N}(p, i) t^{2i+1}` for `s = 2p + 1` (the source's `C^α_{s,N,0}`). -/
def gegenbauerRadial (α : ℝ) (N s : ℕ) : Polynomial ℝ :=
  ∑ i ∈ range (s / 2 + 1),
    Polynomial.C (if s % 2 = 0 then gegenbauerEvenCoeff α N (s / 2) i
      else gegenbauerOddCoeff α N (s / 2) i) * Polynomial.X ^ (2 * i + s % 2)

/-- **The sign in [DSS92, III.1.1.4, Theorem 5 (i), p. 294]** is wrong.  Theorem 5 (i) states
`C^α_{2p,m,0} = 2^{2p} (α + p + 1)_p (−1)^p p! P^{(m/2−1, α)}_p(1 + 2x²)`, i.e. `(−1)^p` times the
closed form `e_{α,m}` (`gegenbauerEvenCoeff_eq_ascPochhammer` and [DLMF, (18.5.7)]); at `p = 1` its
constant term is `−2(α + 2) m`, while the definition gives `+2(α + 2) m`
(`cliffordGegenbauer_two`, and the source's own p. 290).  For `α > −1` and `m > 0` the two differ. -/
theorem gegenbauerEvenCoeff_one_zero_ne_printed {α : ℝ} (hα : -1 < α) {m : ℕ} (hm : 0 < m) :
    (-1 : ℝ) ^ 1 * gegenbauerEvenCoeff α m 1 0 ≠ gegenbauerEvenCoeff α m 1 0 := by
  have h : gegenbauerEvenCoeff α m 1 0 = 2 * (α + 2) * m := by
    rw [gegenbauerEvenCoeff, hermiteCoeff, show Ico 0 1 = {0} by rfl, prod_singleton,
      hermiteFactor]
    simp only [gegenbauerRise, range_one, prod_singleton, range_zero, prod_empty,
      Nat.choose_zero_right]
    push_cast
    ring
  rw [h]
  have : (0 : ℝ) < 2 * (α + 2) * m := by
    have : (0 : ℝ) < m := by exact_mod_cast hm
    have : (0 : ℝ) < α + 2 := by linarith
    positivity
  intro h'
  linarith


end ClassicalAnalysis
