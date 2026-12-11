/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Polynomial.FischerClassical

/-!
# Uniqueness of the single-index classical Fischer decomposition

The classical single-index Fischer expansion is unique, and so are its monogenic
components.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace CliffordAnalysis

/-! ### Uniqueness of the single-index classical Fischer decomposition -/

/-- Radial powers commute with real scalar multiplication. -/
theorem polynomialRadiusPower_real_smul
    {n : ℕ} (j : ℕ) (c : ℝ) (f : CliffordPolynomial n) :
    polynomialRadiusPower j (c • f) = c • polynomialRadiusPower j f := by
  induction j with
  | zero => rfl
  | succ j ih => exact (congrArg polynomialRadiusSqLinearMap ih).trans (map_smul _ _ _)

/-- `(−1)^j (−1)^j x = x`. -/
private theorem neg_one_pow_smul_neg_one_pow_smul {n : ℕ} (j : ℕ) (x : CliffordPolynomial n) :
    ((-1 : ℝ) ^ j) • ((-1 : ℝ) ^ j) • x = x := by
  rw [smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]

/-- The even position-power formula inverted. -/
private theorem polynomialPositionPower_even_eq_sign_radiusPower
    {n : ℕ} (j : ℕ) (f : CliffordPolynomial n) :
    polynomialPositionPower (2 * j) f =
      ((-1 : ℝ) ^ j) • polynomialRadiusPower j f := by
  rw [polynomialRadiusPower_eq_sign_polynomialPositionPower, neg_one_pow_smul_neg_one_pow_smul]

/-- The odd position-power formula inverted. -/
private theorem polynomialPositionPower_odd_eq_polynomialRadiusPower
    {n : ℕ} (j : ℕ) (f : CliffordPolynomial n) :
    polynomialPositionPower (2 * j + 1) f =
      ((-1 : ℝ) ^ j) •
        polynomialRadiusPower j (polynomialPosition f) := by
  rw [polynomialRadiusPower_polynomialPosition, neg_one_pow_smul_neg_one_pow_smul]

/-- Pair a single-index classical Fischer sum according to parity. -/
private theorem classicalPositionPower_sum_eq_pairs
    {n d : ℕ} (M : ℕ → CliffordPolynomial n) :
    Finset.sum (Finset.range (d + 1))
        (fun s => polynomialPositionPower s (M s)) =
      Finset.sum (Finset.range (d / 2 + 1))
        (fun j =>
          polynomialPositionPower (2 * j) (M (2 * j)) +
            if 2 * j + 1 ≤ d then
              polynomialPositionPower (2 * j + 1) (M (2 * j + 1))
            else 0) := by
  rcases Nat.even_or_odd' d with ⟨q, rfl | rfl⟩
  · rw [sum_range_two_mul_add_one, show 2 * q / 2 + 1 = q + 1 by omega, Finset.sum_range_succ,
      ite_eq_right (by omega), add_zero]
    exact congrArg (· + _) (Finset.sum_congr rfl fun j hj => by
      rw [ite_eq_left (by have := Finset.mem_range.mp hj; omega)])
  · rw [show 2 * q + 1 + 1 = 2 * (q + 1) by ring, sum_range_two_mul,
      show (2 * q + 1) / 2 + 1 = q + 1 by omega]
    exact Finset.sum_congr rfl fun j hj => by
      rw [ite_eq_left (by have := Finset.mem_range.mp hj; omega)]

/-- Convert one classical even/odd pair into the corresponding radial Fischer
term after the parity sign has been absorbed into the monogenic coefficients. -/
private theorem classicalPositionPower_pair_eq_radial
    {n d : ℕ} (M : ℕ → CliffordPolynomial n) (j : ℕ) :
    polynomialPositionPower (2 * j) (M (2 * j)) +
        (if 2 * j + 1 ≤ d then
          polynomialPositionPower (2 * j + 1) (M (2 * j + 1)) else 0) =
      polynomialRadiusPower j
        (((-1 : ℝ) ^ j) • M (2 * j) +
          polynomialPosition
            (if 2 * j + 1 ≤ d then
              ((-1 : ℝ) ^ j) • M (2 * j + 1) else 0)) := by
  split_ifs
  · rw [polynomialRadiusPower_add, polynomialRadiusPower_real_smul,
      show polynomialPosition (((-1 : ℝ) ^ j) • M (2 * j + 1)) =
        ((-1 : ℝ) ^ j) • polynomialPosition (M (2 * j + 1)) from map_smul _ _ _,
      polynomialRadiusPower_real_smul, ← polynomialPositionPower_even_eq_sign_radiusPower,
      ← polynomialPositionPower_odd_eq_polynomialRadiusPower]
  · rw [show polynomialPosition (0 : CliffordPolynomial n) = 0 from map_zero _, add_zero,
      add_zero, polynomialRadiusPower_real_smul, polynomialPositionPower_even_eq_sign_radiusPower]

/-- Uniqueness in the literal textbook homogeneous Fischer expansion
`f = ∑_{s=0}^d X^s M_{d-s}`. -/
theorem homogeneousCliffordFischer_classical_unique
    {n d : ℕ} (hn : 0 < n)
    {M M' : ℕ → CliffordPolynomial n}
    (hM : ∀ s ∈ Finset.range (d + 1),
      M s ∈ homogeneousMonogenicSubmodule n (d - s))
    (hM' : ∀ s ∈ Finset.range (d + 1),
      M' s ∈ homogeneousMonogenicSubmodule n (d - s))
    (heq :
      Finset.sum (Finset.range (d + 1))
          (fun s => polynomialPositionPower s (M s)) =
        Finset.sum (Finset.range (d + 1))
          (fun s => polynomialPositionPower s (M' s))) :
    ∀ s ∈ Finset.range (d + 1), M s = M' s := by
  have hm : ∀ {M : ℕ → CliffordPolynomial n},
      (∀ s ∈ Finset.range (d + 1), M s ∈ homogeneousMonogenicSubmodule n (d - s)) →
        ∀ j ∈ Finset.range (d / 2 + 1),
          ((-1 : ℝ) ^ j) • M (2 * j) ∈ homogeneousMonogenicSubmodule n (d - 2 * j) :=
    fun hM j hj => Submodule.smul_mem _ _
      (hM _ (Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)))
  have hp0 : ∀ M : ℕ → CliffordPolynomial n, ∀ j ∈ Finset.range (d / 2 + 1), d - 2 * j = 0 →
      (if 2 * j + 1 ≤ d then ((-1 : ℝ) ^ j) • M (2 * j + 1) else 0) = 0 :=
    fun _ _ _ hz => ite_eq_right (by omega)
  have hp : ∀ {M : ℕ → CliffordPolynomial n},
      (∀ s ∈ Finset.range (d + 1), M s ∈ homogeneousMonogenicSubmodule n (d - s)) →
        ∀ j ∈ Finset.range (d / 2 + 1), 0 < d - 2 * j →
          (if 2 * j + 1 ≤ d then ((-1 : ℝ) ^ j) • M (2 * j + 1) else 0) ∈
            homogeneousMonogenicSubmodule n (d - 2 * j - 1) := fun hM j _ hpos => by
    rw [ite_eq_left (by omega), show d - 2 * j - 1 = d - (2 * j + 1) by omega]
    exact Submodule.smul_mem _ _ (hM _ (Finset.mem_range.mpr (by omega)))
  have hrad := fun M : ℕ → CliffordPolynomial n => (classicalPositionPower_sum_eq_pairs M).trans
    (Finset.sum_congr rfl fun j _ => classicalPositionPower_pair_eq_radial (d := d) M j)
  have huniq := homogeneousCliffordFischer_expansion_unique hn (hm hM) (hp0 M) (hp hM) (hm hM')
    (hp0 M') (hp hM') ((hrad M).symm.trans (heq.trans (hrad M')))
  intro s hs
  have hs := Finset.mem_range.mp hs
  rcases Nat.even_or_odd' s with ⟨j, rfl | rfl⟩
  · exact smul_right_injective _ (pow_ne_zero _ (by norm_num))
      (huniq j (Finset.mem_range.mpr (by omega))).1
  · have h2 := (huniq j (Finset.mem_range.mpr (by omega))).2
    rw [ite_eq_left (by omega), ite_eq_left (by omega)] at h2
    exact smul_right_injective _ (pow_ne_zero _ (by norm_num)) h2

end CliffordAnalysis
