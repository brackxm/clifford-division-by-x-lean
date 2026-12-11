/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Polynomial.FischerPositionPower

/-!
# The single-index classical Fischer decomposition

The textbook form `f = ∑_{s = 0}^{d} X^s M_{d-s}` with each `M_{d-s}` homogeneous
monogenic of degree `d - s`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace CliffordAnalysis

/-! ### Single-index classical Fischer decomposition -/

/-- Split a sum over an even-length range into consecutive pairs. -/
theorem sum_range_two_mul
    {A : Type*} [AddCommMonoid A] (m : ℕ) (g : ℕ → A) :
    Finset.sum (Finset.range (2 * m)) g =
      Finset.sum (Finset.range m) (fun j => g (2 * j) + g (2 * j + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
        Finset.sum_range_succ,
        show 2 * m + 1 = 2 * m + 1 by rfl,
        Finset.sum_range_succ,
        Finset.sum_range_succ, ih]
      abel

/-- Split a sum over an odd-length range into consecutive pairs plus the last
single even-index term. -/
theorem sum_range_two_mul_add_one
    {A : Type*} [AddCommMonoid A] (m : ℕ) (g : ℕ → A) :
    Finset.sum (Finset.range (2 * m + 1)) g =
      Finset.sum (Finset.range m) (fun j => g (2 * j) + g (2 * j + 1)) +
        g (2 * m) := by
  rw [Finset.sum_range_succ]
  simpa using congrArg (fun x => x + g (2 * m)) (sum_range_two_mul m g)

/-- Every iterated position power sends zero to zero. -/
@[simp]
theorem polynomialPositionPower_zero_value
    {n : ℕ} (s : ℕ) :
    polynomialPositionPower s (0 : CliffordPolynomial n) = 0 := by
  induction s with
  | zero => rfl
  | succ s ih =>
      rw [polynomialPositionPower_succ, ih]
      change polynomialPositionLinearMap 0 = 0
      rw [map_zero]

/-- The canonical monogenic coefficient in the textbook single-index Fischer
expansion. Even indices use the first component of the signed pair and odd
indices use the second. -/
noncomputable def homogeneousCliffordFischerPositionCoefficient
    {n d : ℕ} (hn : 0 < n)
    (f : HomogeneousCliffordPolynomial n d) (s : ℕ) : CliffordPolynomial n :=
  let mp := homogeneousCliffordFischerPositionPair hn f (s / 2)
  if s % 2 = 0 then mp.1 else mp.2

/-- The canonical single-index coefficient has homogeneous monogenic degree
`d-s` throughout the classical Fischer range. -/
theorem homogeneousCliffordFischerPositionCoefficient_mem_monogenic
    {n d : ℕ} (hn : 0 < n)
    (f : HomogeneousCliffordPolynomial n d)
    {s : ℕ} (hs : s ∈ Finset.range (d + 1)) :
    homogeneousCliffordFischerPositionCoefficient hn f s ∈
      homogeneousMonogenicSubmodule n (d - s) := by
  have hslt : s < d + 1 := Finset.mem_range.mp hs
  have hsle : s ≤ d := by omega
  have hmod : s % 2 < 2 := Nat.mod_lt s (by omega)
  have hsplit := Nat.mod_add_div s 2
  have hj : s / 2 ∈ Finset.range (d / 2 + 1) := by
    apply Finset.mem_range.mpr
    omega
  have hspec := homogeneousCliffordFischerPositionPair_spec hn f hj
  unfold homogeneousCliffordFischerPositionCoefficient
  by_cases heven : s % 2 = 0
  · rw [ite_eq_left heven]
    have hsEq : s = 2 * (s / 2) := by omega
    rw [hsEq]
    have hdiv : (2 * (s / 2)) / 2 = s / 2 := by omega
    simpa only [hdiv] using hspec.1
  · rw [ite_eq_right heven]
    have hodd : s % 2 = 1 := by omega
    have hsEq : s = 2 * (s / 2) + 1 := by omega
    have hpos : 0 < d - 2 * (s / 2) := by omega
    have hp := hspec.2.2 hpos
    have hdeg : d - 2 * (s / 2) - 1 = d - s := by omega
    rw [← hdeg]
    exact hp

@[simp]
theorem homogeneousCliffordFischerPositionCoefficient_even
    {n d : ℕ} (hn : 0 < n)
    (f : HomogeneousCliffordPolynomial n d) (j : ℕ) :
    homogeneousCliffordFischerPositionCoefficient hn f (2 * j) =
      (homogeneousCliffordFischerPositionPair hn f j).1 := by
  unfold homogeneousCliffordFischerPositionCoefficient
  have hmod : (2 * j) % 2 = 0 := by omega
  have hdiv : (2 * j) / 2 = j := by omega
  rw [ite_eq_left hmod, hdiv]

@[simp]
theorem homogeneousCliffordFischerPositionCoefficient_odd
    {n d : ℕ} (hn : 0 < n)
    (f : HomogeneousCliffordPolynomial n d) (j : ℕ) :
    homogeneousCliffordFischerPositionCoefficient hn f (2 * j + 1) =
      (homogeneousCliffordFischerPositionPair hn f j).2 := by
  unfold homogeneousCliffordFischerPositionCoefficient
  have hmod : (2 * j + 1) % 2 ≠ 0 := by omega
  have hdiv : (2 * j + 1) / 2 = j := by omega
  rw [ite_eq_right hmod, hdiv]

/-- Textbook single-index homogeneous Clifford Fischer reconstruction:
`f = ∑_{s=0}^d X^s M_{d-s}`. -/
theorem homogeneousCliffordFischer_reconstruction_classical
    {n d : ℕ} (hn : 0 < n)
    (f : HomogeneousCliffordPolynomial n d) :
    f.1 = Finset.sum (Finset.range (d + 1))
      (fun s => polynomialPositionPower s
        (homogeneousCliffordFischerPositionCoefficient hn f s)) := by
  let g : ℕ → CliffordPolynomial n := fun s =>
    polynomialPositionPower s
      (homogeneousCliffordFischerPositionCoefficient hn f s)
  let pair : ℕ → CliffordPolynomial n := fun j =>
    let mp := homogeneousCliffordFischerPositionPair hn f j
    polynomialPositionPower (2 * j) mp.1 +
      polynomialPositionPower (2 * j + 1) mp.2
  have hpaired : f.1 = Finset.sum (Finset.range (d / 2 + 1)) pair := by
    simpa [pair] using homogeneousCliffordFischer_reconstruction_polynomialPositionPower hn f
  have hpair : ∀ j, g (2 * j) + g (2 * j + 1) = pair j := by
    intro j
    dsimp [g, pair]
    rw [homogeneousCliffordFischerPositionCoefficient_even,
      homogeneousCliffordFischerPositionCoefficient_odd]
  by_cases heven : d % 2 = 0
  · have hmod : d % 2 < 2 := Nat.mod_lt d (by omega)
    have hsplit := Nat.mod_add_div d 2
    let q := d / 2
    have hd : d = 2 * q := by
      dsimp [q]
      omega
    have hjq : q ∈ Finset.range (d / 2 + 1) := by
      dsimp [q]
      simp
    have hspec := homogeneousCliffordFischerPositionPair_spec hn f hjq
    have hzeroDeg : d - 2 * q = 0 := by rw [hd]; omega
    have hoddzero : g (2 * q + 1) = 0 := by
      dsimp [g]
      rw [homogeneousCliffordFischerPositionCoefficient_odd]
      rw [hspec.2.1 hzeroDeg]
      exact polynomialPositionPower_zero_value (2 * q + 1)
    calc
      f.1 = Finset.sum (Finset.range (q + 1)) pair := by
        simpa [q] using hpaired
      _ = Finset.sum (Finset.range q) pair + pair q := by
        rw [Finset.sum_range_succ]
      _ = Finset.sum (Finset.range q)
            (fun j => g (2 * j) + g (2 * j + 1)) + g (2 * q) := by
        rw [show pair q = g (2*q) by
          rw [← hpair q, hoddzero, add_zero]]
        congr 1
        apply Finset.sum_congr rfl
        intro j hj
        exact (hpair j).symm
      _ = Finset.sum (Finset.range (2 * q + 1)) g := by
        exact (sum_range_two_mul_add_one q g).symm
      _ = Finset.sum (Finset.range (d + 1)) g := by rw [hd]
      _ = Finset.sum (Finset.range (d + 1))
            (fun s => polynomialPositionPower s
              (homogeneousCliffordFischerPositionCoefficient hn f s)) := rfl
  · have hmod : d % 2 < 2 := Nat.mod_lt d (by omega)
    have hodd : d % 2 = 1 := by omega
    have hsplit := Nat.mod_add_div d 2
    let q := d / 2
    have hd1 : d + 1 = 2 * (q + 1) := by
      dsimp [q]
      omega
    calc
      f.1 = Finset.sum (Finset.range (q + 1)) pair := by
        simpa [q] using hpaired
      _ = Finset.sum (Finset.range (q + 1))
            (fun j => g (2 * j) + g (2 * j + 1)) := by
        apply Finset.sum_congr rfl
        intro j hj
        exact (hpair j).symm
      _ = Finset.sum (Finset.range (2 * (q + 1))) g := by
        exact (sum_range_two_mul (q + 1) g).symm
      _ = Finset.sum (Finset.range (d + 1)) g := by rw [hd1]
      _ = Finset.sum (Finset.range (d + 1))
            (fun s => polynomialPositionPower s
              (homogeneousCliffordFischerPositionCoefficient hn f s)) := rfl

/-- The single-index classical Fischer expansion exists with a monogenic
coefficient in every complementary degree. -/
theorem homogeneousCliffordFischer_classical_exists
    {n d : ℕ} (hn : 0 < n)
    (f : HomogeneousCliffordPolynomial n d) :
    ∃ M : ℕ → CliffordPolynomial n,
      (∀ s ∈ Finset.range (d + 1),
        M s ∈ homogeneousMonogenicSubmodule n (d - s)) ∧
      f.1 = Finset.sum (Finset.range (d + 1))
        (fun s => polynomialPositionPower s (M s)) := by
  refine ⟨homogeneousCliffordFischerPositionCoefficient hn f, ?_,
    homogeneousCliffordFischer_reconstruction_classical hn f⟩
  intro s hs
  exact homogeneousCliffordFischerPositionCoefficient_mem_monogenic hn f hs

end CliffordAnalysis
