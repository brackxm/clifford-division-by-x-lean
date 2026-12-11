/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Polynomial.FischerFull

/-!
# Position-power form of the homogeneous Fischer decomposition

Radial multiplication is rewritten in terms of powers of the position operator,
`|x|^(2j) = (-1)^j X^(2j)`, which converts the two-index Fischer expansion into a
single-index expansion in powers of `X`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace CliffordAnalysis

/-! ### Classical position-power form of the homogeneous Fischer decomposition -/

/-- Iterated application of the Clifford position operator. -/
def polynomialPositionPower {n : ℕ} :
    ℕ → CliffordPolynomial n → CliffordPolynomial n
  | 0, f => f
  | s + 1, f => polynomialPosition (polynomialPositionPower s f)

/-- Defining equation of `polynomialPositionPower` at `0`; true by `rfl`. -/
@[simp]
theorem polynomialPositionPower_zero
    {n : ℕ} (f : CliffordPolynomial n) :
    polynomialPositionPower 0 f = f :=
  rfl

/-- Defining equation of `polynomialPositionPower` at a successor; true by `rfl`. -/
@[simp]
theorem polynomialPositionPower_succ
    {n : ℕ} (s : ℕ) (f : CliffordPolynomial n) :
    polynomialPositionPower (s + 1) f =
      polynomialPosition (polynomialPositionPower s f) :=
  rfl

/-- Position powers compose by addition of exponents. -/
theorem polynomialPositionPower_add
    {n : ℕ} (a b : ℕ) (f : CliffordPolynomial n) :
    polynomialPositionPower (a + b) f =
      polynomialPositionPower a (polynomialPositionPower b f) := by
  induction a with
  | zero => simp
  | succ a ih =>
      rw [Nat.succ_add, polynomialPositionPower_succ,
        polynomialPositionPower_succ, ih]

/-- Position powers commute with real scalar multiplication. -/
private theorem polynomialPositionPower_real_smul
    {n : ℕ} (s : ℕ) (c : ℝ) (f : CliffordPolynomial n) :
    polynomialPositionPower s (c • f) =
      c • polynomialPositionPower s f := by
  induction s with
  | zero => rfl
  | succ s ih => exact (congrArg polynomialPositionLinearMap ih).trans (map_smul _ _ _)

/-- Two position operators are minus one squared-radius multiplication. -/
private theorem polynomialPositionPower_two
    {n : ℕ} (f : CliffordPolynomial n) :
    polynomialPositionPower 2 f = -polynomialRadiusSq f := by
  simp [polynomialPositionPower, polynomialRadiusSq_apply]

/-- Radial powers are even position powers, with the sign coming from
`X² = -|x|²`. -/
theorem polynomialRadiusPower_eq_sign_polynomialPositionPower
    {n : ℕ} (j : ℕ) (f : CliffordPolynomial n) :
    polynomialRadiusPower j f =
      ((-1 : ℝ) ^ j) • polynomialPositionPower (2 * j) f := by
  induction j with
  | zero => simp
  | succ j ih =>
      rw [polynomialRadiusPower_succ, ih]
      change polynomialRadiusSqLinearMap _ = _
      rw [map_smul, show 2 * (j + 1) = 2 + 2 * j by ring, polynomialPositionPower_add,
        polynomialPositionPower_two, smul_neg, pow_succ, mul_neg_one, neg_smul, neg_neg]
      rfl

/-- Radial powers of a single position factor are odd position powers, with
the same parity sign. -/
theorem polynomialRadiusPower_polynomialPosition
    {n : ℕ} (j : ℕ) (f : CliffordPolynomial n) :
    polynomialRadiusPower j (polynomialPosition f) =
      ((-1 : ℝ) ^ j) • polynomialPositionPower (2 * j + 1) f := by
  rw [polynomialRadiusPower_eq_sign_polynomialPositionPower, polynomialPositionPower_add]
  rfl

/-- The signed monogenic pair that converts the radial-power Fischer expansion
into the classical consecutive position-power form. -/
noncomputable def homogeneousCliffordFischerPositionPair
    {n d : ℕ} (hn : 0 < n)
    (f : HomogeneousCliffordPolynomial n d) (j : ℕ) :
    CliffordPolynomial n × CliffordPolynomial n :=
  let mp := homogeneousCliffordFischerMonogenicPair hn f j
  (((-1 : ℝ) ^ j) • mp.1, ((-1 : ℝ) ^ j) • mp.2)

/-- On the finite Fischer range, the signed pair remains in the expected
homogeneous monogenic pieces. -/
theorem homogeneousCliffordFischerPositionPair_spec
    {n d : ℕ} (hn : 0 < n)
    (f : HomogeneousCliffordPolynomial n d)
    {j : ℕ} (hj : j ∈ Finset.range (d / 2 + 1)) :
    let mp := homogeneousCliffordFischerPositionPair hn f j
    mp.1 ∈ homogeneousMonogenicSubmodule n (d - 2 * j) ∧
      (d - 2 * j = 0 → mp.2 = 0) ∧
      (0 < d - 2 * j →
        mp.2 ∈ homogeneousMonogenicSubmodule n (d - 2 * j - 1)) := by
  have hraw := homogeneousCliffordFischerMonogenicPair_spec hn f hj
  exact ⟨Submodule.smul_mem _ _ hraw.1, fun hz => by
    simp [homogeneousCliffordFischerPositionPair, hraw.2.1 hz],
    fun hp => Submodule.smul_mem _ _ (hraw.2.2.1 hp)⟩

/-- Classical paired position-power form of the homogeneous Clifford Fischer
expansion. The summands are consecutive powers `X^(2j)` and `X^(2j+1)` of
monogenic coefficients. -/
theorem homogeneousCliffordFischer_reconstruction_polynomialPositionPower
    {n d : ℕ} (hn : 0 < n)
    (f : HomogeneousCliffordPolynomial n d) :
    f.1 =
      Finset.sum (Finset.range (d / 2 + 1))
        (fun j =>
          let mp := homogeneousCliffordFischerPositionPair hn f j
          polynomialPositionPower (2 * j) mp.1 +
            polynomialPositionPower (2 * j + 1) mp.2) := by
  refine (homogeneousCliffordFischer_reconstruction hn f).trans
    (Finset.sum_congr rfl fun j _ => ?_)
  dsimp only [homogeneousCliffordFischerPositionPair]
  rw [polynomialRadiusPower_add, polynomialRadiusPower_eq_sign_polynomialPositionPower,
    polynomialRadiusPower_polynomialPosition, polynomialPositionPower_real_smul,
    polynomialPositionPower_real_smul]

end CliffordAnalysis
