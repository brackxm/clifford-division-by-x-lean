/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Polynomial.MonogenicDimension

/-!
# The Dirac operator on position powers of monogenics: the closed constants

`Polynomial/PositionDirac.lean` proves `D(x M) = -(2k+n) M` for `M` homogeneous monogenic of
degree `k`, and `Polynomial/FischerInner.lean` uses the iterated version only in the form
"`D(x^{m+1} M)` is *some* real multiple of `x^m M`".  This file writes the multiple down.  With
`D x + x D = -(2·deg + n)` on homogeneous pieces (`polynomialDirac_polynomialPosition_anticomm_homogeneous`)
the constants satisfy `c_m = -(2(k+m)+n) - c_{m-1}`, which alternates:

* `D(x^{2j+1} M) = -(2k+n+2j) · x^{2j} M`,
* `D(x^{2j+2} M) = -(2j+2) · x^{2j+1} M`,

the classical values ([DSS92, II.1.12.1, Proposition 3, pp. 218–219], verified, with `n = m + 1`;
see the reference key in `references.md`).  Both are proved together by induction on `j`
(`polynomialDirac_polynomialPositionPower_odd_even`) and then split off.  Finally
`positionPowerDiracConstant` packages both parities as `D(x^{t+1} M) = −κ(t+1) x^t M`
(`polynomialDirac_polynomialPositionPower_succ`), the form that the CK extension of `x^s P_k`
(`CK/PositionPowerExtension.lean`), the Clifford–Hermite polynomials
(`Polynomial/CliffordHermite.lean`), the Almansi decomposition (`Polynomial/Almansi.lean`), the
surjectivity of `D` (`CK/ConjugateHarmonic.lean`) and, at `M = 1`, the Fueter–Sce theorem
(`CK/FueterSce.lean`) use.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace CliffordAnalysis

/-- One step of the recursion for the constants: `D(x^{m+1} M) = -(2(k+m)+n)·x^m M - x D(x^m M)`,
for `M` homogeneous of degree `k`. -/
theorem polynomialDirac_polynomialPositionPower_succ_eq
    {n k : ℕ} {M : CliffordPolynomial n} (hM : M ∈ homogeneousCliffordSubmodule n k) (m : ℕ) :
    polynomialDirac (polynomialPositionPower (m + 1) M) =
      -(((2 * (k + m) + n : ℕ) : ℝ) • polynomialPositionPower m M) -
        polynomialPosition (polynomialDirac (polynomialPositionPower m M)) := by
  have hhom : polynomialPositionPower m M ∈ homogeneousCliffordSubmodule n (k + m) :=
    polynomialPositionPower_mem_homogeneous m hM
  have h := polynomialDirac_polynomialPosition_anticomm_homogeneous hhom
  rw [polynomialPositionPower_succ, eq_sub_of_add_eq h, Nat.cast_smul_eq_nsmul]

/-- The position operator through a negated real multiple, via its bundled form. -/
theorem polynomialPosition_neg_smul {n : ℕ} (c : ℝ) (f : CliffordPolynomial n) :
    polynomialPosition (-(c • f)) = -(c • polynomialPosition f) := by
  show polynomialPositionLinearMap (-(c • f)) = -(c • polynomialPositionLinearMap f)
  rw [map_neg, map_smul]

/-- **The closed constants**, both parities at once. -/
theorem polynomialDirac_polynomialPositionPower_odd_even
    {n k : ℕ} {M : CliffordPolynomial n} (hM : M ∈ homogeneousCliffordSubmodule n k)
    (hmono : PolynomialMonogenic M) (j : ℕ) :
    polynomialDirac (polynomialPositionPower (2 * j + 1) M) =
        -(((2 * k + n + 2 * j : ℕ) : ℝ) • polynomialPositionPower (2 * j) M) ∧
      polynomialDirac (polynomialPositionPower (2 * j + 2) M) =
        -(((2 * j + 2 : ℕ) : ℝ) • polynomialPositionPower (2 * j + 1) M) := by
  induction j with
  | zero =>
      have h1 : polynomialDirac (polynomialPositionPower 1 M) =
          -(((2 * k + n + 2 * 0 : ℕ) : ℝ) • polynomialPositionPower 0 M) := by
        rw [polynomialPositionPower_succ, polynomialPositionPower_zero,
          polynomialDirac_polynomialPosition_of_homogeneous_monogenic hM hmono,
          ← Nat.cast_smul_eq_nsmul ℝ]
        push_cast
        module
      refine ⟨h1, ?_⟩
      have h2 := polynomialDirac_polynomialPositionPower_succ_eq hM 1
      rw [h2, h1, polynomialPosition_neg_smul, ← polynomialPositionPower_succ]
      show -(((2 * (k + 1) + n : ℕ) : ℝ) • polynomialPositionPower 1 M) -
          -(((2 * k + n + 2 * 0 : ℕ) : ℝ) • polynomialPositionPower 1 M) =
        -(((2 * 0 + 2 : ℕ) : ℝ) • polynomialPositionPower 1 M)
      push_cast
      module
  | succ j ih =>
      obtain ⟨hodd, heven⟩ := ih
      have h1 : polynomialDirac (polynomialPositionPower (2 * (j + 1) + 1) M) =
          -(((2 * k + n + 2 * (j + 1) : ℕ) : ℝ) • polynomialPositionPower (2 * (j + 1)) M) := by
        have h := polynomialDirac_polynomialPositionPower_succ_eq hM (2 * j + 2)
        show polynomialDirac (polynomialPositionPower (2 * j + 2 + 1) M) =
          -(((2 * k + n + 2 * (j + 1) : ℕ) : ℝ) • polynomialPositionPower (2 * j + 2) M)
        rw [h, heven, polynomialPosition_neg_smul, ← polynomialPositionPower_succ,
          show (2 * j + 1 + 1 : ℕ) = 2 * j + 2 from rfl]
        push_cast
        module
      refine ⟨h1, ?_⟩
      have h := polynomialDirac_polynomialPositionPower_succ_eq hM (2 * (j + 1) + 1)
      show polynomialDirac (polynomialPositionPower (2 * (j + 1) + 1 + 1) M) =
        -(((2 * (j + 1) + 2 : ℕ) : ℝ) • polynomialPositionPower (2 * (j + 1) + 1) M)
      rw [h, h1, polynomialPosition_neg_smul, ← polynomialPositionPower_succ]
      push_cast
      module

/-- `D(x^{2j+1} M) = -(2k+n+2j) · x^{2j} M` for `M` homogeneous monogenic of degree `k`. -/
theorem polynomialDirac_polynomialPositionPower_odd
    {n k : ℕ} {M : CliffordPolynomial n} (hM : M ∈ homogeneousCliffordSubmodule n k)
    (hmono : PolynomialMonogenic M) (j : ℕ) :
    polynomialDirac (polynomialPositionPower (2 * j + 1) M) =
      -(((2 * k + n + 2 * j : ℕ) : ℝ) • polynomialPositionPower (2 * j) M) :=
  (polynomialDirac_polynomialPositionPower_odd_even hM hmono j).1

/-- `D(x^{2j+2} M) = -(2j+2) · x^{2j+1} M` for `M` homogeneous monogenic of degree `k`. -/
theorem polynomialDirac_polynomialPositionPower_even
    {n k : ℕ} {M : CliffordPolynomial n} (hM : M ∈ homogeneousCliffordSubmodule n k)
    (hmono : PolynomialMonogenic M) (j : ℕ) :
    polynomialDirac (polynomialPositionPower (2 * j + 2) M) =
      -(((2 * j + 2 : ℕ) : ℝ) • polynomialPositionPower (2 * j + 1) M) :=
  (polynomialDirac_polynomialPositionPower_odd_even hM hmono j).2

/-- The constant `κ(t)` of `D(x^t M) = −κ(t) x^{t−1} M` for `M` homogeneous monogenic of degree
`k`: `t` for even `t`, `t + 2k + n − 1` for odd `t`. -/
def positionPowerDiracConstant (n k t : ℕ) : ℝ :=
  if Even t then t else (t : ℝ) + 2 * k + n - 1

/-- **The eigenvalues of `∂ D₊ + D₊ ∂`**: `C(s + 1) + C(s) = 2(s + k) + n`. -/
theorem positionPowerDiracConstant_succ_add (k s : ℕ) :
    positionPowerDiracConstant n k (s + 1) + positionPowerDiracConstant n k s =
      2 * (s + k : ℝ) + n := by
  unfold positionPowerDiracConstant
  by_cases hs : Even s <;> simp only [hs, Nat.even_add_one, not_true_eq_false,
    not_false_eq_true, ↓reduceIte] <;> push_cast <;> ring

/-- **The eigenvalues of `∂ D₊ − D₊ ∂`**: `C(s + 1) − C(s)` is `n + 2k` for even `s` and
`2 − n − 2k` for odd `s`. -/
theorem positionPowerDiracConstant_succ_sub (k s : ℕ) :
    positionPowerDiracConstant n k (s + 1) - positionPowerDiracConstant n k s =
      if Even s then (n : ℝ) + 2 * k else 2 - n - 2 * k := by
  unfold positionPowerDiracConstant
  by_cases hs : Even s <;> simp only [hs, Nat.even_add_one, not_true_eq_false,
    not_false_eq_true, ↓reduceIte] <;> push_cast <;> ring

/-- `C(s + 2) = C(s) + 2`. -/
theorem positionPowerDiracConstant_add_two (k s : ℕ) :
    positionPowerDiracConstant n k (s + 2) = positionPowerDiracConstant n k s + 2 := by
  unfold positionPowerDiracConstant
  by_cases hs : Even s <;> simp only [hs, Nat.even_add, even_two, iff_true, ↓reduceIte] <;>
    push_cast <;> ring

/-- `D(x^{t+1} M) = −κ(t+1) x^t M`, both parities at once. -/
theorem polynomialDirac_polynomialPositionPower_succ
    {k : ℕ} {M : CliffordPolynomial n} (hM : M ∈ homogeneousCliffordSubmodule n k)
    (hmono : PolynomialMonogenic M) (t : ℕ) :
    polynomialDirac (polynomialPositionPower (t + 1) M) =
      -(positionPowerDiracConstant n k (t + 1) • polynomialPositionPower t M) := by
  rcases Nat.even_or_odd t with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · have h := polynomialDirac_polynomialPositionPower_odd hM hmono j
    rw [show j + j + 1 = 2 * j + 1 by ring, h, show j + j = 2 * j by ring]
    have hodd : ¬ Even (2 * j + 1) := Nat.not_even_iff_odd.mpr (odd_two_mul_add_one j)
    simp only [positionPowerDiracConstant, hodd, ↓reduceIte]
    push_cast
    congr 2
    ring
  · have h := polynomialDirac_polynomialPositionPower_even hM hmono j
    rw [show 2 * j + 1 + 1 = 2 * j + 2 by ring, h]
    have heven : Even (2 * j + 2) := ⟨j + 1, by ring⟩
    simp only [positionPowerDiracConstant, heven, ↓reduceIte]

end CliffordAnalysis
