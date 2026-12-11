/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Polynomial.HomogeneousBasis
public import Mathlib.Data.Sym.Card

/-!
# Dimension of homogeneous Clifford-valued polynomials

The explicit degree-`d` basis is indexed by a Clifford basis coordinate and a
spatial exponent vector of total degree `d`.  The latter are counted by the
standard stars-and-bars formula, yielding the classical closed dimension
formula `2 ^ n * (n + d - 1).choose d`.

Nothing here mentions the Cauchy–Kovalevskaya extension.  The CK counterpart is
`CliffordAnalysis.CK.HomogeneousDimension`.
-/

@[expose] public section

noncomputable section

namespace CliffordAnalysis

open ClassicalAnalysis

/-- Fixed-total-degree exponent vectors are naturally equivalent to multisets
of cardinality `d` in `n` spatial variables. -/
noncomputable def homogeneousExponentEquivSym (n d : ℕ) :
    HomogeneousExponent n d ≃ Sym (Fin n) d :=
  (Equiv.subtypeEquiv (Equiv.refl _) (fun a => by
      change a.degree = d ↔ a.sum (fun _ => id) = d
      simp [Finsupp.degree_apply, Finsupp.sum])).trans
    (Sym.equivNatSum (Fin n) d).symm

/-- Stars and bars counts the spatial exponent vectors of total degree `d`. -/
theorem natCard_homogeneousExponent (n d : ℕ) :
    Nat.card (HomogeneousExponent n d) = (n + d - 1).choose d := by
  rw [Nat.card_congr (homogeneousExponentEquivSym n d)]
  rw [Nat.card_eq_fintype_card, Sym.card_sym_eq_choose, Fintype.card_fin]

/-- Closed real-dimension formula for degree-`d` homogeneous Clifford-valued
boundary polynomials. -/
theorem finrank_homogeneousCliffordPolynomial_closedForm (n d : ℕ) :
    Module.finrank ℝ (HomogeneousCliffordPolynomial n d) =
      2 ^ n * (n + d - 1).choose d := by
  rw [finrank_homogeneousCliffordPolynomial,
    Nat.card_prod, natCard_homogeneousExponent]
  have hcliff : Nat.card (Finset (Fin n)) = 2 ^ n := by
    rw [Nat.card_eq_fintype_card, Fintype.card_finset, Fintype.card_fin]
  rw [hcliff]

end CliffordAnalysis
