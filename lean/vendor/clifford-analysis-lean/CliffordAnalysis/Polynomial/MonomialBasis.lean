/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Polynomial.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Explicit monomial bases of Clifford-valued polynomials

This file constructs a concrete real basis of the Clifford-valued polynomial
space by combining:

* the monomial basis of `MvPolynomial (Fin n) ℝ`;
* the canonical Euclidean Clifford basis of `Cl_{0,n}`;
* the tensor-product basis of Clifford-valued polynomials.

Nothing here mentions the Cauchy–Kovalevskaya extension.  The CK layer
transports this basis through the linear CK equivalence in
`CliffordAnalysis.CK.Basis`.
-/

@[expose] public section

noncomputable section

namespace CliffordAnalysis

/-- The ordinary multivariate monomial basis used for the scalar polynomial
factor. -/
def euclideanPolynomialMonomialBasis (n : ℕ) :
    Module.Basis (Fin n →₀ ℕ) ℝ (MvPolynomial (Fin n) ℝ) :=
  MvPolynomial.basisMonomials (Fin n) ℝ

@[simp]
theorem euclideanPolynomialMonomialBasis_apply
    {n : ℕ} (a : Fin n →₀ ℕ) :
    euclideanPolynomialMonomialBasis n a = MvPolynomial.monomial a 1 := by
  classical
  simp [euclideanPolynomialMonomialBasis]

/-- The concrete tensor-product basis of Clifford-valued boundary polynomials. -/
def cliffordPolynomialMonomialBasis (n : ℕ) :
    Module.Basis (Finset (Fin n) × (Fin n →₀ ℕ)) ℝ (CliffordPolynomial n) :=
  (euclideanCliffordBasis n).tensorProduct
    (euclideanPolynomialMonomialBasis n)

@[simp]
theorem cliffordPolynomialMonomialBasis_apply
    {n : ℕ} (s : Finset (Fin n)) (a : Fin n →₀ ℕ) :
    cliffordPolynomialMonomialBasis n (s, a) =
      CliffordPolynomial.tmul
        (euclideanCliffordBasis n s)
        (MvPolynomial.monomial a 1) := by
  classical
  rw [cliffordPolynomialMonomialBasis,
    Module.Basis.tensorProduct_apply,
    euclideanPolynomialMonomialBasis_apply]

end CliffordAnalysis
