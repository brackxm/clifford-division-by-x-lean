/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Basic.Real.Basic

/-!
# The homogeneous pieces of the real polynomials and their monomial bases

The degree-`k` homogeneous real polynomials in `n` variables, `ScalarHomogeneousPolynomial n k`,
are mathlib's `MvPolynomial.homogeneousSubmodule`; their monomial basis
`scalarHomogeneousMonomialBasis` is indexed by the exponent vectors of total degree `k`,
`HomogeneousExponent n k`, of which there are finitely many (`homogeneousExponentFinite`).
The Clifford-valued homogeneous pieces are these tensored with the Clifford algebra
(`CliffordAnalysis.Polynomial.Homogeneous`, `CliffordAnalysis.Polynomial.HomogeneousBasis`).
-/

@[expose] public section

noncomputable section

namespace ClassicalAnalysis

/-- Scalar-valued homogeneous polynomials of degree `k` in `n` variables. -/
abbrev ScalarHomogeneousPolynomial (n k : ℕ) :=
  MvPolynomial.homogeneousSubmodule (Fin n) ℝ k

/-- Exponent vectors of total degree `d` in `n` spatial variables. -/
abbrev HomogeneousExponent (n d : ℕ) :=
  {a : Fin n →₀ ℕ // a.degree = d}

/-- The canonical scalar monomial basis of the degree-`d` homogeneous
multivariate polynomial submodule. -/
noncomputable def scalarHomogeneousMonomialBasis (n d : ℕ) :
    Module.Basis (HomogeneousExponent n d) ℝ
      (ScalarHomogeneousPolynomial n d) :=
  (MvPolynomial.basisRestrictSupport ℝ
      {a : Fin n →₀ ℕ | a.degree = d}).map
    (LinearEquiv.ofEq _ _
      (MvPolynomial.homogeneousSubmodule_eq_finsupp_supported
        (Fin n) ℝ d).symm)

/-- A scalar homogeneous basis vector is the corresponding monomial. -/
@[simp]
theorem scalarHomogeneousMonomialBasis_apply
    {n d : ℕ} (a : HomogeneousExponent n d) :
    (scalarHomogeneousMonomialBasis n d a).1 =
      MvPolynomial.monomial a.1 1 := by
  classical
  change
    ((MvPolynomial.basisRestrictSupport ℝ
      {b : Fin n →₀ ℕ | b.degree = d}) a).1 =
      MvPolynomial.monomial a.1 1
  change
    (((AddMonoidAlgebra.supportedEquivFinsupp
      {b : Fin n →₀ ℕ | b.degree = d}).symm
        (Finsupp.single a 1)).1) =
      MvPolynomial.monomial a.1 1
  simp [AddMonoidAlgebra.supportedEquivFinsupp, MvPolynomial.monomial]

/-- There are finitely many spatial exponent vectors of fixed total degree. -/
noncomputable instance homogeneousExponentFinite (n d : ℕ) :
    Finite (HomogeneousExponent n d) := by
  let weighted :=
    {a : Fin n →₀ ℕ // Finsupp.weight (fun _ : Fin n => 1) a = d}
  let e : weighted ≃ HomogeneousExponent n d :=
    Equiv.subtypeEquiv (Equiv.refl _) (fun a => by
      change Finsupp.weight (fun _ : Fin n => 1) a = d ↔ a.degree = d
      rw [Finsupp.degree_eq_weight_one])
  let _ : Finite weighted :=
    (Finsupp.finite_of_nat_weight_eq
      (fun _ : Fin n => 1) (by simp) d).to_subtype
  exact Finite.of_equiv weighted e

end ClassicalAnalysis
