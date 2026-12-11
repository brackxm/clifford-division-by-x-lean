/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Euclidean.Basis
public import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Clifford-valued Euclidean polynomials

A Clifford-valued polynomial in `n` commuting real variables is represented as

`TensorProduct ℝ (CliffordAlgebra (euclideanQuadraticForm n)) (MvPolynomial (Fin n) ℝ)`.

Keeping the polynomial variables in the second tensor factor avoids requiring the
(noncommutative) Clifford algebra to be a coefficient ring for `MvPolynomial`.
The tensor product inherits the left Clifford-module structure from its first factor.
-/

@[expose] public section

noncomputable section

namespace CliffordAnalysis

/-- Clifford-valued polynomials in `n` commuting real variables. -/
abbrev CliffordPolynomial (n : ℕ) :=
  TensorProduct ℝ (EuclideanCliffordAlgebra n) (MvPolynomial (Fin n) ℝ)

namespace CliffordPolynomial

/-- A pure Clifford-polynomial tensor.

Reducible so that `simp` lemmas stated in terms of `tmul` also apply to goals
phrased with the underlying `⊗ₜ`, which is what `TensorProduct.inductionOn`
produces. -/
@[reducible]
def tmul {n : ℕ}
    (a : EuclideanCliffordAlgebra n)
    (p : MvPolynomial (Fin n) ℝ) : CliffordPolynomial n :=
  a ⊗ₜ[ℝ] p

/-- Embed a scalar-valued real polynomial as a Clifford-valued polynomial. -/
def ofMvPolynomial {n : ℕ} (p : MvPolynomial (Fin n) ℝ) : CliffordPolynomial n :=
  tmul 1 p

/-- Embed a Clifford algebra element as a constant polynomial. -/
def ofClifford {n : ℕ} (a : EuclideanCliffordAlgebra n) : CliffordPolynomial n :=
  tmul a 1

/-- The `i`th scalar coordinate polynomial, regarded as Clifford-valued. -/
def coordinate {n : ℕ} (i : Fin n) : CliffordPolynomial n :=
  ofMvPolynomial (MvPolynomial.X i)

theorem tmul_zero {n : ℕ} (a : EuclideanCliffordAlgebra n) :
    tmul a 0 = 0 := by
  simp [tmul]

theorem zero_tmul {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    tmul (0 : EuclideanCliffordAlgebra n) p = 0 := by
  simp [tmul]

@[simp]
theorem ofMvPolynomial_zero {n : ℕ} :
    ofMvPolynomial (0 : MvPolynomial (Fin n) ℝ) = 0 := by
  simp [ofMvPolynomial]

@[simp]
theorem ofClifford_zero {n : ℕ} :
    ofClifford (0 : EuclideanCliffordAlgebra n) = 0 := by
  simp [ofClifford]

end CliffordPolynomial

/-- The `S`-th **Clifford coordinate** of a Clifford-valued polynomial: the coefficient polynomial
`f_S` of `e_S` in `f = ∑_S e_S ⊗ f_S`.  For `S = ∅` this is `polynomialScalarPart`.  The same
coordinates, as a family, are `cliffordPolynomialCoordinate` (`Smooth/PolynomialRealization.lean`,
where the two are proved equal). -/
def cliffordCoordinate (n : ℕ) (S : Finset (Fin n)) :
    CliffordPolynomial n →ₗ[ℝ] MvPolynomial (Fin n) ℝ :=
  TensorProduct.lift
    (((euclideanCliffordBasis n).coord S).smulRight
      (LinearMap.id : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ))

/-- Value on a pure tensor; true by `rfl`. -/
@[simp]
theorem cliffordCoordinate_tmul {n : ℕ} (S : Finset (Fin n)) (a : EuclideanCliffordAlgebra n)
    (p : MvPolynomial (Fin n) ℝ) :
    cliffordCoordinate n S (CliffordPolynomial.tmul a p) =
      (euclideanCliffordBasis n).repr a S • p :=
  rfl

end CliffordAnalysis
