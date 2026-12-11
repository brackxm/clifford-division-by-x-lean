/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Euclidean.DiracSquare
public import CliffordAnalysis.Polynomial.Derivative

/-!
# Dirac and Laplace operators on Clifford-valued polynomials

This file instantiates the Euclidean operator API with formal partial derivatives on
Clifford-valued multivariate polynomials.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

open ClassicalAnalysis

namespace CliffordAnalysis

/-- The Euclidean Dirac operator on Clifford-valued polynomials. -/
def polynomialDirac {n : ℕ} (f : CliffordPolynomial n) : CliffordPolynomial n :=
  euclideanDirac (fun i => polynomialPartialDerivative i) f

/-- The Euclidean coordinate Laplacian on Clifford-valued polynomials. -/
def polynomialLaplacian {n : ℕ} (f : CliffordPolynomial n) : CliffordPolynomial n :=
  euclideanLaplacian (fun i => polynomialPartialDerivative i) f

/-- The polynomial Dirac operator unfolds to the coordinate sum `∑ i, eᵢ ∂ᵢ`.

**True by `rfl`, because the operator was defined this way**: `polynomialDirac` is
`euclideanDirac`, which is `dirac` over `standardCliffordFrame`, which *is* this sum.
The lemma is an interface convenience for rewriting, not a computation of `D`.  The
earned identity about this operator is `polynomialDirac_sq`, whose proof does use the
Clifford relations. -/
theorem polynomialDirac_eq_sum {n : ℕ} (f : CliffordPolynomial n) :
    polynomialDirac f =
      ∑ i,
        CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) •
          polynomialPartialDerivative i f := by
  rfl

/-- The polynomial Laplacian unfolds to the coordinate sum `∑ i, ∂ᵢ ∂ᵢ`.

**True by `rfl`, because the operator was defined this way**: `polynomialLaplacian` is
`euclideanLaplacian`, i.e. `coordinateLaplacian`, which *is* this sum.  Nothing is
derived here.

Contrast `smoothLaplacian_eq_sum`, which states the same-shaped formula and is a genuine
theorem: there the Laplacian is mathlib's coordinate-free `InnerProductSpace.laplacian`
and the coordinate sum has to be recovered from it. -/
theorem polynomialLaplacian_eq_sum {n : ℕ} (f : CliffordPolynomial n) :
    polynomialLaplacian f =
      ∑ i, polynomialPartialDerivative i (polynomialPartialDerivative i f) := by
  rfl

/-- The Dirac-square identity for Clifford-valued Euclidean polynomials. -/
theorem polynomialDirac_sq {n : ℕ} (f : CliffordPolynomial n) :
    polynomialDirac (polynomialDirac f) = -polynomialLaplacian f := by
  simpa [polynomialDirac, polynomialLaplacian] using
    (euclideanDirac_sq
      (fun i => polynomialPartialDerivative (n := n) i)
      (fun i j g => polynomialPartialDerivative_comm_apply i j g)
      f)

/-! ## Computation rules

The rules below are what a consumer needs in order to evaluate `D` on concrete
data: additivity, and the value on a pure Clifford tensor `a ⊗ p`. They belong
next to the definition rather than downstream of it.
-/

/-- The polynomial Dirac operator is additive. -/
theorem polynomialDirac_add
    {n : ℕ} (f g : CliffordPolynomial n) :
    polynomialDirac (f + g) = polynomialDirac f + polynomialDirac g := by
  rw [polynomialDirac_eq_sum, polynomialDirac_eq_sum, polynomialDirac_eq_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [map_add, smul_add]

@[simp]
theorem polynomialDirac_zero {n : ℕ} :
    polynomialDirac (0 : CliffordPolynomial n) = 0 := by
  rw [polynomialDirac_eq_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [map_zero, smul_zero]

/-- The polynomial Dirac operator kills constant Clifford coefficients. -/
@[simp]
theorem polynomialDirac_ofClifford
    {n : ℕ} (a : EuclideanCliffordAlgebra n) :
    polynomialDirac (CliffordPolynomial.ofClifford a) = 0 := by
  rw [polynomialDirac_eq_sum]
  simp

/-- Dirac differentiation of a degree-one pure Clifford monomial `a xᵢ`
places the Clifford generator on the left of the coefficient. -/
@[simp]
theorem polynomialDirac_tmul_X
    {n : ℕ} (a : EuclideanCliffordAlgebra n) (i : Fin n) :
    polynomialDirac (CliffordPolynomial.tmul a (MvPolynomial.X i)) =
      CliffordPolynomial.ofClifford
        (CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) * a) := by
  classical
  rw [polynomialDirac_eq_sum]
  have hpartial : ∀ j : Fin n,
      polynomialPartialDerivative j
          (CliffordPolynomial.tmul a (MvPolynomial.X i)) =
        if j = i then CliffordPolynomial.ofClifford a else 0 := by
    intro j
    by_cases hji : j = i
    · subst j
      simp [CliffordPolynomial.ofClifford]
    · rw [ite_eq_right hji, polynomialPartialDerivative_tmul,
        MvPolynomial.pderiv_X_of_ne (Ne.symm hji)]
      simp
  simp_rw [hpartial]
  simp [CliffordPolynomial.ofClifford, CliffordPolynomial.tmul,
    TensorProduct.smul_tmul']

/-- The polynomial Dirac derivative of the `i`th scalar coordinate is the
corresponding Euclidean Clifford generator. -/
@[simp]
theorem polynomialDirac_coordinate
    {n : ℕ} (i : Fin n) :
    polynomialDirac (CliffordPolynomial.coordinate i) =
      CliffordPolynomial.ofClifford
        (CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i)) := by
  change polynomialDirac
      (CliffordPolynomial.tmul 1 (MvPolynomial.X i)) = _
  rw [polynomialDirac_tmul_X]
  simp

/-- The boundary Dirac operator lowers a Clifford monomial in the expected
coordinate-wise way:

`D(a x^α) = ∑ᵢ eᵢ a · ∂ᵢ(x^α)`.
-/
theorem polynomialDirac_tmul_monomial
    {n : ℕ} (a : EuclideanCliffordAlgebra n) (α : Fin n →₀ ℕ) :
    polynomialDirac (CliffordPolynomial.tmul a (MvPolynomial.monomial α 1)) =
      ∑ i : Fin n,
        CliffordPolynomial.tmul
          (CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) * a)
          (MvPolynomial.monomial (α - Finsupp.single i 1) (α i : ℝ)) := by
  classical
  rw [polynomialDirac_eq_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [polynomialPartialDerivative_tmul, MvPolynomial.pderiv_monomial]
  simp [CliffordPolynomial.tmul, TensorProduct.smul_tmul']

end CliffordAnalysis
