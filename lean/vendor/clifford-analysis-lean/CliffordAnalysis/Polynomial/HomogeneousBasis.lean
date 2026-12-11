/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Polynomial.Homogeneous
public import CliffordAnalysis.Polynomial.MonomialBasis

/-!
# Explicit fixed-degree bases of homogeneous Clifford-valued polynomials

The degree-`d` scalar homogeneous polynomial space has the monomial basis
indexed by exponent vectors of total degree `d`.  Tensoring with the canonical
Euclidean Clifford basis gives an explicit basis of homogeneous
Clifford-valued polynomials.

Homogeneous projection retracts the ambient scalar polynomials onto their
degree-`d` component; tensoring it with the identity on Clifford coefficients
shows that `homogeneousCliffordInclusion` is injective, which identifies the
tensor presentation with the homogeneous submodule.  The resulting explicit
basis makes each fixed-degree homogeneous piece finite-dimensional, with real
dimension the cardinality of its index set.

Nothing here mentions the Cauchy–Kovalevskaya extension.  The CK layer
transports this basis in `CliffordAnalysis.CK.HomogeneousBasis`.
-/

@[expose] public section

noncomputable section

namespace CliffordAnalysis

open ClassicalAnalysis

/-- The tensor-product basis before inclusion into the ambient
Clifford-polynomial space. -/
noncomputable def homogeneousCliffordTensorMonomialBasis (n d : ℕ) :
    Module.Basis (Finset (Fin n) × HomogeneousExponent n d) ℝ
      (HomogeneousCliffordTensor n d) :=
  (euclideanCliffordBasis n).tensorProduct
    (scalarHomogeneousMonomialBasis n d)

/-- A tensor basis vector is a Clifford basis vector tensored with the
corresponding degree-`d` scalar monomial. -/
@[simp]
theorem homogeneousCliffordTensorMonomialBasis_apply
    {n d : ℕ} (s : Finset (Fin n)) (a : HomogeneousExponent n d) :
    homogeneousCliffordTensorMonomialBasis n d (s, a) =
      (euclideanCliffordBasis n s) ⊗ₜ[ℝ]
        (⟨MvPolynomial.monomial a.1 1,
          MvPolynomial.isHomogeneous_monomial 1 a.2⟩ :
            ScalarHomogeneousPolynomial n d) := by
  rw [homogeneousCliffordTensorMonomialBasis,
    Module.Basis.tensorProduct_apply]
  congr 1
  apply Subtype.ext
  exact scalarHomogeneousMonomialBasis_apply a

/-- Projection of an arbitrary scalar polynomial onto its degree-`d`
homogeneous component, with codomain restricted to the homogeneous submodule. -/
def scalarHomogeneousProjection (n d : ℕ) :
    MvPolynomial (Fin n) ℝ →ₗ[ℝ] ScalarHomogeneousPolynomial n d :=
  (MvPolynomial.homogeneousComponent d).codRestrict
    (MvPolynomial.homogeneousSubmodule (Fin n) ℝ d)
    (fun p => MvPolynomial.homogeneousComponent_isHomogeneous d p)

/-- Homogeneous projection is a left inverse to the scalar homogeneous
submodule inclusion. -/
@[simp]
theorem scalarHomogeneousProjection_subtype
    {n d : ℕ} (p : ScalarHomogeneousPolynomial n d) :
    scalarHomogeneousProjection n d p.1 = p := by
  apply Subtype.ext
  exact MvPolynomial.homogeneousComponent_eq_self p.2

/-- Tensor the homogeneous scalar projection with the identity on Clifford
coefficients. -/
def homogeneousCliffordRetraction (n d : ℕ) :
    CliffordPolynomial n →ₗ[EuclideanCliffordAlgebra n]
      HomogeneousCliffordTensor n d :=
  TensorProduct.AlgebraTensorModule.lTensor
    (EuclideanCliffordAlgebra n)
    (EuclideanCliffordAlgebra n)
    (scalarHomogeneousProjection n d)

/-- The tensor retraction is a left inverse to homogeneous inclusion. -/
@[simp]
theorem homogeneousCliffordRetraction_inclusion
    {n d : ℕ} (z : HomogeneousCliffordTensor n d) :
    homogeneousCliffordRetraction n d (homogeneousCliffordInclusion n d z) = z := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
      simp only [map_add, hx, hy]
  | tmul a p =>
      rw [homogeneousCliffordInclusion_tmul]
      change a ⊗ₜ[ℝ] scalarHomogeneousProjection n d p.1 = a ⊗ₜ[ℝ] p
      rw [scalarHomogeneousProjection_subtype]

/-- Homogeneous Clifford inclusion is injective. -/
theorem homogeneousCliffordInclusion_injective
    (n d : ℕ) :
    Function.Injective (homogeneousCliffordInclusion n d) :=
  Function.LeftInverse.injective
    (fun z => homogeneousCliffordRetraction_inclusion (n := n) (d := d) z)

/-- The tensor presentation is linearly equivalent over the Clifford algebra
to the homogeneous Clifford-polynomial submodule, which is defined as its
range. -/
noncomputable def homogeneousCliffordTensorEquiv (n d : ℕ) :
    HomogeneousCliffordTensor n d ≃ₗ[EuclideanCliffordAlgebra n]
      HomogeneousCliffordPolynomial n d :=
  LinearEquiv.ofInjective (homogeneousCliffordInclusion n d)
    (homogeneousCliffordInclusion_injective n d)

/-- The same equivalence with scalars restricted to `ℝ`. -/
noncomputable def homogeneousCliffordTensorRealEquiv (n d : ℕ) :
    HomogeneousCliffordTensor n d ≃ₗ[ℝ]
      HomogeneousCliffordPolynomial n d :=
  (homogeneousCliffordTensorEquiv n d).restrictScalars ℝ

/-- Explicit real basis of degree-`d` homogeneous Clifford-valued boundary
polynomials. -/
noncomputable def homogeneousCliffordMonomialBasis (n d : ℕ) :
    Module.Basis (Finset (Fin n) × HomogeneousExponent n d) ℝ
      (HomogeneousCliffordPolynomial n d) :=
  (homogeneousCliffordTensorMonomialBasis n d).map
    (homogeneousCliffordTensorRealEquiv n d)

/-- A homogeneous Clifford basis vector is the corresponding Clifford basis
coefficient times the degree-`d` scalar monomial. -/
@[simp]
theorem homogeneousCliffordMonomialBasis_apply
    {n d : ℕ} (s : Finset (Fin n)) (a : HomogeneousExponent n d) :
    (homogeneousCliffordMonomialBasis n d (s, a)).1 =
      CliffordPolynomial.tmul
        (euclideanCliffordBasis n s)
        (MvPolynomial.monomial a.1 1) := by
  rw [homogeneousCliffordMonomialBasis, Module.Basis.map_apply]
  change
    (homogeneousCliffordInclusion n d
      (homogeneousCliffordTensorMonomialBasis n d (s, a))) = _
  rw [homogeneousCliffordTensorMonomialBasis_apply,
    homogeneousCliffordInclusion_tmul]

/-- Each fixed-degree homogeneous Clifford boundary space is finite-dimensional. -/
noncomputable instance homogeneousCliffordPolynomialModuleFinite (n d : ℕ) :
    Module.Finite ℝ (HomogeneousCliffordPolynomial n d) :=
  Module.Finite.of_basis (homogeneousCliffordMonomialBasis n d)

/-- The real dimension of the degree-`d` homogeneous Clifford boundary space
is the cardinality of its explicit Clifford-monomial index set. -/
@[simp]
theorem finrank_homogeneousCliffordPolynomial (n d : ℕ) :
    Module.finrank ℝ (HomogeneousCliffordPolynomial n d) =
      Nat.card (Finset (Fin n) × HomogeneousExponent n d) := by
  rw [Module.finrank_eq_nat_card_basis (homogeneousCliffordMonomialBasis n d)]

end CliffordAnalysis
