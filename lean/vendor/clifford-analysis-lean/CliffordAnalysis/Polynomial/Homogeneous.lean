/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Polynomial.Derivative
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import ClassicalAnalysis.PolynomialFischer.Homogeneous

/-!
# Homogeneous Clifford-valued polynomials

The scalar homogeneous piece of degree `k` is mathlib's
`MvPolynomial.homogeneousSubmodule`. Tensoring that submodule with the Euclidean
Clifford algebra gives the corresponding Clifford-valued homogeneous piece.

Formal coordinate differentiation lowers degree by one.
-/

@[expose] public section

noncomputable section

namespace CliffordAnalysis

open ClassicalAnalysis

/-- A tensor presentation of the degree-`k` Clifford-valued homogeneous piece. -/
abbrev HomogeneousCliffordTensor (n k : ℕ) :=
  TensorProduct ℝ (EuclideanCliffordAlgebra n) (ScalarHomogeneousPolynomial n k)

/-- Include a homogeneous Clifford tensor into the full Clifford polynomial space. -/
def homogeneousCliffordInclusion (n k : ℕ) :
    HomogeneousCliffordTensor n k →ₗ[EuclideanCliffordAlgebra n] CliffordPolynomial n :=
  TensorProduct.AlgebraTensorModule.lTensor
    (EuclideanCliffordAlgebra n)
    (EuclideanCliffordAlgebra n)
    (ScalarHomogeneousPolynomial n k).subtype

/-- The degree-`k` homogeneous Clifford-valued polynomial submodule. -/
def homogeneousCliffordSubmodule (n k : ℕ) :
    Submodule (EuclideanCliffordAlgebra n) (CliffordPolynomial n) :=
  LinearMap.range (homogeneousCliffordInclusion n k)

/-- Clifford-valued homogeneous polynomials of degree `k`. -/
abbrev HomogeneousCliffordPolynomial (n k : ℕ) :=
  ↥(homogeneousCliffordSubmodule n k)

/-- Value of the homogeneous inclusion on a pure tensor.  True by `rfl`: the inclusion is
*defined* as `lTensor` of the submodule coercion, which only forgets the homogeneity
proof carried by the scalar factor. -/
@[simp]
theorem homogeneousCliffordInclusion_tmul
    {n k : ℕ}
    (a : EuclideanCliffordAlgebra n)
    (p : ScalarHomogeneousPolynomial n k) :
    homogeneousCliffordInclusion n k (a ⊗ₜ[ℝ] p) =
      CliffordPolynomial.tmul a p.1 := by
  rfl

/-- A pure tensor with homogeneous scalar factor lies in the corresponding homogeneous piece. -/
theorem CliffordPolynomial.tmul_mem_homogeneous
    {n k : ℕ}
    (a : EuclideanCliffordAlgebra n)
    {p : MvPolynomial (Fin n) ℝ}
    (hp : p.IsHomogeneous k) :
    CliffordPolynomial.tmul a p ∈ homogeneousCliffordSubmodule n k := by
  refine ⟨a ⊗ₜ[ℝ] (⟨p, hp⟩ : ScalarHomogeneousPolynomial n k), ?_⟩
  rfl

/-- A scalar homogeneous polynomial remains homogeneous after embedding into Clifford
polynomials. -/
theorem CliffordPolynomial.ofMvPolynomial_mem_homogeneous
    {n k : ℕ}
    {p : MvPolynomial (Fin n) ℝ}
    (hp : p.IsHomogeneous k) :
    CliffordPolynomial.ofMvPolynomial p ∈ homogeneousCliffordSubmodule n k := by
  exact CliffordPolynomial.tmul_mem_homogeneous 1 hp

/-- Constant Clifford coefficients form degree-zero homogeneous polynomials. -/
theorem CliffordPolynomial.ofClifford_mem_degree_zero
    {n : ℕ} (a : EuclideanCliffordAlgebra n) :
    CliffordPolynomial.ofClifford a ∈ homogeneousCliffordSubmodule n 0 := by
  exact CliffordPolynomial.tmul_mem_homogeneous a
    (MvPolynomial.isHomogeneous_one (σ := Fin n) (R := ℝ))

/-- Each coordinate polynomial is homogeneous of degree one. -/
theorem CliffordPolynomial.coordinate_mem_degree_one
    {n : ℕ} (i : Fin n) :
    CliffordPolynomial.coordinate i ∈ homogeneousCliffordSubmodule n 1 := by
  exact CliffordPolynomial.ofMvPolynomial_mem_homogeneous
    (MvPolynomial.isHomogeneous_X (R := ℝ) i)

/-- Scalar partial differentiation restricted to a homogeneous component. -/
def scalarHomogeneousPartialDerivative
    {n k : ℕ} (i : Fin n) :
    ScalarHomogeneousPolynomial n k →ₗ[ℝ]
      ScalarHomogeneousPolynomial n (k - 1) where
  toFun p := ⟨MvPolynomial.pderiv i p.1, p.2.pderiv⟩
  map_add' p q := by
    ext
    simp
  map_smul' r p := by
    ext
    simp

/-- Partial differentiation on the tensor presentation of homogeneous Clifford polynomials. -/
def homogeneousTensorPartialDerivative
    {n k : ℕ} (i : Fin n) :
    HomogeneousCliffordTensor n k →ₗ[EuclideanCliffordAlgebra n]
      HomogeneousCliffordTensor n (k - 1) :=
  TensorProduct.AlgebraTensorModule.lTensor
    (EuclideanCliffordAlgebra n)
    (EuclideanCliffordAlgebra n)
    (scalarHomogeneousPartialDerivative (k := k) i)

/-- Differentiation commutes with the inclusions of homogeneous pieces. -/
theorem polynomialPartialDerivative_comp_homogeneousCliffordInclusion
    {n k : ℕ} (i : Fin n) :
    (polynomialPartialDerivative i).comp (homogeneousCliffordInclusion n k) =
      (homogeneousCliffordInclusion n (k - 1)).comp
        (homogeneousTensorPartialDerivative (k := k) i) := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro a p
  rfl

/-- Coordinate partial differentiation lowers homogeneous degree by one. -/
theorem polynomialPartialDerivative_mem_homogeneous
    {n k : ℕ} (i : Fin n) {f : CliffordPolynomial n}
    (hf : f ∈ homogeneousCliffordSubmodule n k) :
    polynomialPartialDerivative i f ∈ homogeneousCliffordSubmodule n (k - 1) := by
  rcases hf with ⟨z, rfl⟩
  refine ⟨homogeneousTensorPartialDerivative (k := k) i z, ?_⟩
  simpa [LinearMap.comp_apply] using congrArg
    (fun T : HomogeneousCliffordTensor n k →ₗ[EuclideanCliffordAlgebra n] CliffordPolynomial n =>
      T z)
    (polynomialPartialDerivative_comp_homogeneousCliffordInclusion (k := k) i).symm

/-- Partial differentiation as a map between consecutive homogeneous pieces. -/
def homogeneousPartialDerivative
    {n k : ℕ} (i : Fin n) :
    HomogeneousCliffordPolynomial n k →ₗ[EuclideanCliffordAlgebra n]
      HomogeneousCliffordPolynomial n (k - 1) :=
  ((polynomialPartialDerivative i).domRestrict (homogeneousCliffordSubmodule n k)).codRestrict
    (homogeneousCliffordSubmodule n (k - 1))
    (fun f => polynomialPartialDerivative_mem_homogeneous i f.2)

/-- The bundled homogeneous derivative has the unbundled one as its underlying value, by
`rfl`: `homogeneousPartialDerivative` is a `domRestrict`/`codRestrict` of
`polynomialPartialDerivative` and changes no value.  The content is the degree
bookkeeping `polynomialPartialDerivative_mem_homogeneous`, which is what licenses the
`codRestrict`. -/
@[simp]
theorem homogeneousPartialDerivative_apply
    {n k : ℕ} (i : Fin n) (f : HomogeneousCliffordPolynomial n k) :
    (homogeneousPartialDerivative i f).1 = polynomialPartialDerivative i f.1 :=
  rfl

/-- Every coordinate derivative vanishes on the degree-zero homogeneous piece.

Lives here, in the common ancestor of `Polynomial/DiracTermination.lean` and
`Polynomial/RadiusPower.lean`, because both need it: it was previously proved
twice, independently, under two names. -/
theorem polynomialPartialDerivative_eq_zero_of_mem_homogeneous_zero
    {n : ℕ} (i : Fin n) {f : CliffordPolynomial n}
    (hf : f ∈ homogeneousCliffordSubmodule n 0) :
    polynomialPartialDerivative i f = 0 := by
  rcases hf with ⟨z, rfl⟩
  rcases z with z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
      simp only [map_add, hx, hy, add_zero]
  | tmul a p =>
      change polynomialPartialDerivative i
          (homogeneousCliffordInclusion n 0 (a ⊗ₜ[ℝ] p)) = 0
      rw [homogeneousCliffordInclusion_tmul, polynomialPartialDerivative_tmul]
      have hpdeg : p.1.totalDegree = 0 :=
        (MvPolynomial.totalDegree_zero_iff_isHomogeneous (σ := Fin n)).2 p.2
      have hpC : p.1 = MvPolynomial.C (p.1.coeff 0) :=
        (MvPolynomial.totalDegree_eq_zero_iff_eq_C).1 hpdeg
      rw [hpC, MvPolynomial.pderiv_C]
      simp [CliffordPolynomial.tmul]

end CliffordAnalysis
