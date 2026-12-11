/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Polynomial.Homogeneous
public import CliffordAnalysis.Polynomial.Monogenic

/-!
# Dirac operator on homogeneous Clifford polynomials

The polynomial Dirac operator lowers homogeneous degree by one, while the polynomial
Laplacian lowers degree by two. The degree-`k` monogenic piece is packaged as a real
submodule of the full Clifford polynomial space.

## References

For the Fischer decompositions in Euclidean Clifford analysis see [BDS10, eqs. (1)–(4), (6),
(7)], [BCRS89, §1 eq. (1), §2 Proposition and eq. (3)] and [DSS92, II.1.10, pp. 204–207], all
verified. See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

open ClassicalAnalysis

namespace CliffordAnalysis

/-- Left multiplication by a Clifford element, regarded as a real-linear map. -/
def leftCliffordMulRealLinear
    {n : ℕ} (a : EuclideanCliffordAlgebra n) :
    CliffordPolynomial n →ₗ[ℝ] CliffordPolynomial n where
  toFun f := a • f
  map_add' f g := smul_add a f g
  map_smul' r f := by
    exact (smul_comm r a f).symm

/-- The polynomial Dirac operator packaged as a real-linear map. -/
def polynomialDiracLinearMap {n : ℕ} :
    CliffordPolynomial n →ₗ[ℝ] CliffordPolynomial n :=
  ∑ i,
    (leftCliffordMulRealLinear
      (CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i))).comp
      ((polynomialPartialDerivative i).restrictScalars ℝ)

@[simp]
theorem polynomialDiracLinearMap_apply
    {n : ℕ} (f : CliffordPolynomial n) :
    polynomialDiracLinearMap f = polynomialDirac f := by
  classical
  simp [polynomialDiracLinearMap, leftCliffordMulRealLinear, polynomialDirac_eq_sum]

/-- The polynomial Dirac operator lowers homogeneous degree by one. -/
theorem polynomialDirac_mem_homogeneous
    {n k : ℕ} {f : CliffordPolynomial n}
    (hf : f ∈ homogeneousCliffordSubmodule n k) :
    polynomialDirac f ∈ homogeneousCliffordSubmodule n (k - 1) := by
  classical
  rw [polynomialDirac_eq_sum]
  apply Submodule.sum_mem
  intro i hi
  exact (homogeneousCliffordSubmodule n (k - 1)).smul_mem _
    (polynomialPartialDerivative_mem_homogeneous i hf)

/-- The polynomial Laplacian lowers homogeneous degree by two. -/
theorem polynomialLaplacian_mem_homogeneous
    {n k : ℕ} {f : CliffordPolynomial n}
    (hf : f ∈ homogeneousCliffordSubmodule n k) :
    polynomialLaplacian f ∈ homogeneousCliffordSubmodule n (k - 2) := by
  classical
  rw [polynomialLaplacian_eq_sum]
  apply Submodule.sum_mem
  intro i hi
  have h₁ := polynomialPartialDerivative_mem_homogeneous (k := k) i hf
  have h₂ := polynomialPartialDerivative_mem_homogeneous (k := k - 1) i h₁
  simpa [Nat.sub_sub] using h₂

/-- The real submodule of degree-`k` homogeneous monogenic Clifford polynomials. -/
def homogeneousMonogenicSubmodule (n k : ℕ) :
    Submodule ℝ (CliffordPolynomial n) :=
  (homogeneousCliffordSubmodule n k).restrictScalars ℝ ⊓
    LinearMap.ker (polynomialDiracLinearMap (n := n))

/-- Degree-`k` homogeneous monogenic Clifford polynomials. -/
abbrev HomogeneousMonogenicPolynomial (n k : ℕ) :=
  ↥(homogeneousMonogenicSubmodule n k)

/-- Membership unfolding: `homogeneousMonogenicSubmodule n k` is *defined* as the
intersection of the degree-`k` homogeneous piece with `ker D`, and `PolynomialMonogenic`
as `D f = 0`, so the proof only unfolds both definitions. -/
@[simp]
theorem mem_homogeneousMonogenicSubmodule
    {n k : ℕ} (f : CliffordPolynomial n) :
    f ∈ homogeneousMonogenicSubmodule n k ↔
      f ∈ homogeneousCliffordSubmodule n k ∧ PolynomialMonogenic f := by
  simp [homogeneousMonogenicSubmodule, PolynomialMonogenic]

/-- A homogeneous monogenic polynomial is harmonic. -/
theorem homogeneousMonogenic_harmonic
    {n k : ℕ} (f : HomogeneousMonogenicPolynomial n k) :
    PolynomialHarmonic f.1 := by
  exact PolynomialMonogenic.polynomialHarmonic f.1
    ((mem_homogeneousMonogenicSubmodule f.1).mp f.2).2

end CliffordAnalysis
