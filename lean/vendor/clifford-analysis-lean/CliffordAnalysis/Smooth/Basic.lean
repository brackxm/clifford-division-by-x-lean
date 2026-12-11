/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Euclidean.Basis

/-!
# Smooth Euclidean Clifford-valued functions

The Clifford algebra used by this project is deliberately algebraic and carries no
chosen analytic norm.  For smooth analysis we therefore transport through the finite
real basis `euclideanCliffordBasis` to the finite Pi-space
`Finset (Fin n) → ℝ`, which has its canonical normed-space structure.

Thus a Clifford-valued map is called smooth precisely when its coordinate map in this
basis is `C^∞`, and `C^k` precisely when that coordinate map is `C^k`.  No arbitrary norm is
introduced on the Clifford algebra itself.

The coordinate model `EuclideanPoint n` of `ℝⁿ`, the Euclidean norm `|x|` and the Gaussian
`e^{−|x|²/2}` are Clifford-free: `ClassicalAnalysis/Sphere/EuclideanPoint.lean`.
-/

@[expose] public section

open scoped ContDiff
open ClassicalAnalysis

noncomputable section

namespace CliffordAnalysis

/-- Finite real coordinate space of the canonical Euclidean Clifford basis. -/
abbrev EuclideanCliffordCoordinates (n : ℕ) := Finset (Fin n) → ℝ

/-- The canonical real-linear coordinate equivalence for the Euclidean Clifford algebra. -/
def euclideanCliffordCoordinateEquiv (n : ℕ) :
    EuclideanCliffordAlgebra n ≃ₗ[ℝ] EuclideanCliffordCoordinates n :=
  (euclideanCliffordBasis n).repr ≪≫ₗ
    Finsupp.linearEquivFunOnFinite ℝ ℝ (Finset (Fin n))

/-- The coordinates of a basis element. -/
theorem euclideanCliffordCoordinateEquiv_basis_apply {n : ℕ} (S T : Finset (Fin n)) :
    euclideanCliffordCoordinateEquiv n (euclideanCliffordBasis n S) T =
      if S = T then 1 else 0 := by
  simp [euclideanCliffordCoordinateEquiv, Finsupp.single_apply]

/-- The coordinates of `1`: `e_∅`. -/
theorem euclideanCliffordCoordinateEquiv_one (n : ℕ) :
    euclideanCliffordCoordinateEquiv n 1 = Pi.single ∅ 1 := by
  classical
  rw [← euclideanCliffordBasis_empty]
  funext s
  rw [show euclideanCliffordCoordinateEquiv n (euclideanCliffordBasis n ∅) s =
      (euclideanCliffordBasis n).repr (euclideanCliffordBasis n ∅) s from rfl, Module.Basis.repr_self,
    Finsupp.single_apply, Pi.single_apply]
  simp [eq_comm]

/-- `𝔈⁻¹ v = ∑_A v_A e_A`. -/
theorem euclideanCliffordCoordinateEquiv_symm_apply_eq_sum {n : ℕ} (v : EuclideanCliffordCoordinates n) :
    (euclideanCliffordCoordinateEquiv n).symm v = ∑ A, v A • euclideanCliffordBasis n A := by
  apply (euclideanCliffordCoordinateEquiv n).injective
  rw [LinearEquiv.apply_symm_apply, map_sum]
  funext D
  simp [euclideanCliffordCoordinateEquiv, Pi.single_apply]

/-- `a = ∑_A a_A e_A`. -/
theorem sum_coord_smul_euclideanCliffordMonomial {n : ℕ} (a : EuclideanCliffordAlgebra n) :
    ∑ A, euclideanCliffordCoordinateEquiv n a A • euclideanCliffordMonomial n A = a := by
  conv_rhs => rw [← (euclideanCliffordBasis n).sum_repr a]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [euclideanCliffordBasis_eq_monomial]
  rfl

/-- The vector `y ∈ ℝⁿ` as an element of the Clifford algebra, in coordinates, as a continuous
linear map. -/
def ckVectorCoordCLM (n : ℕ) : EuclideanPoint n →L[ℝ] EuclideanCliffordCoordinates n :=
  LinearMap.toContinuousLinearMap
    ((euclideanCliffordCoordinateEquiv n).toLinearMap ∘ₗ
      CliffordAlgebra.ι (euclideanQuadraticForm n))

theorem ckVectorCoordCLM_apply {n : ℕ} (y : EuclideanPoint n) :
    ckVectorCoordCLM n y =
      euclideanCliffordCoordinateEquiv n (CliffordAlgebra.ι (euclideanQuadraticForm n) y) := rfl

/-- A Clifford-valued Euclidean function is smooth when its canonical finite coordinate
representation is smooth. -/
def CliffordSmooth {n : ℕ}
    (f : EuclideanPoint n → EuclideanCliffordAlgebra n) : Prop :=
  ContDiff ℝ ∞ (fun x => euclideanCliffordCoordinateEquiv n (f x))

/-- The vector variable `x ↦ x` is smooth. -/
theorem cliffordSmooth_ι {n : ℕ} :
    CliffordSmooth fun x : EuclideanPoint n => CliffordAlgebra.ι (euclideanQuadraticForm n) x :=
  (ckVectorCoordCLM n).contDiff

/-- A Clifford-valued Euclidean function is `C^k` when its canonical finite coordinate
representation is `C^k`.  This is `CliffordSmooth` at finite regularity: the classical
statements of Clairaut's theorem and of `D² = -Δ` are `C²` statements, and they are proved at
that regularity (`smoothPartial_comm_of_cliffordContDiff`, `smoothDirac_sq_of_cliffordContDiff`). -/
def CliffordContDiff {n : ℕ} (k : ℕ)
    (f : EuclideanPoint n → EuclideanCliffordAlgebra n) : Prop :=
  ContDiff ℝ k (fun x => euclideanCliffordCoordinateEquiv n (f x))

/-- The type of smooth Euclidean Clifford-valued functions, with smoothness understood
through the canonical finite Clifford basis. -/
def SmoothCliffordFunction (n : ℕ) :=
  {f : EuclideanPoint n → EuclideanCliffordAlgebra n // CliffordSmooth f}

/-! ## The Euclidean norm in the Clifford algebra -/

/-- The Euclidean quadratic form of `Cl_{0,n}` is `−|x|²`. -/
theorem euclideanQuadraticForm_apply {n : ℕ} (x : EuclideanPoint n) :
    euclideanQuadraticForm n x = -euclideanNormSq x :=
  euclideanQuadraticForm_eq_neg_sum x

/-- **`x² = −|x|²`** in `Cl_{0,n}`. -/
theorem ι_mul_ι_self {n : ℕ} (x : EuclideanPoint n) :
    CliffordAlgebra.ι (euclideanQuadraticForm n) x * CliffordAlgebra.ι (euclideanQuadraticForm n) x =
      (-euclideanNormSq x) • (1 : EuclideanCliffordAlgebra n) := by
  rw [CliffordAlgebra.ι_sq_scalar, euclideanQuadraticForm_apply, Algebra.algebraMap_eq_smul_one]

/-- **`x^{2i} = (−|x|²)ⁱ`** in `Cl_{0,n}`. -/
theorem ι_pow_two_mul_eq_algebraMap {n : ℕ} (x : EuclideanPoint n) (i : ℕ) :
    CliffordAlgebra.ι (euclideanQuadraticForm n) x ^ (2 * i) =
      algebraMap ℝ (EuclideanCliffordAlgebra n) ((-euclideanNormSq x) ^ i) := by
  rw [pow_mul, sq, ι_mul_ι_self, ← Algebra.algebraMap_eq_smul_one, ← map_pow]

end CliffordAnalysis

