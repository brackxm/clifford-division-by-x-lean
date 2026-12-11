/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Polynomial.Position
public import ClassicalAnalysis.Sphere.LinearSubstitution

/-!
# Linear changes of variables, and the chain rule

Precomposition of a polynomial with a linear change of variables `x ↦ A x` is what a group
action on polynomials is built from: this file builds the reflections on it, and
`Polynomial/SpinAction.lean` the `Spin` action.  This file supplies the substitution and the one fact that
makes it useful, the chain rule

`∂ᵢ (p ∘ A) = ∑ⱼ Aⱼᵢ (∂ⱼ p) ∘ A`.

mathlib has `MvPolynomial.aeval` and `pderiv`, and `pderiv_rename` for a *renaming* of
variables, but no chain rule for a general substitution; the real one (`scalarLinearSubst`,
`pderiv_scalarLinearSubst`, `matrixMul`, `reflectionMatrix`) is
`ClassicalAnalysis/Sphere/LinearSubstitution.lean`, and the Clifford-valued statements here are the
scalar ones tensored with `Cl_{0,n}`.

The matrix convention is `(A x)ⱼ = ∑ₖ Aⱼₖ xₖ`, so `scalarLinearSubst A (X j) = ∑ₖ Aⱼₖ X ₖ` and
the chain rule carries the **transpose** of `A`, as it must.

What this buys, in the second half of the file: substitutions compose
(`scalarLinearSubst_comp`), the sandwich `w eⱼ w` is the reflection in `w^⊥` for a unit `w`
(`cliffordSandwich_standardBasisVector`, derived rather than copied, since the sign is
convention-dependent), and therefore

* `D (R_w f) = −R_w (D f)` with `R_w f (x) = w f(w x w)`, so reflections preserve monogenicity
  ([DSS92, II.1.9.1, p. 201]);
* an even product of reflections commutes with **both** `D` and `X`
  ([DSS92, II.1.12.2, Prop. 1, p. 221]: `[D, L(s)] = [X, L(s)] = 0`), and preserves
  monogenicity — the `Spin` action, for `s = v w` obtained as a composite of two reflections,
  with `reverse (v w) = w v` giving the source's `L(s) f(x) = s f(s̄ x s)`;
* any product of reflections preserves monogenicity (`polynomialMonogenic_polynomialReflectionList`).

Both halves of the source's Proposition 1 are here: `X (f ∘ A) = ∑ⱼ eⱼ ∑ₖ Aⱼₖ xₖ (f ∘ A)` is
`cliffordLinearSubst_polynomialPosition`, and the reflection case
`X (R_w f) = −R_w (X f)` mirrors the `D` one.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

open ClassicalAnalysis

namespace CliffordAnalysis

open MvPolynomial

variable {n : ℕ}

/-! ## Clifford-valued substitution -/

/-- Linear change of variables on a Clifford-valued polynomial: the scalar substitution on the
polynomial factor, the Clifford coefficient untouched. -/
def cliffordLinearSubst (A : Fin n → Fin n → ℝ) :
    CliffordPolynomial n →ₗ[EuclideanCliffordAlgebra n] CliffordPolynomial n :=
  TensorProduct.AlgebraTensorModule.lTensor
    (EuclideanCliffordAlgebra n) (EuclideanCliffordAlgebra n)
    ((scalarLinearSubst A).toLinearMap)

@[simp]
theorem cliffordLinearSubst_tmul (A : Fin n → Fin n → ℝ) (a : EuclideanCliffordAlgebra n)
    (p : MvPolynomial (Fin n) ℝ) :
    cliffordLinearSubst A (CliffordPolynomial.tmul a p) =
      CliffordPolynomial.tmul a (scalarLinearSubst A p) :=
  rfl

/-- **The chain rule on Clifford polynomials**: `∂ᵢ (f ∘ A) = ∑ⱼ Aⱼᵢ ((∂ⱼ f) ∘ A)`. -/
theorem polynomialPartialDerivative_cliffordLinearSubst (A : Fin n → Fin n → ℝ) (i : Fin n)
    (f : CliffordPolynomial n) :
    polynomialPartialDerivative i (cliffordLinearSubst A f) =
      ∑ j, A j i • cliffordLinearSubst A (polynomialPartialDerivative j f) := by
  induction f using TensorProduct.inductionOn with
  | tmul a p =>
      change polynomialPartialDerivative i
        (cliffordLinearSubst A (CliffordPolynomial.tmul a p)) = _
      rw [cliffordLinearSubst_tmul, polynomialPartialDerivative_tmul,
        pderiv_scalarLinearSubst]
      let T : MvPolynomial (Fin n) ℝ →ₗ[ℝ] CliffordPolynomial n :=
        TensorProduct.mk ℝ (EuclideanCliffordAlgebra n) (MvPolynomial (Fin n) ℝ) a
      change T (∑ j, C (A j i) * scalarLinearSubst A (MvPolynomial.pderiv j p)) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      change CliffordPolynomial.tmul a (C (A j i) * scalarLinearSubst A (pderiv j p)) =
        A j i • cliffordLinearSubst A
          (polynomialPartialDerivative j (CliffordPolynomial.tmul a p))
      rw [polynomialPartialDerivative_tmul, cliffordLinearSubst_tmul,
        show C (A j i) * scalarLinearSubst A (pderiv j p) =
          A j i • scalarLinearSubst A (pderiv j p) from by
            rw [MvPolynomial.smul_eq_C_mul]]
      exact map_smul (TensorProduct.mk ℝ (EuclideanCliffordAlgebra n)
        (MvPolynomial (Fin n) ℝ) a) (A j i) (scalarLinearSubst A (pderiv j p))
  | add f g hf hg =>
      rw [map_add, map_add, hf, hg, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by
        rw [map_add (polynomialPartialDerivative (n := n) j), map_add (cliffordLinearSubst A),
          smul_add]

/-- **The Dirac operator under a linear change of variables**:
`D (f ∘ A) = ∑ⱼ (∑ᵢ Aⱼᵢ eᵢ) ((∂ⱼ f) ∘ A)`.  For an orthogonal `A` the inner sum is a Clifford
vector of unit square, which is what makes reflections act on monogenics. -/
theorem polynomialDirac_cliffordLinearSubst (A : Fin n → Fin n → ℝ) (f : CliffordPolynomial n) :
    polynomialDirac (cliffordLinearSubst A f) =
      ∑ j, (∑ i, A j i • CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i)) •
        cliffordLinearSubst A (polynomialPartialDerivative j f) := by
  rw [polynomialDirac_eq_sum]
  simp only [polynomialPartialDerivative_cliffordLinearSubst, Finset.smul_sum]
  rw [show (∑ i, ∑ j, CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) •
        A j i • cliffordLinearSubst A (polynomialPartialDerivative j f)) =
      ∑ j, ∑ i, CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) •
        A j i • cliffordLinearSubst A (polynomialPartialDerivative j f) from Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_comm, smul_assoc]

/-! ## Composing substitutions -/

theorem cliffordLinearSubst_comp (A B : Fin n → Fin n → ℝ) (f : CliffordPolynomial n) :
    cliffordLinearSubst B (cliffordLinearSubst A f) = cliffordLinearSubst (matrixMul A B) f := by
  induction f using TensorProduct.inductionOn with
  | tmul a p =>
      change cliffordLinearSubst B (cliffordLinearSubst A (CliffordPolynomial.tmul a p)) = _
      rw [cliffordLinearSubst_tmul, cliffordLinearSubst_tmul, cliffordLinearSubst_tmul,
        scalarLinearSubst_comp]
  | add f g hf hg =>
      rw [map_add (cliffordLinearSubst A), map_add (cliffordLinearSubst B), hf, hg,
        map_add (cliffordLinearSubst (matrixMul A B))]

/-! ## The position operator under a substitution -/

/-- Coordinate multiplication under a substitution: `(xⱼ p) ∘ A = ∑ₖ Aⱼₖ xₖ (p ∘ A)`, since the
substitution is an algebra map. -/
theorem cliffordLinearSubst_coordinateMultiplication (A : Fin n → Fin n → ℝ) (j : Fin n)
    (f : CliffordPolynomial n) :
    cliffordLinearSubst A (polynomialCoordinateMultiplication j f) =
      ∑ k, A j k • polynomialCoordinateMultiplication k (cliffordLinearSubst A f) := by
  induction f using TensorProduct.inductionOn with
  | tmul a p =>
      change cliffordLinearSubst A
        (polynomialCoordinateMultiplication j (CliffordPolynomial.tmul a p)) = _
      rw [polynomialCoordinateMultiplication_tmul, cliffordLinearSubst_tmul, map_mul,
        scalarLinearSubst_X]
      let T : MvPolynomial (Fin n) ℝ →ₗ[ℝ] CliffordPolynomial n :=
        TensorProduct.mk ℝ (EuclideanCliffordAlgebra n) (MvPolynomial (Fin n) ℝ) a
      change T ((∑ k, C (A j k) * X k) * scalarLinearSubst A p) = _
      rw [Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      change CliffordPolynomial.tmul a (C (A j k) * X k * scalarLinearSubst A p) =
        A j k • polynomialCoordinateMultiplication k
          (cliffordLinearSubst A (CliffordPolynomial.tmul a p))
      rw [cliffordLinearSubst_tmul, polynomialCoordinateMultiplication_tmul,
        mul_assoc, ← MvPolynomial.smul_eq_C_mul]
      exact map_smul T (A j k) (X k * scalarLinearSubst A p)
  | add f g hf hg =>
      rw [map_add (polynomialCoordinateMultiplication (n := n) j),
        map_add (cliffordLinearSubst A), hf, hg, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by
        rw [map_add (cliffordLinearSubst A),
          map_add (polynomialCoordinateMultiplication (n := n) k), smul_add]

/-- **The position operator under a substitution**: `(X f) ∘ A = ∑ⱼ eⱼ ∑ₖ Aⱼₖ xₖ (f ∘ A)`. -/
theorem cliffordLinearSubst_polynomialPosition (A : Fin n → Fin n → ℝ)
    (f : CliffordPolynomial n) :
    cliffordLinearSubst A (polynomialPosition f) =
      ∑ j, euclideanCliffordGenerator j •
        ∑ k, A j k • polynomialCoordinateMultiplication k (cliffordLinearSubst A f) := by
  rw [polynomialPosition_eq_sum, map_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [map_smul, cliffordLinearSubst_coordinateMultiplication]

/-! ## Reflections -/

/-- A unit vector squares to `−1`: `Q(w) = −∑ wₖ² = −1`. -/
theorem ι_mul_ι_self_of_unit {w : Fin n → ℝ} (hw : ∑ k, w k ^ 2 = 1) :
    CliffordAlgebra.ι (euclideanQuadraticForm n) w *
      CliffordAlgebra.ι (euclideanQuadraticForm n) w = -1 := by
  rw [CliffordAlgebra.ι_sq_scalar, euclideanQuadraticForm_eq_neg_sum, hw, map_neg, map_one]

/-- The polar form against a basis vector: `polar Q w eⱼ = −2wⱼ`. -/
theorem polar_euclideanQuadraticForm_standardBasisVector (w : Fin n → ℝ) (j : Fin n) :
    QuadraticMap.polar (euclideanQuadraticForm n) w (standardBasisVector j) = -2 * w j := by
  classical
  have hsum : ∑ k, (w + standardBasisVector (n := n) j) k ^ 2 =
      (∑ k, w k ^ 2) + 2 * w j + 1 := by
    have hstep : ∀ k ∈ (Finset.univ : Finset (Fin n)),
        (w + standardBasisVector (n := n) j) k ^ 2 =
          w k ^ 2 + 2 * (w k * (if j = k then (1 : ℝ) else 0)) +
            (if j = k then (1 : ℝ) else 0) ^ 2 := by
      intro k _
      by_cases h : j = k
      · subst h
        simp only [Pi.add_apply, standardBasisVector, Pi.single_apply]
        ring
      · simp only [Pi.add_apply, standardBasisVector, Pi.single_apply, h, Ne.symm h, ite_false]
        ring
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp [Finset.sum_ite_eq, mul_comm, eq_comm]
  rw [QuadraticMap.polar, euclideanQuadraticForm_eq_neg_sum, euclideanQuadraticForm_eq_neg_sum,
    euclideanQuadraticForm_eq_neg_sum, hsum]
  have hj : ∑ k, standardBasisVector (n := n) j k ^ 2 = 1 := by
    simp [standardBasisVector, Pi.single_apply]
  rw [hj]
  ring

/-- **The Clifford sandwich is the reflection**: for a unit `w`,
`w eⱼ w = ∑ᵢ (reflectionMatrix w)ⱼᵢ eᵢ`, i.e. `w eⱼ w = eⱼ − 2wⱼ w`. -/
theorem cliffordSandwich_standardBasisVector {w : Fin n → ℝ} (hw : ∑ k, w k ^ 2 = 1) (j : Fin n) :
    CliffordAlgebra.ι (euclideanQuadraticForm n) w *
        CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector j) *
        CliffordAlgebra.ι (euclideanQuadraticForm n) w =
      ∑ i, reflectionMatrix w j i •
        CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) := by
  classical
  have hsq := ι_mul_ι_self_of_unit hw
  have hswap := CliffordAlgebra.ι_mul_ι_add_swap (Q := euclideanQuadraticForm n) w
    (standardBasisVector j)
  rw [polar_euclideanQuadraticForm_standardBasisVector] at hswap
  have hleft : CliffordAlgebra.ι (euclideanQuadraticForm n) w *
      CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector j) =
      -(CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector j) *
        CliffordAlgebra.ι (euclideanQuadraticForm n) w) +
      algebraMap ℝ (CliffordAlgebra (euclideanQuadraticForm n)) (-2 * w j) := by
    rw [← hswap]; abel
  have hbasis : w = ∑ i, w i • standardBasisVector (n := n) i := by
    funext k
    simp [standardBasisVector, Pi.single_apply, Finset.sum_ite_eq]
  have hexp : CliffordAlgebra.ι (euclideanQuadraticForm n) w =
      ∑ i, w i • CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) := by
    conv_lhs => rw [hbasis]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  have hRHS : ∑ i, reflectionMatrix w j i •
      CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) =
      CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector j) -
        (2 * w j) • CliffordAlgebra.ι (euclideanQuadraticForm n) w := by
    simp only [reflectionMatrix, sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul, one_smul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, hexp, Finset.smul_sum, smul_smul]
  rw [hleft, add_mul, neg_mul, mul_assoc, hsq, hRHS, Algebra.smul_def,
    show (-2 : ℝ) * w j = -(2 * w j) by ring, map_neg, neg_mul, mul_neg_one, neg_neg]
  rw [sub_eq_add_neg]

/-- The contraction a reflection needs, one row at a time: `∑ᵢ (A_w)ⱼᵢ eᵢ w = −w eⱼ` for a unit
`w`.  It is the whole Clifford-algebra content of `D (R_w f) = −R_w (D f)`, on polynomials and
on smooth functions alike. -/
theorem sum_reflectionMatrix_smul_ι_mul {w : Fin n → ℝ} (hw : ∑ k, w k ^ 2 = 1) (j : Fin n) :
    (∑ i, reflectionMatrix w j i •
        (CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) *
          CliffordAlgebra.ι (euclideanQuadraticForm n) w)) =
      -(CliffordAlgebra.ι (euclideanQuadraticForm n) w *
        CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector j)) := by
  rw [show (∑ i, reflectionMatrix w j i •
        (CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) *
          CliffordAlgebra.ι (euclideanQuadraticForm n) w)) =
      (∑ i, reflectionMatrix w j i •
        CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i)) *
        CliffordAlgebra.ι (euclideanQuadraticForm n) w from by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => (smul_mul_assoc _ _ _).symm,
    ← cliffordSandwich_standardBasisVector hw j, mul_assoc, mul_assoc, ι_mul_ι_self_of_unit hw,
    mul_neg_one, mul_neg]

/-- The reflection of a Clifford polynomial in the hyperplane `w^⊥`:
`R_w f (x) = w f(w x w)` ([DSS92, II.1.9.1, p. 201]). -/
def polynomialReflection (w : Fin n → ℝ) (f : CliffordPolynomial n) : CliffordPolynomial n :=
  CliffordAlgebra.ι (euclideanQuadraticForm n) w • cliffordLinearSubst (reflectionMatrix w) f

/-- **The Dirac operator under a reflection**: `D (R_w f) = −R_w (D f)` for a unit `w`. -/
theorem polynomialDirac_polynomialReflection {w : Fin n → ℝ} (hw : ∑ k, w k ^ 2 = 1)
    (f : CliffordPolynomial n) :
    polynomialDirac (polynomialReflection w f) =
      -polynomialReflection w (polynomialDirac f) := by
  classical
  simp only [polynomialReflection]
  rw [polynomialDirac_eq_sum, polynomialDirac_eq_sum]
  have hterm : ∀ i : Fin n,
      CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) •
        polynomialPartialDerivative i
          (CliffordAlgebra.ι (euclideanQuadraticForm n) w •
            cliffordLinearSubst (reflectionMatrix w) f) =
      ∑ j, reflectionMatrix w j i •
        ((CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) *
          CliffordAlgebra.ι (euclideanQuadraticForm n) w) •
          cliffordLinearSubst (reflectionMatrix w) (polynomialPartialDerivative j f)) := by
    intro i
    rw [map_smul, polynomialPartialDerivative_cliffordLinearSubst, Finset.smul_sum,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_comm (CliffordAlgebra.ι (euclideanQuadraticForm n) w) (reflectionMatrix w j i),
      smul_comm (CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i))
        (reflectionMatrix w j i), mul_smul]
  simp only [hterm]
  rw [Finset.sum_comm]
  rw [show (-(CliffordAlgebra.ι (euclideanQuadraticForm n) w •
      cliffordLinearSubst (reflectionMatrix w)
        (∑ j, CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector j) •
          polynomialPartialDerivative j f))) =
      ∑ j, -((CliffordAlgebra.ι (euclideanQuadraticForm n) w *
        CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector j)) •
          cliffordLinearSubst (reflectionMatrix w) (polynomialPartialDerivative j f)) from by
    rw [map_sum, Finset.smul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, mul_smul]]
  refine Finset.sum_congr rfl fun j _ => ?_
  calc ∑ i, reflectionMatrix w j i •
        ((CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) *
          CliffordAlgebra.ι (euclideanQuadraticForm n) w) •
          cliffordLinearSubst (reflectionMatrix w) (polynomialPartialDerivative j f))
      = ∑ i, (reflectionMatrix w j i •
        (CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) *
          CliffordAlgebra.ι (euclideanQuadraticForm n) w)) •
          cliffordLinearSubst (reflectionMatrix w) (polynomialPartialDerivative j f) :=
        Finset.sum_congr rfl fun i _ => (smul_assoc _ _ _).symm
    _ = (∑ i, reflectionMatrix w j i •
        (CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) *
          CliffordAlgebra.ι (euclideanQuadraticForm n) w)) •
          cliffordLinearSubst (reflectionMatrix w) (polynomialPartialDerivative j f) :=
        (Finset.sum_smul ..).symm
    _ = _ := by
        rw [sum_reflectionMatrix_smul_ι_mul hw j]
        exact neg_smul (CliffordAlgebra.ι (euclideanQuadraticForm n) w *
          CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector j))
          (cliffordLinearSubst (reflectionMatrix w) (polynomialPartialDerivative j f))

/-- **Reflections preserve monogenicity** ([DSS92, II.1.9.1, p. 201]): if `f` is monogenic and
`w` is a unit vector, then `x ↦ w f(w x w)` is monogenic. -/
theorem polynomialMonogenic_polynomialReflection {w : Fin n → ℝ} (hw : ∑ k, w k ^ 2 = 1)
    {f : CliffordPolynomial n} (hf : PolynomialMonogenic f) :
    PolynomialMonogenic (polynomialReflection w f) := by
  unfold PolynomialMonogenic at hf ⊢
  rw [polynomialDirac_polynomialReflection hw, hf, polynomialReflection, map_zero, smul_zero,
    neg_zero]

/-- A linear substitution fixes the constants, so the reflection of the constant `a` is the
constant `w a`. -/
@[simp]
theorem polynomialReflection_ofClifford (w : Fin n → ℝ) (a : EuclideanCliffordAlgebra n) :
    polynomialReflection w (CliffordPolynomial.ofClifford a) =
      CliffordPolynomial.ofClifford
        (CliffordAlgebra.ι (euclideanQuadraticForm n) w * a) := by
  rw [polynomialReflection, CliffordPolynomial.ofClifford]
  change CliffordAlgebra.ι (euclideanQuadraticForm n) w •
      cliffordLinearSubst (reflectionMatrix w) (CliffordPolynomial.tmul a 1) = _
  rw [cliffordLinearSubst_tmul, map_one]
  rfl

/-- A unit vector is nonzero in the Clifford algebra, since its square is `−1`.  With
`polynomialReflection_ofClifford` this says the reflection is neither the zero map nor the
identity: it sends the monogenic constant `1` to the constant `w`. -/
theorem ι_ne_zero_of_unit {w : Fin n → ℝ} (hw : ∑ k, w k ^ 2 = 1) :
    CliffordAlgebra.ι (euclideanQuadraticForm n) w ≠ 0 := by
  intro hz
  have h := ι_mul_ι_self_of_unit hw
  rw [hz, mul_zero] at h
  have h1 : (1 : EuclideanCliffordAlgebra n) = 0 := neg_eq_zero.mp h.symm
  exact (one_ne_zero : (1 : EuclideanCliffordAlgebra n) ≠ 0) h1

/-- **The position operator under a reflection**: `X (R_w f) = −R_w (X f)` for a unit `w`, the
same anticommutation as for `D`. -/
theorem polynomialPosition_polynomialReflection {w : Fin n → ℝ} (hw : ∑ k, w k ^ 2 = 1)
    (f : CliffordPolynomial n) :
    polynomialPosition (polynomialReflection w f) =
      -polynomialReflection w (polynomialPosition f) := by
  classical
  have hsq := ι_mul_ι_self_of_unit hw
  have hkey : ∀ k : Fin n,
      (∑ j, reflectionMatrix w j k •
        (CliffordAlgebra.ι (euclideanQuadraticForm n) w * euclideanCliffordGenerator j)) =
      -(euclideanCliffordGenerator k *
        CliffordAlgebra.ι (euclideanQuadraticForm n) w) := by
    intro k
    rw [show (∑ j, reflectionMatrix w j k •
          (CliffordAlgebra.ι (euclideanQuadraticForm n) w * euclideanCliffordGenerator j)) =
        CliffordAlgebra.ι (euclideanQuadraticForm n) w *
          ∑ j, reflectionMatrix w k j •
            CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector j) from by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by
        rw [reflectionMatrix_symm, mul_smul_comm]
        rfl,
      ← cliffordSandwich_standardBasisVector hw k, ← mul_assoc, ← mul_assoc, hsq, neg_one_mul,
      neg_mul]
    rfl
  simp only [polynomialReflection]
  have hLHS : polynomialPosition (CliffordAlgebra.ι (euclideanQuadraticForm n) w •
      cliffordLinearSubst (reflectionMatrix w) f) =
      ∑ k, (euclideanCliffordGenerator k *
        CliffordAlgebra.ι (euclideanQuadraticForm n) w) •
        polynomialCoordinateMultiplication k (cliffordLinearSubst (reflectionMatrix w) f) := by
    rw [polynomialPosition_eq_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [map_smul, mul_smul]
  have hRHS : CliffordAlgebra.ι (euclideanQuadraticForm n) w •
      cliffordLinearSubst (reflectionMatrix w) (polynomialPosition f) =
      -∑ k, (euclideanCliffordGenerator k *
        CliffordAlgebra.ι (euclideanQuadraticForm n) w) •
        polynomialCoordinateMultiplication k (cliffordLinearSubst (reflectionMatrix w) f) := by
    rw [cliffordLinearSubst_polynomialPosition, Finset.smul_sum]
    have step : ∀ j : Fin n, CliffordAlgebra.ι (euclideanQuadraticForm n) w •
        (euclideanCliffordGenerator j • ∑ k, reflectionMatrix w j k •
          polynomialCoordinateMultiplication k (cliffordLinearSubst (reflectionMatrix w) f)) =
        ∑ k, reflectionMatrix w j k •
          ((CliffordAlgebra.ι (euclideanQuadraticForm n) w * euclideanCliffordGenerator j) •
            polynomialCoordinateMultiplication k
              (cliffordLinearSubst (reflectionMatrix w) f)) := by
      intro j
      rw [Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_comm (euclideanCliffordGenerator (n := n) j) (reflectionMatrix w j k),
        smul_comm (CliffordAlgebra.ι (euclideanQuadraticForm n) w) (reflectionMatrix w j k),
        mul_smul]
    simp_rw [step]
    rw [show (∑ j, ∑ k, reflectionMatrix w j k •
          ((CliffordAlgebra.ι (euclideanQuadraticForm n) w * euclideanCliffordGenerator j) •
            polynomialCoordinateMultiplication k
              (cliffordLinearSubst (reflectionMatrix w) f))) =
        ∑ k, ∑ j, reflectionMatrix w j k •
          ((CliffordAlgebra.ι (euclideanQuadraticForm n) w * euclideanCliffordGenerator j) •
            polynomialCoordinateMultiplication k
              (cliffordLinearSubst (reflectionMatrix w) f)) from Finset.sum_comm,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    calc ∑ j, reflectionMatrix w j k •
          ((CliffordAlgebra.ι (euclideanQuadraticForm n) w * euclideanCliffordGenerator j) •
            polynomialCoordinateMultiplication k (cliffordLinearSubst (reflectionMatrix w) f))
        = (∑ j, reflectionMatrix w j k •
            (CliffordAlgebra.ι (euclideanQuadraticForm n) w * euclideanCliffordGenerator j)) •
            polynomialCoordinateMultiplication k
              (cliffordLinearSubst (reflectionMatrix w) f) := by
          rw [Finset.sum_smul]
          exact Finset.sum_congr rfl fun j _ => (smul_assoc _ _ _).symm
      _ = _ := by
          rw [hkey k]
          exact neg_smul (euclideanCliffordGenerator (n := n) k *
            CliffordAlgebra.ι (euclideanQuadraticForm n) w)
            (polynomialCoordinateMultiplication k (cliffordLinearSubst (reflectionMatrix w) f))
  rw [hLHS, hRHS, neg_neg]

/-! ## Products of reflections: the `Spin` action -/

/-- Two reflections composed: `R_v (R_w f) = (v w) · (f ∘ A_w A_v)`.  As functions this is
`x ↦ (vw) f((wv) x (vw))`, which is `[DSS92, II.1.9.1, p. 201]`'s `L(s) f(x) = s f(s̄ x s)` for
`s = v w ∈ Spin`, since reversion — which is the conjugation on even elements — reverses the
product: `reverse (v w) = w v`. -/
theorem polynomialReflection_polynomialReflection (v w : Fin n → ℝ) (f : CliffordPolynomial n) :
    polynomialReflection v (polynomialReflection w f) =
      (CliffordAlgebra.ι (euclideanQuadraticForm n) v *
        CliffordAlgebra.ι (euclideanQuadraticForm n) w) •
        cliffordLinearSubst (matrixMul (reflectionMatrix w) (reflectionMatrix v)) f := by
  rw [polynomialReflection, polynomialReflection, map_smul, ← mul_smul,
    cliffordLinearSubst_comp]

/-- **The action of an even product of unit vectors preserves monogenicity** — the `Spin` action
of [DSS92, II.1.9.1, p. 201] for `s = v w`, obtained by composing two reflections. -/
theorem polynomialMonogenic_spinPair {v w : Fin n → ℝ} (hv : ∑ k, v k ^ 2 = 1)
    (hw : ∑ k, w k ^ 2 = 1) {f : CliffordPolynomial n} (hf : PolynomialMonogenic f) :
    PolynomialMonogenic
      ((CliffordAlgebra.ι (euclideanQuadraticForm n) v *
        CliffordAlgebra.ι (euclideanQuadraticForm n) w) •
        cliffordLinearSubst (matrixMul (reflectionMatrix w) (reflectionMatrix v)) f) := by
  rw [← polynomialReflection_polynomialReflection]
  exact polynomialMonogenic_polynomialReflection hv
    (polynomialMonogenic_polynomialReflection hw hf)

/-- **`[D, L(s)] = 0` for `s = v w`** ([DSS92, II.1.12.2, Proposition 1, p. 221]): `D`
*anti*commutes with a single reflection, so it commutes with an even product of them. -/
theorem polynomialDirac_polynomialReflection_pair {v w : Fin n → ℝ} (hv : ∑ k, v k ^ 2 = 1)
    (hw : ∑ k, w k ^ 2 = 1) (f : CliffordPolynomial n) :
    polynomialDirac (polynomialReflection v (polynomialReflection w f)) =
      polynomialReflection v (polynomialReflection w (polynomialDirac f)) := by
  have hneg : ∀ g : CliffordPolynomial n,
      polynomialReflection v (-g) = -polynomialReflection v g := by
    intro g
    rw [polynomialReflection, polynomialReflection, map_neg, smul_neg]
  rw [polynomialDirac_polynomialReflection hv, polynomialDirac_polynomialReflection hw, hneg,
    neg_neg]

/-- **`[X, L(s)] = 0` for `s = v w`** ([DSS92, II.1.12.2, Proposition 1, p. 221]): as with `D`,
`X` anticommutes with a single reflection, so it commutes with an even product.  With
`polynomialDirac_polynomialReflection_pair` this is the whole of that proposition, for the
`Spin` elements obtained as products of two reflections. -/
theorem polynomialPosition_polynomialReflection_pair {v w : Fin n → ℝ} (hv : ∑ k, v k ^ 2 = 1)
    (hw : ∑ k, w k ^ 2 = 1) (f : CliffordPolynomial n) :
    polynomialPosition (polynomialReflection v (polynomialReflection w f)) =
      polynomialReflection v (polynomialReflection w (polynomialPosition f)) := by
  have hneg : ∀ g : CliffordPolynomial n,
      polynomialReflection v (-g) = -polynomialReflection v g := by
    intro g
    rw [polynomialReflection, polynomialReflection, map_neg, smul_neg]
  rw [polynomialPosition_polynomialReflection hv, polynomialPosition_polynomialReflection hw,
    hneg, neg_neg]

/-- An iterated reflection, in the unit vectors of a list (the last one applied first). -/
def polynomialReflectionList (ws : List (Fin n → ℝ)) (f : CliffordPolynomial n) :
    CliffordPolynomial n :=
  ws.foldr polynomialReflection f

@[simp]
theorem polynomialReflectionList_nil (f : CliffordPolynomial n) :
    polynomialReflectionList [] f = f :=
  rfl

@[simp]
theorem polynomialReflectionList_cons (w : Fin n → ℝ) (ws : List (Fin n → ℝ))
    (f : CliffordPolynomial n) :
    polynomialReflectionList (w :: ws) f =
      polynomialReflection w (polynomialReflectionList ws f) :=
  rfl

/-- **Every product of reflections in unit vectors preserves monogenicity.**  With the previous
theorem this is the action of the group generated by the reflections — the `Pin` picture — of
which the even-length products are the `Spin` action. -/
theorem polynomialMonogenic_polynomialReflectionList {ws : List (Fin n → ℝ)}
    (hws : ∀ w ∈ ws, ∑ k, w k ^ 2 = 1) {f : CliffordPolynomial n} (hf : PolynomialMonogenic f) :
    PolynomialMonogenic (polynomialReflectionList ws f) := by
  induction ws with
  | nil => simpa using hf
  | cons w ws ih =>
      rw [polynomialReflectionList_cons]
      exact polynomialMonogenic_polynomialReflection (hws w (List.mem_cons_self ..))
        (ih fun v hv => hws v (List.mem_cons_of_mem w hv))

/-- A linear substitution preserves the homogeneous Clifford polynomials of each degree. -/
theorem cliffordLinearSubst_mem_homogeneous (A : Fin n → Fin n → ℝ) {k : ℕ}
    {f : CliffordPolynomial n} (hf : f ∈ homogeneousCliffordSubmodule n k) :
    cliffordLinearSubst A f ∈ homogeneousCliffordSubmodule n k := by
  obtain ⟨t, rfl⟩ : ∃ t, homogeneousCliffordInclusion n k t = f := hf
  induction t using TensorProduct.inductionOn with
  | tmul a q =>
      rw [homogeneousCliffordInclusion_tmul, cliffordLinearSubst_tmul]
      exact ⟨a ⊗ₜ[ℝ] ⟨ClassicalAnalysis.scalarLinearSubst A q.1, (MvPolynomial.mem_homogeneousSubmodule _ _).2
        (ClassicalAnalysis.isHomogeneous_scalarLinearSubst A ((MvPolynomial.mem_homogeneousSubmodule _ _).1 q.2))⟩,
        rfl⟩
  | add t₁ t₂ h₁ h₂ => rw [map_add, map_add]; exact add_mem h₁ h₂

end CliffordAnalysis
