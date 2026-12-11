/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module
public import ClassicalAnalysis.Sphere.EuclideanPoint
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Coordinate derivatives and real polynomials as functions on `ℝⁿ`

The `i`-th coordinate derivative `smoothScalarPartial i f` of a real function on `EuclideanPoint n`
(the derivative along the coordinate line), the word `multiIndexWord β` of a multi-index, the
commutation of the formal partial derivatives of real polynomials (`mvPolynomial_pderiv_comm`, over
any set of variables), and the realization `scalarPolynomialRealize n p = (x ↦ p(x))` of a real
polynomial as a smooth function, whose coordinate derivatives are the realizations of the formal ones
(`smoothScalarPartial_scalarPolynomialRealize`).  Split out of `CliffordAnalysis/Smooth/Derivative.lean`,
`Smooth/PolynomialRealization.lean` and `Polynomial/Derivative.lean` on 2026-12-02 (decision D26).
-/

@[expose] public section

noncomputable section

open scoped ContDiff

namespace ClassicalAnalysis

/-- Formal partial derivatives of scalar multivariate polynomials commute, over any set of
variables.  Stated for an arbitrary `σ` because the CK layer needs it on `Option (Fin n)`
(`ckPartialDerivative_comm_apply`); mathlib has no such lemma. -/
theorem mvPolynomial_pderiv_comm
    {σ : Type*} (i j : σ) (p : MvPolynomial σ ℝ) :
    MvPolynomial.pderiv i (MvPolynomial.pderiv j p) =
      MvPolynomial.pderiv j (MvPolynomial.pderiv i p) := by
  classical
  by_cases hij : i = j
  · subst j
    rfl
  ext m
  simp [MvPolynomial.coeff_pderiv, hij, Ne.symm hij,
    add_comm, add_left_comm, mul_comm, mul_left_comm]

/-- The `i`th coordinate derivative of a scalar-valued Euclidean function. -/
def smoothScalarPartial {n : ℕ} (i : Fin n)
    (f : EuclideanPoint n → ℝ) : EuclideanPoint n → ℝ :=
  fun x => deriv (fun t : ℝ => f (Function.update x i t)) (x i)

/-- The word `0^{β₀} 1^{β₁} ⋯ (m−1)^{β_{m−1}}` of a multi-index `β ∈ ℕ^m`. -/
def multiIndexWord {m : ℕ} (β : Fin m → ℕ) : List (Fin m) :=
  (List.finRange m).flatMap fun i => List.replicate (β i) i

/-- The word of `β` has length `|β| = ∑ᵢ βᵢ`. -/
theorem length_multiIndexWord {m : ℕ} (β : Fin m → ℕ) :
    (multiIndexWord β).length = ∑ i, β i := by
  rw [multiIndexWord, List.length_flatMap, Fin.sum_univ_def]
  simp only [List.length_replicate]

/-- Realize a real multivariate polynomial as its Euclidean evaluation function. -/
def scalarPolynomialRealize (n : ℕ) :
    MvPolynomial (Fin n) ℝ →ₗ[ℝ] (EuclideanPoint n → ℝ) where
  toFun p := fun x => MvPolynomial.eval x p
  map_add' p q := by
    funext x
    simp
  map_smul' c p := by
    funext x
    simp [MvPolynomial.smul_eq_C_mul]

/-- Value of scalar polynomial realization; true by `rfl`, since `scalarPolynomialRealize`
is *defined* by this formula. -/
@[simp]
theorem scalarPolynomialRealize_apply
    {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (x : EuclideanPoint n) :
    scalarPolynomialRealize n p x = MvPolynomial.eval x p :=
  rfl

/-- Along the `v`-th coordinate line, evaluation of a real polynomial in any set of variables has
the derivative obtained by evaluating the formal partial derivative. -/
theorem mvPolynomial_hasDerivAt_update {σ : Type*} [DecidableEq σ] (q : MvPolynomial σ ℝ)
    (v : σ) (y : σ → ℝ) :
    HasDerivAt (fun t : ℝ => MvPolynomial.eval (Function.update y v t) q)
      (MvPolynomial.eval y (MvPolynomial.pderiv v q)) (y v) := by
  induction q using MvPolynomial.induction_on with
  | C a =>
      convert! (hasDerivAt_const (y v) a) using 1 <;> simp
  | add p q hp hq =>
      convert! hp.add hq using 1
      · funext t
        simp
      · simp
  | mul_X p w hp =>
      by_cases hwv : w = v
      · subst w
        convert! hp.mul (hasDerivAt_id (𝕜 := ℝ) (y v)) using 1
        · funext t
          simp
        · simp [add_comm, mul_comm]
      · convert! hp.mul (hasDerivAt_const (y v) (y w)) using 1
        · funext t
          simp [hwv]
        · simp [hwv, mul_comm]

/-- Coordinate differentiation commutes with scalar polynomial realization. -/
theorem smoothScalarPartial_scalarPolynomialRealize
    {n : ℕ} (i : Fin n) (p : MvPolynomial (Fin n) ℝ) :
    smoothScalarPartial i (scalarPolynomialRealize n p) =
      scalarPolynomialRealize n (MvPolynomial.pderiv i p) := by
  funext x
  exact (mvPolynomial_hasDerivAt_update p i x).deriv

/-- Every scalar polynomial realization is smooth. -/
theorem scalarPolynomialRealize_contDiff
    {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    ContDiff ℝ ∞ (scalarPolynomialRealize n p) := by
  change ContDiff ℝ ∞ (fun x : EuclideanPoint n => MvPolynomial.eval x p)
  induction p using MvPolynomial.induction_on with
  | C a =>
      convert! (contDiff_const : ContDiff ℝ ∞ (fun _ : EuclideanPoint n => a)) using 1 ; simp
  | add p q hp hq =>
      convert! hp.add hq using 1 ; simp
  | mul_X p j hp =>
      convert! hp.mul (contDiff_apply ℝ (fun _ => ℝ) j) using 1 ; simp

end ClassicalAnalysis
