/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Smooth.CauchyKernel
public import CliffordAnalysis.Smooth.Position
public import CliffordAnalysis.Polynomial.CliffordHermite

/-!
# Rodrigues' formula for the Clifford–Hermite polynomials

[DSS92, III.1.2, pp. 304–305] introduces `D₊ f = e^{−x²/2} ∂ₓ(e^{x²/2} f)` and reads it off
(1.2) as `D₊ = ∂ₓ − x`; the Hermite polynomials `H_n(P_k) = (−D₊)^n P_k` then satisfy Rodrigues'
formula `H_n(P_k) = e^{−x²/2}(−∂ₓ)^n(e^{x²/2} P_k)` (Theorem 1).  With the library's `x² = −|x|²`,
`e^{x²/2}` is the Gaussian `γ(x) = e^{−|x|²/2}` (`gaussian`).  This file proves both on the smooth
layer:

* `D(γ f) = γ (D f − x f)` wherever `f` is differentiable (`smoothDirac_gaussian_smul`), from
  the product rule `smoothPartial_mul_apply` and `∂ᵢ γ = −xᵢ γ`;
* realization carries the polynomial position operator to multiplication by `x`
  (`cliffordPolynomialRealize_polynomialPosition`), which the library did not yet state;
* hence `γ H_s(P) = (−D)^s (γ P)` (`gaussian_smul_realize_cliffordHermite`), and Rodrigues'
  formula `H_s(P) = e^{|x|²/2} (−D)^s (e^{−|x|²/2} P)`
  (`cliffordPolynomialRealize_cliffordHermite_eq_rodrigues`), for **every** Clifford polynomial
  `P`, not only for inner spherical monogenics: the polynomial definition
  `H_s = (x − D)^s` of `Polynomial/CliffordHermite.lean` makes sense on all of them.

So the algebraic definition there and the source's exponential one agree.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

/-! ### The position vector and the realization of `X` -/

/-- **Realization carries the polynomial position operator to multiplication by `x`.** -/
theorem cliffordPolynomialRealize_polynomialPosition (P : CliffordPolynomial n) :
    cliffordPolynomialRealize n (polynomialPosition P) =
      smoothPosition (cliffordPolynomialRealize n P) := by
  induction P using TensorProduct.inductionOn with
  | tmul a p =>
      funext x
      change cliffordPolynomialRealize n (polynomialPosition (CliffordPolynomial.tmul a p)) x =
        smoothPosition (cliffordPolynomialRealize n (CliffordPolynomial.tmul a p)) x
      rw [polynomialPosition_tmul, map_sum, smoothPosition, cliffordPolynomialRealize_tmul,
        ι_eq_sum_smul_generator, Finset.sum_mul, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [cliffordPolynomialRealize_tmul, MvPolynomial.eval_mul, MvPolynomial.eval_X,
        euclideanCliffordGenerator, mul_smul, smul_mul_assoc, mul_smul_comm]
  | add P Q hP hQ =>
      funext x
      have hpos : polynomialPosition (P + Q) = polynomialPosition P + polynomialPosition Q :=
        map_add polynomialPositionLinearMap P Q
      simp only [hpos, map_add, Pi.add_apply, hP, hQ, smoothPosition, mul_add]

/-! ### The Gaussian `e^{x²/2} = e^{−|x|²/2}` -/

/-- `xʲ P` realized: `xʲ P(x)`. -/
theorem cliffordPolynomialRealize_polynomialPositionPower (j : ℕ) (P : CliffordPolynomial n)
    (x : EuclideanPoint n) :
    cliffordPolynomialRealize n (polynomialPositionPower j P) x =
      CliffordAlgebra.ι (euclideanQuadraticForm n) x ^ j * cliffordPolynomialRealize n P x := by
  induction j with
  | zero => simp [polynomialPositionPower]
  | succ j ih =>
    rw [polynomialPositionPower_succ, cliffordPolynomialRealize_polynomialPosition, smoothPosition,
      ih, pow_succ', mul_assoc]

/-- The coordinates of the Clifford-valued Gaussian `γ(y) · 1`. -/
theorem cliffordCoordinates_gaussian_smul_one :
    cliffordCoordinates
        (fun y : EuclideanPoint n => gaussian y • (1 : EuclideanCliffordAlgebra n)) =
      fun y => gaussian y • euclideanCliffordCoordinateEquiv n 1 := by
  funext y
  simp [cliffordCoordinates_apply, map_smul]

/-- The Clifford-valued Gaussian is differentiable in coordinates. -/
theorem differentiableAt_cliffordCoordinates_gaussian (x : EuclideanPoint n) :
    DifferentiableAt ℝ
      (cliffordCoordinates
        (fun y : EuclideanPoint n => gaussian y • (1 : EuclideanCliffordAlgebra n))) x := by
  rw [cliffordCoordinates_gaussian_smul_one]
  exact ((contDiff_gaussian.differentiable (by simp)) x).smul_const _

/-- **The product rule at the Gaussian**: `∂ᵢ (γ f) = −xᵢ γ f + γ ∂ᵢ f`. -/
theorem smoothPartial_gaussian_smul (i : Fin n) {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {x : EuclideanPoint n} (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) :
    smoothPartial i (fun y => gaussian y • f y) x =
      (-(x i) * gaussian x) • f x + gaussian x • smoothPartial i f x := by
  have hmul : (fun y => gaussian y • f y) =
      fun y => (gaussian y • (1 : EuclideanCliffordAlgebra n)) * f y := by
    funext y; rw [smul_mul_assoc, one_mul]
  have hG : smoothPartial i
      (fun y : EuclideanPoint n => gaussian y • (1 : EuclideanCliffordAlgebra n)) x =
        (-(x i) * gaussian x) • (1 : EuclideanCliffordAlgebra n) := by
    have h := smoothPartial_sum_smul_apply (ι := Unit) i x (fun _ => gaussian)
      (fun _ => -(x i) * gaussian x) (fun _ => (1 : EuclideanCliffordAlgebra n))
      (fun _ => hasDerivAt_gaussian_update x i)
    simpa using h
  rw [hmul, smoothPartial_mul_apply i (differentiableAt_cliffordCoordinates_gaussian x) hf, hG,
    smul_mul_assoc, one_mul, smul_mul_assoc, one_mul]

/-- **`D(γ f) = γ (D f − x f)`**: the source's `D₊ = e^{−x²/2} D e^{x²/2} = D − x`
([DSS92, III.1.2.2, p. 304]), at every point where `f` is differentiable. -/
theorem smoothDirac_gaussian_smul {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {x : EuclideanPoint n} (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) :
    smoothDirac (fun y => gaussian y • f y) x =
      gaussian x • (smoothDirac f x - CliffordAlgebra.ι (euclideanQuadraticForm n) x * f x) := by
  simp only [smoothDirac, smoothPartial_gaussian_smul _ hf, smul_add, Finset.sum_add_distrib]
  rw [ι_eq_sum_smul_generator x, Finset.sum_mul, smul_sub, Finset.smul_sum, Finset.smul_sum,
    sub_eq_add_neg, add_comm (∑ i, gaussian x • _), ← Finset.sum_neg_distrib]
  congr 1
  all_goals
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [smul_eq_mul, mul_smul_comm, smul_mul_assoc]
  module

/-! ### Rodrigues' formula -/

/-- **Rodrigues' formula, multiplied out**: `γ H_s(P) = (−D)^s (γ P)` for every Clifford
polynomial `P`, where `γ = e^{−|x|²/2}`. -/
theorem gaussian_smul_realize_cliffordHermite (P : CliffordPolynomial n) (s : ℕ) :
    (fun x => gaussian x • cliffordPolynomialRealize n (cliffordHermite s P) x) =
      (fun h => -smoothDirac h)^[s] (fun x => gaussian x • cliffordPolynomialRealize n P x) := by
  induction s with
  | zero => simp
  | succ s ih =>
      rw [Function.iterate_succ_apply', ← ih]
      funext x
      have hd := (cliffordPolynomialRealize_smooth
        (cliffordHermite s P)).differentiable_cliffordCoordinates x
      rw [Pi.neg_apply, smoothDirac_gaussian_smul hd, cliffordHermite_succ, map_sub,
        smoothDirac_cliffordPolynomialRealize, cliffordPolynomialRealize_polynomialPosition]
      simp only [Pi.sub_apply, smoothPosition, smul_sub, neg_sub]

/-- **Rodrigues' formula** ([DSS92, III.1.2.3, Theorem 1, p. 305]):
`H_s(P)(x) = e^{|x|²/2} ((−D)^s (e^{−|x|²/2} P))(x)`, i.e. the source's
`H_{n,m}(P_k) = e^{−x²/2}(−∂ₓ)^n(e^{x²/2} P_k)` with `x² = −|x|²`, for every Clifford polynomial. -/
theorem cliffordPolynomialRealize_cliffordHermite_eq_rodrigues (P : CliffordPolynomial n) (s : ℕ)
    (x : EuclideanPoint n) :
    cliffordPolynomialRealize n (cliffordHermite s P) x =
      Real.exp (euclideanNormSq x / 2) •
        ((fun h => -smoothDirac h)^[s]
          (fun y => Real.exp (-euclideanNormSq y / 2) • cliffordPolynomialRealize n P y)) x := by
  have h := congrFun (gaussian_smul_realize_cliffordHermite P s) x
  simp only [gaussian] at h
  rw [← h, smul_smul, ← Real.exp_add, show euclideanNormSq x / 2 + -euclideanNormSq x / 2 = 0 by
    ring, Real.exp_zero, one_smul]

end CliffordAnalysis
