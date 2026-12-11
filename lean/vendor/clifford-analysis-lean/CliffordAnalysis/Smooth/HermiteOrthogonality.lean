/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Smooth.Rodrigues
public import CliffordAnalysis.Polynomial.FischerInner
public import ClassicalAnalysis.Sphere.Moments
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Orthogonality of the Clifford–Hermite polynomials in `L²(ℝⁿ; e^{−|x|²/2})`

[DSS92, III.1.2.1, p. 304] puts on Clifford-valued functions the Gaussian inner product

`⟨f, g⟩ = ∫ f̄(x) g(x) e^{−|x|²/2} dx`,

Clifford-valued, `f̄` the Clifford conjugation (`gaussianInner`, computed coordinatewise), and
proves (Proposition 1, p. 304) that `D₊ = D − x` is adjoint to `D`: `⟨D₊ f, g⟩ = ⟨f, D g⟩`.  With
it, Theorem 3 (p. 305): for inner spherical monogenics `M_k`, `M_l` of degrees `k`, `l`,

`⟨H_s(M_k), H_t(M_l)⟩ = 0`  unless `s = t` and `k = l`,

and the recursion behind Theorem 6 (pp. 306–307), `⟨H_s M, H_s M⟩ = C(s) ⟨H_{s−1} M, H_{s−1} M⟩`.
Everything is stated for realized Clifford polynomials, which is where the Hermite polynomials
live.  The Clifford-valued integral `cliffordIntegral` is linear for finite sums and right
multiplications by constants (`cliffordIntegral_finsetSum`, `cliffordIntegral_mul_const`).

## Proof

* **Integrability.**  A polynomial times the Gaussian is integrable on `ℝⁿ`: a monomial times
  `e^{−|x|²/2}` is a product of one-variable functions `t^a e^{−t²/2}`
  (`integrable_eval_mul_gaussian`), and every integrand below is a finite sum of such, once a
  realized polynomial is expanded in the Clifford basis (`integrable_gaussianTerm`).
* **Adjointness** (`hermiteInner_dirac_sub_position`) is one integration by parts per coordinate,
  mathlib's `integral_bilinear_fderiv_right_eq_neg_left_of_integrable` with the bilinear form
  `(a, b) ↦ ā eᵢ b`, and `∂ᵢ(γ g) = γ (∂ᵢ g − xᵢ g)`.
* **Orthogonality.**  Since `H_{s+1} = −D₊ H_s`, adjointness moves `D` across; `D H_{t+1}(M) =
  −C(t+1) H_t(M)` and `D M = 0` kill the pairing when `s ≠ t`.  For `s = t` it reduces to
  `⟨M_k, M_l⟩`, and `⟨x M_k, x M_l⟩` computed from either side is `(2l + n)⟨M_k, M_l⟩` and
  `(2k + n)⟨M_k, M_l⟩`, so `⟨M_k, M_l⟩ = 0` for `k ≠ l`.  No sphere and no polar coordinates.

## What is not here

Completeness — that the `H_s(M_k)` span a dense subspace of `L²(ℝⁿ; e^{−|x|²/2})`
([DSS92, III.1.2.3, Theorem 5]) — is `Spherical/HermiteCompleteness.lean`, through the density of
polynomials of `ClassicalAnalysis/Gaussian/GaussianDensity.lean`.  The closed-form norms are not derived
in this file, which proves only the recursion: they are in `Spherical/HermiteNorm.lean`, through the
factorization of a Gaussian integral of a homogeneous function, `integral_gaussian_smul_homogeneous`
(`ClassicalAnalysis/Sphere/Polar.lean`), into a sphere integral and `Γ` [DSS92, III.1.2.3, Theorem 6].
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open MeasureTheory

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

/-! ## Realized polynomials in the Clifford basis -/

/-- A realized Clifford polynomial, expanded in the Clifford basis with polynomial coefficients. -/
theorem cliffordPolynomialRealize_eq_sum (P : CliffordPolynomial n) (x : EuclideanPoint n) :
    cliffordPolynomialRealize n P x =
      ∑ s, MvPolynomial.eval x (cliffordPolynomialCoordinate n P s) •
        euclideanCliffordBasis n s := by
  classical
  apply (euclideanCliffordCoordinateEquiv n).injective
  funext s
  rw [euclideanCliffordCoordinateEquiv_cliffordPolynomialRealize, map_sum, Finset.sum_apply]
  simp [euclideanCliffordCoordinateEquiv, Pi.single_apply]

/-- The coordinate integrand `γ · r · P̄ a Q` of the Gaussian pairing, for polynomials `P`, `Q`, a
scalar polynomial weight `r` and a constant `a`. -/
def gaussianTerm (r : MvPolynomial (Fin n) ℝ) (P : CliffordPolynomial n)
    (a : EuclideanCliffordAlgebra n) (Q : CliffordPolynomial n) :
    EuclideanPoint n → EuclideanCliffordCoordinates n :=
  fun x => euclideanCliffordCoordinateEquiv n (gaussian x • (MvPolynomial.eval x r •
    (cliffordConj (cliffordPolynomialRealize n P x) * a * cliffordPolynomialRealize n Q x)))

/-- **Every Gaussian pairing integrand is integrable.** -/
theorem integrable_gaussianTerm (r : MvPolynomial (Fin n) ℝ) (P : CliffordPolynomial n)
    (a : EuclideanCliffordAlgebra n) (Q : CliffordPolynomial n) :
    Integrable (gaussianTerm r P a Q) := by
  set p := cliffordPolynomialCoordinate n P
  set q := cliffordPolynomialCoordinate n Q
  set b := euclideanCliffordBasis n
  have hexp : gaussianTerm r P a Q = fun x => ∑ s, ∑ t,
      (MvPolynomial.eval x (r * p s * q t) * gaussian x) •
        euclideanCliffordCoordinateEquiv n (cliffordConj (b s) * a * b t) := by
    funext x
    simp only [gaussianTerm, cliffordPolynomialRealize_eq_sum, map_sum, map_smul, Finset.sum_mul,
      Finset.mul_sum, smul_mul_assoc, mul_smul_comm, Finset.smul_sum, smul_smul, map_mul, p, q, b]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
    congr 1
    ring
  rw [hexp]
  exact integrable_finsetSum _ fun s _ => integrable_finsetSum _ fun t _ =>
    (integrable_eval_mul_gaussian _).smul_const _

/-! ## The Gaussian inner product -/

/-- The Clifford-valued integral of a Clifford-valued function, taken coordinatewise. -/
def cliffordIntegral (F : EuclideanPoint n → EuclideanCliffordAlgebra n) :
    EuclideanCliffordAlgebra n :=
  (euclideanCliffordCoordinateEquiv n).symm (∫ x, euclideanCliffordCoordinateEquiv n (F x))

theorem integrable_cliffordCoord_mul_const {F : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hF : Integrable fun x => euclideanCliffordCoordinateEquiv n (F x))
    (a : EuclideanCliffordAlgebra n) :
    Integrable fun x => euclideanCliffordCoordinateEquiv n (F x * a) := by
  simpa only [cliffordCoordMulRight_apply] using (cliffordCoordMulRight a).integrable_comp hF

/-- `∫ F a = (∫ F) a`. -/
theorem cliffordIntegral_mul_const {F : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hF : Integrable fun x => euclideanCliffordCoordinateEquiv n (F x))
    (a : EuclideanCliffordAlgebra n) :
    cliffordIntegral (fun x => F x * a) = cliffordIntegral F * a := by
  have h := (cliffordCoordMulRight a).integral_comp_comm hF
  simp only [cliffordCoordMulRight_apply] at h
  rw [cliffordIntegral, cliffordIntegral, h, ← LinearEquiv.apply_symm_apply
    (euclideanCliffordCoordinateEquiv n) (∫ x, _), cliffordCoordMulRight_apply,
    LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

/-- The Clifford-valued integral of a finite sum. -/
theorem cliffordIntegral_finsetSum {ι : Type*} (I : Finset ι)
    {F : ι → EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hF : ∀ i ∈ I, Integrable fun x => euclideanCliffordCoordinateEquiv n (F i x)) :
    cliffordIntegral (fun x => ∑ i ∈ I, F i x) = ∑ i ∈ I, cliffordIntegral (F i) := by
  simp only [cliffordIntegral, map_sum]
  rw [integral_finsetSum I hF, map_sum]

/-- `∫ c F = c ∫ F` for the Clifford-valued integral, with no integrability hypothesis. -/
theorem cliffordIntegral_real_smul (c : ℝ) (F : EuclideanPoint n → EuclideanCliffordAlgebra n) :
    cliffordIntegral (fun x => c • F x) = c • cliffordIntegral F := by
  simp only [cliffordIntegral, map_smul, integral_smul]

/-- `∫ f(x) a dx = (∫ f) a` for a real `f` and a constant `a`, with no integrability hypothesis. -/
theorem cliffordIntegral_smul_const (f : EuclideanPoint n → ℝ) (a : EuclideanCliffordAlgebra n) :
    cliffordIntegral (fun x => f x • a) = (∫ x, f x) • a := by
  simp only [cliffordIntegral, map_smul, integral_smul_const, LinearEquiv.symm_apply_apply]

/-- `∫ F(x − p) dx = ∫ F`. -/
theorem cliffordIntegral_comp_sub (F : EuclideanPoint n → EuclideanCliffordAlgebra n)
    (p : EuclideanPoint n) :
    cliffordIntegral (fun x => F (x - p)) = cliffordIntegral F := by
  simp only [cliffordIntegral]
  rw [integral_sub_right_eq_self (fun x => euclideanCliffordCoordinateEquiv n (F x)) p]

/-- `∫ F(c x) dx = |c^n|⁻¹ ∫ F`. -/
theorem cliffordIntegral_comp_smul (F : EuclideanPoint n → EuclideanCliffordAlgebra n) (c : ℝ) :
    cliffordIntegral (fun x => F (c • x)) = |(c ^ n)⁻¹| • cliffordIntegral F := by
  simp only [cliffordIntegral]
  rw [Measure.integral_comp_smul volume (fun x => euclideanCliffordCoordinateEquiv n (F x)) c,
    Module.finrank_fin_fun, map_smul]

/-- Left multiplication by a constant preserves integrability. -/
theorem integrable_cliffordCoord_const_mul {F : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hF : Integrable fun x => euclideanCliffordCoordinateEquiv n (F x))
    (a : EuclideanCliffordAlgebra n) :
    Integrable fun x => euclideanCliffordCoordinateEquiv n (a * F x) := by
  simpa only [cliffordCoordMulLeft_apply] using (cliffordCoordMulLeft a).integrable_comp hF

/-- `∫ a F = a ∫ F`. -/
theorem cliffordIntegral_const_mul {F : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hF : Integrable fun x => euclideanCliffordCoordinateEquiv n (F x))
    (a : EuclideanCliffordAlgebra n) :
    cliffordIntegral (fun x => a * F x) = a * cliffordIntegral F := by
  have h := (cliffordCoordMulLeft a).integral_comp_comm hF
  simp only [cliffordCoordMulLeft_apply] at h
  rw [cliffordIntegral, cliffordIntegral, h, ← LinearEquiv.apply_symm_apply
    (euclideanCliffordCoordinateEquiv n) (∫ x, _), cliffordCoordMulLeft_apply,
    LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

/-- **The Gaussian inner product** of [DSS92, III.1.2.1, p. 304]:
`⟨f, g⟩ = ∫ f̄ g e^{−|x|²/2}`, Clifford-valued. -/
def gaussianInner (f g : EuclideanPoint n → EuclideanCliffordAlgebra n) :
    EuclideanCliffordAlgebra n :=
  cliffordIntegral fun x => gaussian x • (cliffordConj (f x) * g x)

/-- The Gaussian inner product of two realized Clifford polynomials. -/
def hermiteInner (P Q : CliffordPolynomial n) : EuclideanCliffordAlgebra n :=
  gaussianInner (cliffordPolynomialRealize n P) (cliffordPolynomialRealize n Q)

/-- The pairing of polynomials is the integral of a Gaussian term. -/
theorem hermiteInner_eq (P Q : CliffordPolynomial n) :
    hermiteInner P Q =
      (euclideanCliffordCoordinateEquiv n).symm (∫ x, gaussianTerm 1 P 1 Q x) := by
  simp [hermiteInner, gaussianInner, cliffordIntegral, gaussianTerm]

/-- Clifford conjugation on coordinates, as a continuous linear equivalence. -/
def cliffordConjCoordinates (n : ℕ) :
    EuclideanCliffordCoordinates n ≃L[ℝ] EuclideanCliffordCoordinates n :=
  ((euclideanCliffordCoordinateEquiv n).symm ≪≫ₗ
    LinearEquiv.ofInvolutive (cliffordConj (n := n)) cliffordConj_cliffordConj ≪≫ₗ
      euclideanCliffordCoordinateEquiv n).toContinuousLinearEquiv

theorem cliffordConjCoordinates_apply (a : EuclideanCliffordAlgebra n) :
    cliffordConjCoordinates n (euclideanCliffordCoordinateEquiv n a) =
      euclideanCliffordCoordinateEquiv n (cliffordConj a) := by
  simp [cliffordConjCoordinates]
  rfl

/-- The scalar part `[·]₀` on coordinates, as a continuous functional. -/
def scalarCoordL (n : ℕ) : EuclideanCliffordCoordinates n →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    (cliffordScalarCoord n ∘ₗ (euclideanCliffordCoordinateEquiv n).symm.toLinearMap)

theorem scalarCoordL_apply (a : EuclideanCliffordAlgebra n) :
    scalarCoordL n (euclideanCliffordCoordinateEquiv n a) = cliffordScalarCoord n a := by
  simp [scalarCoordL]

/-- Conjugation commutes with the Clifford-valued integral. -/
theorem cliffordConj_cliffordIntegral (F : EuclideanPoint n → EuclideanCliffordAlgebra n) :
    cliffordConj (cliffordIntegral F) = cliffordIntegral fun x => cliffordConj (F x) := by
  apply (euclideanCliffordCoordinateEquiv n).injective
  simp only [cliffordIntegral, LinearEquiv.apply_symm_apply, ← cliffordConjCoordinates_apply]
  exact (ContinuousLinearEquiv.integral_comp_comm _ _).symm

/-- **The inner product is conjugate-symmetric**: `⟨f, g⟩‾ = ⟨g, f⟩`. -/
theorem cliffordConj_gaussianInner (f g : EuclideanPoint n → EuclideanCliffordAlgebra n) :
    cliffordConj (gaussianInner f g) = gaussianInner g f := by
  rw [gaussianInner, cliffordConj_cliffordIntegral, gaussianInner]
  congr 1
  funext x
  rw [map_smul, cliffordConj_mul, cliffordConj_cliffordConj]

theorem cliffordConj_hermiteInner (P Q : CliffordPolynomial n) :
    cliffordConj (hermiteInner P Q) = hermiteInner Q P :=
  cliffordConj_gaussianInner _ _

/-- The pairing is additive in its second argument. -/
theorem hermiteInner_add_right (P Q₁ Q₂ : CliffordPolynomial n) :
    hermiteInner P (Q₁ + Q₂) = hermiteInner P Q₁ + hermiteInner P Q₂ := by
  simp only [hermiteInner_eq, ← map_add]
  rw [← integral_add (integrable_gaussianTerm _ _ _ _) (integrable_gaussianTerm _ _ _ _)]
  congr 2
  funext x
  simp [gaussianTerm, map_add, mul_add, smul_add]

/-- The pairing is real-homogeneous in its second argument. -/
theorem hermiteInner_smul_right (P Q : CliffordPolynomial n) (c : ℝ) :
    hermiteInner P (c • Q) = c • hermiteInner P Q := by
  simp only [hermiteInner_eq, ← map_smul]
  rw [← integral_smul]
  congr 2
  funext x
  simp only [gaussianTerm, map_smul, Pi.smul_apply, mul_smul_comm, smul_comm c]

theorem hermiteInner_neg_right (P Q : CliffordPolynomial n) :
    hermiteInner P (-Q) = -hermiteInner P Q := by
  rw [← neg_one_smul ℝ Q, hermiteInner_smul_right, neg_one_smul]

theorem hermiteInner_sub_right (P Q₁ Q₂ : CliffordPolynomial n) :
    hermiteInner P (Q₁ - Q₂) = hermiteInner P Q₁ - hermiteInner P Q₂ := by
  rw [sub_eq_add_neg, hermiteInner_add_right, hermiteInner_neg_right, ← sub_eq_add_neg]

/-- The pairing is real-homogeneous in its first argument. -/
theorem hermiteInner_smul_left (P Q : CliffordPolynomial n) (c : ℝ) :
    hermiteInner (c • P) Q = c • hermiteInner P Q := by
  rw [← cliffordConj_hermiteInner Q, hermiteInner_smul_right, map_smul,
    cliffordConj_hermiteInner]

theorem hermiteInner_neg_left (P Q : CliffordPolynomial n) :
    hermiteInner (-P) Q = -hermiteInner P Q := by
  rw [← neg_one_smul ℝ P, hermiteInner_smul_left, neg_one_smul]

theorem hermiteInner_zero_right (P : CliffordPolynomial n) : hermiteInner P 0 = 0 := by
  simpa using hermiteInner_smul_right P 0 0

/-! ## Integration by parts -/

/-- The bilinear form `(a, b) ↦ ā eᵢ b`, on coordinates. -/
def conjGeneratorForm (i : Fin n) :
    EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n →L[ℝ]
      EuclideanCliffordCoordinates n :=
  LinearMap.toContinuousLinearMap ((cliffordCoordinateMul (n := n)).comp
    (cliffordCoordinateMap
      ((LinearMap.mulRight ℝ (euclideanCliffordGenerator i)).comp cliffordConj)).toLinearMap)

theorem conjGeneratorForm_apply (i : Fin n) (a b : EuclideanCliffordAlgebra n) :
    conjGeneratorForm i (euclideanCliffordCoordinateEquiv n a)
        (euclideanCliffordCoordinateEquiv n b) =
      euclideanCliffordCoordinateEquiv n (cliffordConj a * euclideanCliffordGenerator i * b) := by
  simp [conjGeneratorForm, cliffordCoordinateMap_apply]

/-- **Integration by parts against the Gaussian**, in the `i`-th coordinate:
`∫ γ (∂ᵢP)‾ eᵢ Q = −∫ γ P̄ eᵢ (∂ᵢQ − xᵢ Q)`. -/
theorem integral_gaussianTerm_partial (i : Fin n) (P Q : CliffordPolynomial n) :
    ∫ x, gaussianTerm 1 (polynomialPartialDerivative i P) (euclideanCliffordGenerator i) Q x =
      -((∫ x, gaussianTerm 1 P (euclideanCliffordGenerator i)
          (polynomialPartialDerivative i Q) x) -
        ∫ x, gaussianTerm (MvPolynomial.X i) P (euclideanCliffordGenerator i) Q x) := by
  set RP := cliffordPolynomialRealize n P
  set RQ := cliffordPolynomialRealize n Q
  set f : EuclideanPoint n → EuclideanCliffordCoordinates n := cliffordCoordinates RP
  set g : EuclideanPoint n → EuclideanCliffordCoordinates n :=
    cliffordCoordinates fun x => gaussian x • RQ x
  have hP := cliffordPolynomialRealize_smooth P
  have hQ := cliffordPolynomialRealize_smooth Q
  have hfd : Differentiable ℝ f := hP.differentiable_cliffordCoordinates
  have hgeq : g = fun x => gaussian x • cliffordCoordinates RQ x := by
    funext x
    simp [g, map_smul]
  have hgd : Differentiable ℝ g := by
    rw [hgeq]
    exact (contDiff_gaussian.differentiable (by simp)).smul hQ.differentiable_cliffordCoordinates
  have hf' : ∀ x, fderiv ℝ f x (standardBasisVector i) =
      euclideanCliffordCoordinateEquiv n
        (cliffordPolynomialRealize n (polynomialPartialDerivative i P) x) := by
    intro x
    rw [← cliffordCoordinates_smoothPartial_apply i RP x (hfd x),
      smoothPartial_cliffordPolynomialRealize]
    rfl
  have hg' : ∀ x, fderiv ℝ g x (standardBasisVector i) =
      euclideanCliffordCoordinateEquiv n ((-(x i) * gaussian x) • RQ x +
        gaussian x • cliffordPolynomialRealize n (polynomialPartialDerivative i Q) x) := by
    intro x
    rw [← cliffordCoordinates_smoothPartial_apply i _ x (hgd x),
      cliffordCoordinates_apply, smoothPartial_gaussian_smul i
        (hQ.differentiable_cliffordCoordinates x), smoothPartial_cliffordPolynomialRealize]
  have hBfg' : (fun x => conjGeneratorForm i (f x) (fderiv ℝ g x (standardBasisVector i))) =
      fun x => gaussianTerm 1 P (euclideanCliffordGenerator i)
          (polynomialPartialDerivative i Q) x -
        gaussianTerm (MvPolynomial.X i) P (euclideanCliffordGenerator i) Q x := by
    funext x
    rw [hg']
    simp only [f, cliffordCoordinates_apply, conjGeneratorForm_apply, gaussianTerm, RP, RQ,
      ← map_sub, map_one, MvPolynomial.eval_X, one_smul]
    congr 1
    rw [mul_add, mul_smul_comm, mul_smul_comm, smul_smul]
    rw [neg_mul, neg_smul, ← sub_eq_neg_add, mul_comm (x i)]
  have hBf'g : (fun x => conjGeneratorForm i (fderiv ℝ f x (standardBasisVector i)) (g x)) =
      gaussianTerm 1 (polynomialPartialDerivative i P) (euclideanCliffordGenerator i) Q := by
    funext x
    rw [hf']
    simp only [g, cliffordCoordinates_apply, conjGeneratorForm_apply, gaussianTerm, RQ, map_one,
      one_smul, mul_smul_comm]
  have hBfg : (fun x => conjGeneratorForm i (f x) (g x)) =
      gaussianTerm 1 P (euclideanCliffordGenerator i) Q := by
    funext x
    simp only [f, g, cliffordCoordinates_apply, conjGeneratorForm_apply, gaussianTerm, RP, RQ,
      map_one, one_smul, mul_smul_comm]
  have h := integral_bilinear_fderiv_right_eq_neg_left_of_integrable (μ := volume)
    (f := f) (g := g) (v := standardBasisVector i) (B := conjGeneratorForm i)
    (by rw [hBf'g]; exact integrable_gaussianTerm _ _ _ _)
    (by rw [hBfg']; exact (integrable_gaussianTerm _ _ _ _).sub (integrable_gaussianTerm _ _ _ _))
    (by rw [hBfg]; exact integrable_gaussianTerm _ _ _ _)
    (fun x _ => hfd x) (fun x _ => hgd x)
  calc ∫ x, gaussianTerm 1 (polynomialPartialDerivative i P) (euclideanCliffordGenerator i) Q x
      = ∫ x, conjGeneratorForm i (fderiv ℝ f x (standardBasisVector i)) (g x) := by
        simp only [hBf'g]
    _ = -∫ x, conjGeneratorForm i (f x) (fderiv ℝ g x (standardBasisVector i)) := by
        rw [h, neg_neg]
    _ = _ := by
        simp only [hBfg']
        rw [integral_sub (integrable_gaussianTerm _ _ _ _) (integrable_gaussianTerm _ _ _ _)]

/-! ## `D₊ = D − x` is adjoint to `D` -/

/-- Conjugating `(D − x) P` pointwise, one coordinate at a time. -/
theorem cliffordConj_realize_dirac_sub_position (P : CliffordPolynomial n) (x : EuclideanPoint n) :
    cliffordConj (cliffordPolynomialRealize n (polynomialDirac P - polynomialPosition P) x) =
      ∑ i, (-(cliffordConj (cliffordPolynomialRealize n (polynomialPartialDerivative i P) x) *
          euclideanCliffordGenerator i) +
        x i • (cliffordConj (cliffordPolynomialRealize n P x) * euclideanCliffordGenerator i)) := by
  rw [map_sub, Pi.sub_apply, ← smoothDirac_cliffordPolynomialRealize,
    cliffordPolynomialRealize_polynomialPosition]
  simp only [smoothDirac, smoothPosition, smoothPartial_cliffordPolynomialRealize]
  rw [ι_eq_sum_smul_generator x, Finset.sum_mul, ← Finset.sum_sub_distrib, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sub, smul_eq_mul, cliffordConj_mul, smul_mul_assoc, map_smul, cliffordConj_mul]
  simp only [cliffordConj_ι, euclideanCliffordGenerator, mul_neg, sub_eq_add_neg, smul_neg,
    neg_neg]

/-- The integrand of `⟨(D − x) P, Q⟩`, one coordinate at a time. -/
theorem gaussianTerm_dirac_sub_position (P Q : CliffordPolynomial n) :
    gaussianTerm 1 (polynomialDirac P - polynomialPosition P) 1 Q =
      fun x => ∑ i, (-gaussianTerm 1 (polynomialPartialDerivative i P)
          (euclideanCliffordGenerator i) Q x +
        gaussianTerm (MvPolynomial.X i) P (euclideanCliffordGenerator i) Q x) := by
  funext x
  simp only [gaussianTerm, cliffordConj_realize_dirac_sub_position, map_one, MvPolynomial.eval_X,
    one_smul, mul_one, Finset.sum_mul, add_mul, neg_mul, smul_mul_assoc, Finset.smul_sum,
    smul_add, smul_neg, map_sum, map_add, map_neg]

/-- The integrand of `⟨P, D Q⟩`, one coordinate at a time. -/
theorem gaussianTerm_dirac_right (P Q : CliffordPolynomial n) :
    gaussianTerm 1 P 1 (polynomialDirac Q) =
      fun x => ∑ i, gaussianTerm 1 P (euclideanCliffordGenerator i)
        (polynomialPartialDerivative i Q) x := by
  funext x
  simp only [gaussianTerm]
  rw [← smoothDirac_cliffordPolynomialRealize]
  simp only [map_one, one_smul, mul_one, smoothDirac,
    smoothPartial_cliffordPolynomialRealize, Finset.mul_sum, smul_eq_mul, Finset.smul_sum,
    map_sum, euclideanCliffordGenerator, mul_assoc]

/-- **`D₊ = D − x` is adjoint to `D`** for the Gaussian inner product
([DSS92, III.1.2.2, Proposition 1, p. 304]): `⟨(D − x) P, Q⟩ = ⟨P, D Q⟩`. -/
theorem hermiteInner_dirac_sub_position (P Q : CliffordPolynomial n) :
    hermiteInner (polynomialDirac P - polynomialPosition P) Q =
      hermiteInner P (polynomialDirac Q) := by
  rw [hermiteInner_eq, hermiteInner_eq, gaussianTerm_dirac_sub_position, gaussianTerm_dirac_right]
  congr 1
  rw [integral_finsetSum (f := fun i x => -gaussianTerm 1 (polynomialPartialDerivative i P)
      (euclideanCliffordGenerator i) Q x +
        gaussianTerm (MvPolynomial.X i) P (euclideanCliffordGenerator i) Q x) _ fun i _ =>
      ((integrable_gaussianTerm _ _ _ _).neg.add (integrable_gaussianTerm _ _ _ _)),
    integral_finsetSum (f := fun i x => gaussianTerm 1 P (euclideanCliffordGenerator i)
      (polynomialPartialDerivative i Q) x) _ fun i _ => integrable_gaussianTerm _ _ _ _]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hA : Integrable fun x => -gaussianTerm 1 (polynomialPartialDerivative i P)
      (euclideanCliffordGenerator i) Q x := (integrable_gaussianTerm _ _ _ _).neg
  rw [integral_add hA (integrable_gaussianTerm _ _ _ _), integral_neg,
    integral_gaussianTerm_partial]
  abel

/-! ## Moving the Hermite operator across -/

/-- `⟨H_{s+1}(P), Q⟩ = −⟨H_s(P), D Q⟩`, since `H_{s+1} = −D₊ H_s`. -/
theorem hermiteInner_cliffordHermite_succ (s : ℕ) (P Q : CliffordPolynomial n) :
    hermiteInner (cliffordHermite (s + 1) P) Q =
      -hermiteInner (cliffordHermite s P) (polynomialDirac Q) := by
  rw [cliffordHermite_succ, ← neg_sub, hermiteInner_neg_left, hermiteInner_dirac_sub_position]

/-- `⟨H_s(P), Q⟩ = (−1)^s ⟨P, D^s Q⟩`. -/
theorem hermiteInner_cliffordHermite (s : ℕ) (P Q : CliffordPolynomial n) :
    hermiteInner (cliffordHermite s P) Q =
      (-1 : ℝ) ^ s • hermiteInner P ((polynomialDiracLinearMap ^ s) Q) := by
  induction s generalizing Q with
  | zero => simp [cliffordHermite_zero]
  | succ s ih =>
      rw [hermiteInner_cliffordHermite_succ, ih, pow_succ (-1 : ℝ) s,
        pow_succ (polynomialDiracLinearMap (n := n)) s, mul_apply_eq_comp,
        polynomialDiracLinearMap_apply, mul_neg_one, neg_smul]

section Monogenic

variable {k : ℕ} {M : CliffordPolynomial n} (hM : M ∈ homogeneousCliffordSubmodule n k)
  (hmono : PolynomialMonogenic M)
include hM hmono

/-- `D^t H_t(M) = ∏_{u ≤ t} (−C(u)) · M`. -/
theorem polynomialDirac_pow_cliffordHermite (t : ℕ) :
    (polynomialDiracLinearMap ^ t) (cliffordHermite t M) =
      (∏ u ∈ Finset.range t, -positionPowerDiracConstant n k (u + 1)) • M := by
  induction t with
  | zero => simp [cliffordHermite_zero]
  | succ t ih =>
      rw [pow_succ, mul_apply_eq_comp, polynomialDiracLinearMap_apply,
        polynomialDirac_cliffordHermite_succ hM hmono, map_neg, map_smul, ih, smul_smul,
        ← neg_smul, Finset.prod_range_succ]
      congr 1
      ring

/-- `D^j H_t(M) = 0` for `j > t`. -/
theorem polynomialDirac_pow_cliffordHermite_of_lt {t j : ℕ} (h : t < j) :
    (polynomialDiracLinearMap ^ j) (cliffordHermite t M) = 0 := by
  obtain ⟨d, rfl⟩ : ∃ d, j = d + 1 + t := ⟨j - t - 1, by omega⟩
  rw [pow_add, mul_apply_eq_comp, polynomialDirac_pow_cliffordHermite hM hmono, map_smul,
    pow_succ, mul_apply_eq_comp, polynomialDiracLinearMap_apply,
    show polynomialDirac M = 0 from hmono, map_zero, smul_zero]

omit hM hmono in
/-- `H_1(M) = x M`, and `D(x M) = −(2k + n) M`: the constant `C(1)` is `2k + n`. -/
theorem positionPowerDiracConstant_one : positionPowerDiracConstant n k 1 = 2 * k + n := by
  simp [positionPowerDiracConstant]
  ring

end Monogenic

/-! ## Orthogonality -/

/-- **Inner spherical monogenics of different degrees are orthogonal** for the Gaussian inner
product.  No sphere is used: `⟨x M_k, x M_l⟩` is `(2l + n) ⟨M_k, M_l⟩` from one side and
`(2k + n) ⟨M_k, M_l⟩` from the other. -/
theorem hermiteInner_eq_zero_of_ne {k l : ℕ} {M N : CliffordPolynomial n}
    (hM : M ∈ homogeneousCliffordSubmodule n k) (hMm : PolynomialMonogenic M)
    (hN : N ∈ homogeneousCliffordSubmodule n l) (hNm : PolynomialMonogenic N) (hkl : k ≠ l) :
    hermiteInner M N = 0 := by
  have hone : ∀ {j : ℕ} {A B : CliffordPolynomial n}, A ∈ homogeneousCliffordSubmodule n j →
      PolynomialMonogenic A →
      hermiteInner (cliffordHermite 1 B) (cliffordHermite 1 A) =
        ((2 * j + n : ℕ) : ℝ) • hermiteInner B A := by
    intro j A B hA hAm
    rw [hermiteInner_cliffordHermite_succ, polynomialDirac_cliffordHermite_succ hA hAm,
      cliffordHermite_zero, cliffordHermite_zero, hermiteInner_neg_right,
      hermiteInner_smul_right, positionPowerDiracConstant_one (n := n) (k := j), neg_neg]
    push_cast
    rfl
  have h1 := hone (B := M) hN hNm
  have h2 := congrArg cliffordConj (hone (B := N) hM hMm)
  rw [cliffordConj_hermiteInner, map_smul, cliffordConj_hermiteInner] at h2
  have h3 : (((2 * l + n : ℕ) : ℝ) - ((2 * k + n : ℕ) : ℝ)) • hermiteInner M N = 0 := by
    rw [sub_smul, ← h1, ← h2, sub_self]
  have hne : ((2 * l + n : ℕ) : ℝ) - ((2 * k + n : ℕ) : ℝ) ≠ 0 := by
    rw [sub_ne_zero]
    exact_mod_cast (by omega : 2 * l + n ≠ 2 * k + n)
  exact (smul_eq_zero.mp h3).resolve_left hne

/-- **Orthogonality of the Clifford–Hermite polynomials** ([DSS92, III.1.2.3, Theorem 3, p. 305]):
for inner spherical monogenics `M_k`, `M_l` of degrees `k`, `l`,
`⟨H_s(M_k), H_t(M_l)⟩ = 0` whenever `s ≠ t` or `k ≠ l`. -/
theorem hermiteInner_cliffordHermite_eq_zero {k l s t : ℕ} {M N : CliffordPolynomial n}
    (hM : M ∈ homogeneousCliffordSubmodule n k) (hMm : PolynomialMonogenic M)
    (hN : N ∈ homogeneousCliffordSubmodule n l) (hNm : PolynomialMonogenic N)
    (h : s ≠ t ∨ k ≠ l) :
    hermiteInner (cliffordHermite s M) (cliffordHermite t N) = 0 := by
  rcases lt_trichotomy s t with hst | rfl | hst
  · rw [← cliffordConj_hermiteInner, hermiteInner_cliffordHermite,
      polynomialDirac_pow_cliffordHermite_of_lt hM hMm hst, hermiteInner_zero_right, smul_zero,
      map_zero]
  · have hkl : k ≠ l := h.resolve_left (not_not.mpr rfl)
    rw [hermiteInner_cliffordHermite, polynomialDirac_pow_cliffordHermite hN hNm,
      hermiteInner_smul_right, hermiteInner_eq_zero_of_ne hM hMm hN hNm hkl, smul_zero, smul_zero]
  · rw [hermiteInner_cliffordHermite, polynomialDirac_pow_cliffordHermite_of_lt hN hNm hst,
      hermiteInner_zero_right, smul_zero]

/-- **The norm recursion** behind [DSS92, III.1.2.3, Theorem 6, pp. 306–307]:
`⟨H_{s+1}(M), H_{s+1}(N)⟩ = C(s + 1) ⟨H_s(M), H_s(N)⟩` for `N` an inner spherical monogenic of
degree `k` and any `M`. -/
theorem hermiteInner_cliffordHermite_succ_self {k s : ℕ} {M N : CliffordPolynomial n}
    (hN : N ∈ homogeneousCliffordSubmodule n k) (hNm : PolynomialMonogenic N) :
    hermiteInner (cliffordHermite (s + 1) M) (cliffordHermite (s + 1) N) =
      positionPowerDiracConstant n k (s + 1) •
        hermiteInner (cliffordHermite s M) (cliffordHermite s N) := by
  rw [hermiteInner_cliffordHermite_succ, polynomialDirac_cliffordHermite_succ hN hNm,
    hermiteInner_neg_right, hermiteInner_smul_right, neg_neg]

/-- The norms in closed form, relative to `⟨M, N⟩`:
`⟨H_s(M), H_s(N)⟩ = ∏_{u ≤ s} C(u) · ⟨M, N⟩` for `N` an inner spherical monogenic of degree `k`. -/
theorem hermiteInner_cliffordHermite_self {k : ℕ} {M N : CliffordPolynomial n}
    (hN : N ∈ homogeneousCliffordSubmodule n k) (hNm : PolynomialMonogenic N) (s : ℕ) :
    hermiteInner (cliffordHermite s M) (cliffordHermite s N) =
      (∏ u ∈ Finset.range s, positionPowerDiracConstant n k (u + 1)) • hermiteInner M N := by
  induction s with
  | zero => simp [cliffordHermite_zero]
  | succ s ih =>
      rw [hermiteInner_cliffordHermite_succ_self hN hNm, ih, smul_smul, Finset.prod_range_succ,
        mul_comm]

/-! ## The pairing is not degenerate -/

/-- **`⟨1, 1⟩ = (2π)^{n/2}`**: the Gaussian pairing is a genuine integral, not a junk value. -/
theorem hermiteInner_one_one :
    hermiteInner (CliffordPolynomial.tmul (1 : EuclideanCliffordAlgebra n) 1)
        (CliffordPolynomial.tmul 1 1) =
      (Real.sqrt (2 * Real.pi) ^ n) • (1 : EuclideanCliffordAlgebra n) := by
  rw [hermiteInner_eq]
  have hterm : gaussianTerm 1 (CliffordPolynomial.tmul (1 : EuclideanCliffordAlgebra n) 1) 1
      (CliffordPolynomial.tmul 1 1) =
      fun x => gaussian x • euclideanCliffordCoordinateEquiv n 1 := by
    funext x
    simp [gaussianTerm, cliffordPolynomialRealize_tmul]
  rw [hterm, integral_smul_const, integral_gaussian_eq, ← map_smul, LinearEquiv.symm_apply_apply]

end CliffordAnalysis
