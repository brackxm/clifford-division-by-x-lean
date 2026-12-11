/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Polynomial.SpinAction
public import CliffordAnalysis.Smooth.Position
public import CliffordAnalysis.Smooth.RightDirac

/-!
# Linear changes of variables on smooth functions: reflections and the `Spin` action

`Polynomial/LinearSubstitution.lean` and `Polynomial/SpinAction.lean` prove that reflections and
the `Spin` action preserve monogenicity of Clifford **polynomials**.  This file carries both to
smooth functions, globally and locally.

The one analytic input is the chain rule for `smoothPartial` under a linear change of variables,

`∂ᵢ (f ∘ A) (x) = ∑ⱼ Aⱼᵢ (∂ⱼ f)(A x)`   (`smoothPartial_comp_linearSubstMap_apply`),

which needs only differentiability of `f` at the single point `A x`: it is mathlib's
`HasFDerivAt.comp` read through `cliffordCoordinates_smoothPartial_apply`.  The matrix convention
is `(A x)ⱼ = ∑ₖ Aⱼₖ xₖ`, that of `scalarLinearSubst` and `linearSubstMap`
(`ClassicalAnalysis/Sphere/LinearSubstitution.lean`), and realization intertwines the two
substitutions (`cliffordPolynomialRealize_cliffordLinearSubst`).

Everything else is one statement.  If `a, b ∈ Cl_{0,n}` and the rows of `A` satisfy
`∑ᵢ Aⱼᵢ eᵢ a = b eⱼ`, then

`D (a · (f ∘ A)) (x) = b · (D f)(A x)`   (`smoothDirac_mul_comp_linearSubstMap_apply`),

and hence `a · (f ∘ A)` is monogenic at `x` when `f` is monogenic at `A x`.  The two cases of
interest supply the row identity from the polynomial files, where it is now a named lemma:

* a **reflection** `R_w f (x) = w f(w x w)`, `a = w`, `b = −w`
  (`sum_reflectionMatrix_smul_ι_mul`), so `D (R_w f) = −R_w (D f)` ([DSS92, II.1.9.1, p. 201]);
* the **`Spin` action** `L(s) f (x) = s f(A_s x)` for `s ∈ spinGroup`, `a = b = s`
  (`sum_spinRow_smul_ι_mul`), so `[D, L(s)] = 0` ([DSS92, II.1.12.2, Prop. 1 (ii), p. 221]).

`X` anticommutes with a single reflection as `D` does, which is pure algebra once
`ι (A_w y) = w y w` (`ι_linearSubstMap_reflectionMatrix`); so an even product of reflections
commutes with both `D` and `X`.  For a general `s ∈ spinGroup`, `ι (A_s y) = s̄ y s`
(`ι_linearSubstMap_spinMatrix`) by the orthogonality of the conjugation matrix, and `X`
commutes with `L(s)` (`smoothPosition_smoothSpinAction`).  The `Spin` action is packaged as a monoid homomorphism
`smoothSpinActionHom`, as `spinActionHom` is on polynomials, and realization carries the
polynomial action to it.
-/

@[expose] public section

open scoped BigOperators ContDiff

noncomputable section

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ} {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
  {Ω : Set (EuclideanPoint n)} {x : EuclideanPoint n}

/-! ## The change of variables -/

/-- The image of a basis vector is a column: `A eᵢ = ∑ⱼ Aⱼᵢ eⱼ`. -/
theorem linearSubstMap_standardBasisVector (A : Fin n → Fin n → ℝ) (i : Fin n) :
    linearSubstMap A (standardBasisVector i) = ∑ j, A j i • standardBasisVector j := by
  classical
  funext j
  rw [linearSubstMap_apply, Finset.sum_apply]
  simp [standardBasisVector, Pi.single_apply]

/-- **Realization intertwines the two substitutions**: the polynomial `f ∘ A` realizes to the
function `y ↦ f(A y)`. -/
theorem cliffordPolynomialRealize_cliffordLinearSubst (A : Fin n → Fin n → ℝ)
    (P : CliffordPolynomial n) :
    cliffordPolynomialRealize n (cliffordLinearSubst A P) =
      fun y => cliffordPolynomialRealize n P (linearSubstMap A y) := by
  have hscalar : ∀ (p : MvPolynomial (Fin n) ℝ) (y : EuclideanPoint n),
      MvPolynomial.eval y (scalarLinearSubst A p) = MvPolynomial.eval (linearSubstMap A y) p := by
    intro p y
    induction p using MvPolynomial.induction_on with
    | C r => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p k hp => simp [hp, linearSubstMap_apply]
  induction P using TensorProduct.inductionOn with
  | tmul a p =>
      funext y
      change cliffordPolynomialRealize n
        (cliffordLinearSubst A (CliffordPolynomial.tmul a p)) y = _
      rw [cliffordLinearSubst_tmul]
      change cliffordPolynomialRealize n (CliffordPolynomial.tmul a (scalarLinearSubst A p)) y =
        cliffordPolynomialRealize n (CliffordPolynomial.tmul a p) (linearSubstMap A y)
      rw [cliffordPolynomialRealize_tmul, cliffordPolynomialRealize_tmul, hscalar]
  | add P Q hP hQ =>
      funext y
      rw [map_add, map_add, map_add, Pi.add_apply, Pi.add_apply, hP, hQ]

/-! ## The chain rule -/

/-- **The chain rule for a linear change of variables**, at a point:
`∂ᵢ (f ∘ A) (x) = ∑ⱼ Aⱼᵢ (∂ⱼ f)(A x)`, wherever `f` is differentiable at `A x`. -/
theorem smoothPartial_comp_linearSubstMap_apply (A : Fin n → Fin n → ℝ) (i : Fin n)
    (hf : DifferentiableAt ℝ (cliffordCoordinates f) (linearSubstMap A x)) :
    smoothPartial i (fun y => f (linearSubstMap A y)) x =
      ∑ j, A j i • smoothPartial j f (linearSubstMap A x) := by
  have hcomp : cliffordCoordinates (fun y => f (linearSubstMap A y)) =
      cliffordCoordinates f ∘ linearSubstMap A := rfl
  have hd : DifferentiableAt ℝ (cliffordCoordinates (fun y => f (linearSubstMap A y))) x := by
    rw [hcomp]
    exact hf.comp x (linearSubstMap A).differentiableAt
  apply (euclideanCliffordCoordinateEquiv n).injective
  have h1 := cliffordCoordinates_smoothPartial_apply i _ x hd
  simp only [cliffordCoordinates_apply] at h1
  rw [h1, hcomp, (hf.hasFDerivAt.comp x (linearSubstMap A).hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply, linearSubstMap_standardBasisVector, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h2 := cliffordCoordinates_smoothPartial_apply j f (linearSubstMap A x) hf
  simp only [cliffordCoordinates_apply] at h2
  rw [map_smul, map_smul, h2]

/-- The chain rule for a smooth `f`, as an identity of functions. -/
theorem smoothPartial_comp_linearSubstMap (A : Fin n → Fin n → ℝ) (i : Fin n)
    (hf : CliffordSmooth f) :
    smoothPartial i (fun y => f (linearSubstMap A y)) =
      fun y => ∑ j, A j i • smoothPartial j f (linearSubstMap A y) :=
  funext fun _ => smoothPartial_comp_linearSubstMap_apply A i
    (hf.differentiable_cliffordCoordinates _)

/-- Smoothness at `A x` gives smoothness of `a · (f ∘ A)` at `x`. -/
theorem CliffordSmoothAt.mul_comp_linearSubstMap (a : EuclideanCliffordAlgebra n)
    (A : Fin n → Fin n → ℝ) (hf : CliffordSmoothAt f (linearSubstMap A x)) :
    CliffordSmoothAt (fun y => a * f (linearSubstMap A y)) x := by
  change ContDiffAt ℝ ∞ (cliffordCoordinates fun y => LinearMap.mulLeft ℝ a
    (f (linearSubstMap A y))) x
  rw [cliffordCoordinates_comp_linearMap]
  have hcomp : ContDiffAt ℝ ∞ (cliffordCoordinates f ∘ linearSubstMap A) x :=
    ContDiffAt.comp (g := cliffordCoordinates f) x hf (linearSubstMap A).contDiff.contDiffAt
  exact (cliffordCoordinateMap _).contDiff.contDiffAt.comp x hcomp

/-- Smoothness is preserved by `f ↦ a · (f ∘ A)`. -/
theorem CliffordSmooth.mul_comp_linearSubstMap (a : EuclideanCliffordAlgebra n)
    (A : Fin n → Fin n → ℝ) (hf : CliffordSmooth f) :
    CliffordSmooth (fun y => a * f (linearSubstMap A y)) :=
  cliffordSmoothAt_iff_cliffordSmooth.mp fun y =>
    (hf.cliffordSmoothAt (linearSubstMap A y)).mul_comp_linearSubstMap a A

/-! ## The Dirac operator under a twisted substitution -/

/-- **The Dirac operator under `f ↦ a · (f ∘ A)`**, at a point: if the rows of `A` satisfy
`∑ᵢ Aⱼᵢ eᵢ a = b eⱼ`, then `D (a · (f ∘ A)) (x) = b · (D f)(A x)`, wherever `f` is
differentiable at `A x`.  Reflections and the `Spin` action are the two instances below. -/
theorem smoothDirac_mul_comp_linearSubstMap_apply {a b : EuclideanCliffordAlgebra n}
    {A : Fin n → Fin n → ℝ}
    (hab : ∀ j, (∑ i, A j i •
        (CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) * a)) =
      b * CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector j))
    (hf : DifferentiableAt ℝ (cliffordCoordinates f) (linearSubstMap A x)) :
    smoothDirac (fun y => a * f (linearSubstMap A y)) x =
      b * smoothDirac f (linearSubstMap A x) := by
  have hg : DifferentiableAt ℝ (cliffordCoordinates (fun y => f (linearSubstMap A y))) x :=
    hf.comp x (linearSubstMap A).differentiableAt
  have hi : ∀ i, smoothPartial i (fun y => a * f (linearSubstMap A y)) x =
      a * ∑ j, A j i • smoothPartial j f (linearSubstMap A x) := fun i => by
    rw [show (fun y => a * f (linearSubstMap A y)) =
        fun y => LinearMap.mulLeft ℝ a (f (linearSubstMap A y)) from rfl,
      smoothPartial_comp_linearMap_apply i _ hg, LinearMap.mulLeft_apply,
      smoothPartial_comp_linearSubstMap_apply A i hf]
  simp only [smoothDirac, hi, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, ← hab j, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_smul_comm, mul_smul_comm, smul_mul_assoc,
    mul_assoc]

/-- The twisted substitution preserves monogenicity at a point: `f` monogenic at `A x` makes
`a · (f ∘ A)` monogenic at `x`. -/
theorem SmoothMonogenicAt.mul_comp_linearSubstMap {a b : EuclideanCliffordAlgebra n}
    {A : Fin n → Fin n → ℝ}
    (hab : ∀ j, (∑ i, A j i •
        (CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) * a)) =
      b * CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector j))
    (hf : SmoothMonogenicAt f (linearSubstMap A x)) :
    SmoothMonogenicAt (fun y => a * f (linearSubstMap A y)) x :=
  ⟨hf.1.mul_comp_linearSubstMap a A, by
    rw [smoothDirac_mul_comp_linearSubstMap_apply hab (hf.1.differentiableAt (by simp)), hf.2,
      mul_zero]⟩

/-- On a neighbourhood: `f` monogenic near `Ω` makes `a · (f ∘ A)` monogenic near `A⁻¹(Ω)`. -/
theorem SmoothMonogenicOnNhd.mul_comp_linearSubstMap {a b : EuclideanCliffordAlgebra n}
    {A : Fin n → Fin n → ℝ}
    (hab : ∀ j, (∑ i, A j i •
        (CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) * a)) =
      b * CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector j))
    (hf : SmoothMonogenicOnNhd f Ω) :
    SmoothMonogenicOnNhd (fun y => a * f (linearSubstMap A y)) (linearSubstMap A ⁻¹' Ω) :=
  fun _ hy => (hf _ hy).mul_comp_linearSubstMap hab

/-- Globally: the twisted substitution preserves smooth monogenicity. -/
theorem SmoothMonogenic.mul_comp_linearSubstMap {a b : EuclideanCliffordAlgebra n}
    {A : Fin n → Fin n → ℝ}
    (hab : ∀ j, (∑ i, A j i •
        (CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) * a)) =
      b * CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector j))
    (hf : SmoothMonogenic f) :
    SmoothMonogenic (fun y => a * f (linearSubstMap A y)) := by
  rw [← smoothMonogenicOnNhd_univ] at hf ⊢
  exact hf.mul_comp_linearSubstMap hab

/-! ## Reflections -/

/-- The reflection of a smooth function in the hyperplane `w^⊥`: `R_w f (x) = w f(w x w)`
([DSS92, II.1.9.1, p. 201]), the function `polynomialReflection` realizes to. -/
def smoothReflection (w : Fin n → ℝ) (f : EuclideanPoint n → EuclideanCliffordAlgebra n) :
    EuclideanPoint n → EuclideanCliffordAlgebra n :=
  fun y => CliffordAlgebra.ι (euclideanQuadraticForm n) w *
    f (linearSubstMap (reflectionMatrix w) y)

/-- Realization carries the polynomial reflection to the smooth one. -/
theorem cliffordPolynomialRealize_polynomialReflection (w : Fin n → ℝ)
    (P : CliffordPolynomial n) :
    cliffordPolynomialRealize n (polynomialReflection w P) =
      smoothReflection w (cliffordPolynomialRealize n P) := by
  rw [polynomialReflection, cliffordPolynomialRealize_clifford_smul,
    cliffordPolynomialRealize_cliffordLinearSubst]
  rfl

/-- The row identity of a reflection, in the shape `smoothDirac_mul_comp_linearSubstMap_apply`
takes. -/
theorem sum_reflectionMatrix_smul_ι_mul_eq_neg_mul {w : Fin n → ℝ} (hw : ∑ k, w k ^ 2 = 1)
    (j : Fin n) :
    (∑ i, reflectionMatrix w j i •
        (CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) *
          CliffordAlgebra.ι (euclideanQuadraticForm n) w)) =
      -CliffordAlgebra.ι (euclideanQuadraticForm n) w *
        CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector j) := by
  rw [neg_mul]
  exact sum_reflectionMatrix_smul_ι_mul hw j

/-- **The Dirac operator under a reflection**, at a point: `D (R_w f) (x) = −R_w (D f) (x)` for a
unit `w`, wherever `f` is differentiable at the reflected point. -/
theorem smoothDirac_smoothReflection_apply {w : Fin n → ℝ} (hw : ∑ k, w k ^ 2 = 1)
    (hf : DifferentiableAt ℝ (cliffordCoordinates f)
      (linearSubstMap (reflectionMatrix w) x)) :
    smoothDirac (smoothReflection w f) x = -smoothReflection w (smoothDirac f) x := by
  change smoothDirac (fun y => CliffordAlgebra.ι (euclideanQuadraticForm n) w *
    f (linearSubstMap (reflectionMatrix w) y)) x = _
  rw [smoothDirac_mul_comp_linearSubstMap_apply (sum_reflectionMatrix_smul_ι_mul_eq_neg_mul hw) hf,
    neg_mul]
  rfl

/-- **`D (R_w f) = −R_w (D f)`** for a unit `w` and a smooth `f`. -/
theorem smoothDirac_smoothReflection {w : Fin n → ℝ} (hw : ∑ k, w k ^ 2 = 1)
    (hf : CliffordSmooth f) :
    smoothDirac (smoothReflection w f) = -smoothReflection w (smoothDirac f) :=
  funext fun _ => smoothDirac_smoothReflection_apply hw (hf.differentiable_cliffordCoordinates _)

theorem CliffordSmooth.smoothReflection (w : Fin n → ℝ) (hf : CliffordSmooth f) :
    CliffordSmooth (smoothReflection w f) :=
  hf.mul_comp_linearSubstMap _ _

/-- **Reflections preserve monogenicity at a point** ([DSS92, II.1.9.1, p. 201]): `f` monogenic
at `w x w` makes `R_w f` monogenic at `x`. -/
theorem SmoothMonogenicAt.smoothReflection {w : Fin n → ℝ} (hw : ∑ k, w k ^ 2 = 1)
    (hf : SmoothMonogenicAt f (linearSubstMap (reflectionMatrix w) x)) :
    SmoothMonogenicAt (smoothReflection w f) x :=
  hf.mul_comp_linearSubstMap (sum_reflectionMatrix_smul_ι_mul_eq_neg_mul hw)

/-- **Reflections preserve monogenicity on a neighbourhood**: `f` monogenic near `Ω` makes
`R_w f` monogenic near the reflected set. -/
theorem SmoothMonogenicOnNhd.smoothReflection {w : Fin n → ℝ} (hw : ∑ k, w k ^ 2 = 1)
    (hf : SmoothMonogenicOnNhd f Ω) :
    SmoothMonogenicOnNhd (smoothReflection w f) (linearSubstMap (reflectionMatrix w) ⁻¹' Ω) :=
  hf.mul_comp_linearSubstMap (sum_reflectionMatrix_smul_ι_mul_eq_neg_mul hw)

/-- **Reflections preserve monogenicity near a set, stated on the reflected set**: the preimage
in `SmoothMonogenicOnNhd.smoothReflection` is the image, a reflection being an involution. -/
theorem SmoothMonogenicOnNhd.smoothReflection_image {w : Fin n → ℝ} (hw : ∑ k, w k ^ 2 = 1)
    (hf : SmoothMonogenicOnNhd f Ω) :
    SmoothMonogenicOnNhd (CliffordAnalysis.smoothReflection w f)
      (linearSubstMap (reflectionMatrix w) '' Ω) := by
  rw [(linearSubstMap_reflectionMatrix_involutive hw).image_eq_preimage_symm]
  exact hf.smoothReflection hw

/-- **Reflections preserve smooth monogenicity.** -/
theorem SmoothMonogenic.smoothReflection {w : Fin n → ℝ} (hw : ∑ k, w k ^ 2 = 1)
    (hf : SmoothMonogenic f) : SmoothMonogenic (smoothReflection w f) :=
  hf.mul_comp_linearSubstMap (sum_reflectionMatrix_smul_ι_mul_eq_neg_mul hw)

/-- The reflection of the constant `a` is the constant `w a`: with `ι_ne_zero_of_unit`, the
reflection is neither zero nor the identity on the monogenic constant `1`. -/
@[simp]
theorem smoothReflection_const (w : Fin n → ℝ) (a : EuclideanCliffordAlgebra n) :
    smoothReflection w (fun _ => a) = fun _ => CliffordAlgebra.ι (euclideanQuadraticForm n) w * a :=
  rfl

theorem smoothReflection_neg (w : Fin n → ℝ) (g : EuclideanPoint n → EuclideanCliffordAlgebra n) :
    smoothReflection w (-g) = -smoothReflection w g := by
  funext y
  simp [smoothReflection]

/-- **`[D, L(s)] = 0` for `s = v w`**, on smooth functions: `D` anticommutes with each of the two
reflections. -/
theorem smoothDirac_smoothReflection_pair {v w : Fin n → ℝ} (hv : ∑ k, v k ^ 2 = 1)
    (hw : ∑ k, w k ^ 2 = 1) (hf : CliffordSmooth f) :
    smoothDirac (smoothReflection v (smoothReflection w f)) =
      smoothReflection v (smoothReflection w (smoothDirac f)) := by
  rw [smoothDirac_smoothReflection hv (hf.smoothReflection w), smoothDirac_smoothReflection hw hf,
    smoothReflection_neg, neg_neg]

/-! ## The position operator under a reflection -/

/-- The sandwich of an arbitrary vector: `ι (A_w y) = w y w` for a unit `w`. -/
theorem ι_linearSubstMap_reflectionMatrix {w : Fin n → ℝ} (hw : ∑ k, w k ^ 2 = 1)
    (y : EuclideanPoint n) :
    CliffordAlgebra.ι (euclideanQuadraticForm n) (linearSubstMap (reflectionMatrix w) y) =
      CliffordAlgebra.ι (euclideanQuadraticForm n) w *
        CliffordAlgebra.ι (euclideanQuadraticForm n) y *
        CliffordAlgebra.ι (euclideanQuadraticForm n) w := by
  rw [ι_eq_sum_smul_generator, ι_eq_sum_smul_generator y, Finset.mul_sum, Finset.sum_mul]
  simp only [mul_smul_comm, smul_mul_assoc, cliffordSandwich_standardBasisVector hw,
    linearSubstMap_apply, Finset.smul_sum, smul_smul, Finset.sum_smul]
  rw [Finset.sum_comm (f := fun j i => (y j * reflectionMatrix w j i) •
    CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i))]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by
    rw [reflectionMatrix_symm, mul_comm]

/-- **The position operator under a reflection**: `X (R_w f) = −R_w (X f)` for a unit `w`.
Pure algebra — no smoothness is needed. -/
theorem smoothPosition_smoothReflection {w : Fin n → ℝ} (hw : ∑ k, w k ^ 2 = 1)
    (f : EuclideanPoint n → EuclideanCliffordAlgebra n) :
    smoothPosition (smoothReflection w f) = -smoothReflection w (smoothPosition f) := by
  funext y
  have hsq := ι_mul_ι_self_of_unit hw
  simp only [smoothPosition, smoothReflection, Pi.neg_apply,
    ι_linearSubstMap_reflectionMatrix hw y, ← mul_assoc, hsq]
  noncomm_ring

/-- **`[X, L(s)] = 0` for `s = v w`**, on smooth functions.  With
`smoothDirac_smoothReflection_pair` this is [DSS92, II.1.12.2, Proposition 1, p. 221] for the
products of two reflections. -/
theorem smoothPosition_smoothReflection_pair {v w : Fin n → ℝ} (hv : ∑ k, v k ^ 2 = 1)
    (hw : ∑ k, w k ^ 2 = 1) (f : EuclideanPoint n → EuclideanCliffordAlgebra n) :
    smoothPosition (smoothReflection v (smoothReflection w f)) =
      smoothReflection v (smoothReflection w (smoothPosition f)) := by
  rw [smoothPosition_smoothReflection hv, smoothPosition_smoothReflection hw,
    smoothReflection_neg, neg_neg]

/-! ## The `Spin` action -/

/-- The action of `s ∈ spinGroup` on smooth functions, `L(s) f (x) = s f(A_s x)`, with `A_s` the
conjugation matrix of `spinMatrix`. -/
def smoothSpinAction (s : spinGroup (euclideanQuadraticForm n))
    (f : EuclideanPoint n → EuclideanCliffordAlgebra n) :
    EuclideanPoint n → EuclideanCliffordAlgebra n :=
  fun y => (s : EuclideanCliffordAlgebra n) * f (linearSubstMap (spinMatrix s) y)

/-- Realization carries the polynomial `Spin` action to the smooth one. -/
theorem cliffordPolynomialRealize_spinActionLinear (s : spinGroup (euclideanQuadraticForm n))
    (P : CliffordPolynomial n) :
    cliffordPolynomialRealize n (spinActionLinear s P) =
      smoothSpinAction s (cliffordPolynomialRealize n P) := by
  rw [spinActionLinear_apply, cliffordPolynomialRealize_clifford_smul,
    cliffordPolynomialRealize_cliffordLinearSubst]
  rfl

/-- **`[D, L(s)] = 0`** at a point, for every `s ∈ spinGroup`
([DSS92, II.1.12.2, Proposition 1 (ii), p. 221]). -/
theorem smoothDirac_smoothSpinAction_apply (s : spinGroup (euclideanQuadraticForm n))
    (hf : DifferentiableAt ℝ (cliffordCoordinates f) (linearSubstMap (spinMatrix s) x)) :
    smoothDirac (smoothSpinAction s f) x = smoothSpinAction s (smoothDirac f) x :=
  smoothDirac_mul_comp_linearSubstMap_apply
    (sum_spinRow_smul_ι_mul (pinGroup.star_mul_self_of_mem s.2.1) (spinMatrix_spec s)) hf

/-- **`D L(s) = L(s) D`** on smooth functions, for every `s ∈ spinGroup`. -/
theorem smoothDirac_smoothSpinAction (s : spinGroup (euclideanQuadraticForm n))
    (hf : CliffordSmooth f) :
    smoothDirac (smoothSpinAction s f) = smoothSpinAction s (smoothDirac f) :=
  funext fun _ => smoothDirac_smoothSpinAction_apply s (hf.differentiable_cliffordCoordinates _)

theorem CliffordSmooth.smoothSpinAction (s : spinGroup (euclideanQuadraticForm n))
    (hf : CliffordSmooth f) : CliffordSmooth (smoothSpinAction s f) :=
  hf.mul_comp_linearSubstMap _ _

/-- **The `Spin` action preserves monogenicity at a point** ([DSS92, II.1.9.1, p. 201]). -/
theorem SmoothMonogenicAt.smoothSpinAction (s : spinGroup (euclideanQuadraticForm n))
    (hf : SmoothMonogenicAt f (linearSubstMap (spinMatrix s) x)) :
    SmoothMonogenicAt (smoothSpinAction s f) x :=
  hf.mul_comp_linearSubstMap
    (sum_spinRow_smul_ι_mul (pinGroup.star_mul_self_of_mem s.2.1) (spinMatrix_spec s))

/-- **The `Spin` action preserves monogenicity on a neighbourhood**: `f` monogenic near `Ω`
makes `L(s) f` monogenic near `A_s⁻¹(Ω)`. -/
theorem SmoothMonogenicOnNhd.smoothSpinAction (s : spinGroup (euclideanQuadraticForm n))
    (hf : SmoothMonogenicOnNhd f Ω) :
    SmoothMonogenicOnNhd (smoothSpinAction s f) (linearSubstMap (spinMatrix s) ⁻¹' Ω) :=
  fun _ hy => (hf _ hy).smoothSpinAction s

/-- **The `Spin` action preserves smooth monogenicity.** -/
theorem SmoothMonogenic.smoothSpinAction (s : spinGroup (euclideanQuadraticForm n))
    (hf : SmoothMonogenic f) : SmoothMonogenic (smoothSpinAction s f) := by
  rw [← smoothMonogenicOnNhd_univ] at hf ⊢
  exact hf.smoothSpinAction s

/-- The conjugation matrix acts on points as conjugation by `s̄`: `ι (A_s y) = s̄ y s`.  Uses its
orthogonality, `spinColumn_orthonormal`. -/
theorem ι_linearSubstMap_spinMatrix (s : spinGroup (euclideanQuadraticForm n))
    (y : EuclideanPoint n) :
    CliffordAlgebra.ι (euclideanQuadraticForm n) (linearSubstMap (spinMatrix s) y) =
      star (s : EuclideanCliffordAlgebra n) * CliffordAlgebra.ι (euclideanQuadraticForm n) y *
        s := by
  rw [star_mul_ι_mul_of_spinRows (pinGroup.star_mul_self_of_mem s.2.1)
    (pinGroup.mul_star_self_of_mem s.2.1) (spinMatrix_spec s) y]
  congr 1

/-- **`[X, L(s)] = 0` for every `s ∈ spinGroup`**, on smooth functions — pure algebra, no
smoothness.  With `smoothDirac_smoothSpinAction` this is the whole of
[DSS92, II.1.12.2, Proposition 1, p. 221]. -/
theorem smoothPosition_smoothSpinAction (s : spinGroup (euclideanQuadraticForm n))
    (f : EuclideanPoint n → EuclideanCliffordAlgebra n) :
    smoothPosition (smoothSpinAction s f) = smoothSpinAction s (smoothPosition f) := by
  funext y
  simp only [smoothPosition, smoothSpinAction]
  rw [ι_linearSubstMap_spinMatrix]
  set F := f (linearSubstMap (spinMatrix s) y)
  rw [show (s : EuclideanCliffordAlgebra n) *
      (star (s : EuclideanCliffordAlgebra n) * CliffordAlgebra.ι (euclideanQuadraticForm n) y *
        s * F) =
      ((s : EuclideanCliffordAlgebra n) * star (s : EuclideanCliffordAlgebra n)) *
        (CliffordAlgebra.ι (euclideanQuadraticForm n) y * ((s : EuclideanCliffordAlgebra n) * F))
      by noncomm_ring, pinGroup.mul_star_self_of_mem s.2.1, one_mul]

/-- The action of `s` as a real-linear endomorphism of the Clifford-valued functions. -/
def smoothSpinActionLinear (s : spinGroup (euclideanQuadraticForm n)) :
    (EuclideanPoint n → EuclideanCliffordAlgebra n) →ₗ[ℝ]
      (EuclideanPoint n → EuclideanCliffordAlgebra n) where
  toFun := smoothSpinAction s
  map_add' f g := by
    funext y
    simp [smoothSpinAction, mul_add]
  map_smul' r f := by
    funext y
    simp [smoothSpinAction]

@[simp]
theorem smoothSpinActionLinear_apply (s : spinGroup (euclideanQuadraticForm n))
    (f : EuclideanPoint n → EuclideanCliffordAlgebra n) :
    smoothSpinActionLinear s f = smoothSpinAction s f :=
  rfl

/-- **The smooth `Spin` action as a monoid homomorphism**: `L(1) = id`, `L(s t) = L(s) ∘ L(t)`.
As for `spinActionHom`, it is deliberately not a `MulAction` instance. -/
def smoothSpinActionHom (n : ℕ) :
    spinGroup (euclideanQuadraticForm n) →*
      Module.End ℝ (EuclideanPoint n → EuclideanCliffordAlgebra n) where
  toFun := smoothSpinActionLinear
  map_one' := by
    refine LinearMap.ext fun f => funext fun y => ?_
    rw [smoothSpinActionLinear_apply, smoothSpinAction, spinMatrix_one, linearSubstMap_idMatrix,
      show ((1 : spinGroup (euclideanQuadraticForm n)) : EuclideanCliffordAlgebra n) = 1 from rfl,
      one_mul]
    rfl
  map_mul' s t := by
    refine LinearMap.ext fun f => funext fun y => ?_
    rw [mul_apply_eq_comp, smoothSpinActionLinear_apply, smoothSpinActionLinear_apply,
      smoothSpinActionLinear_apply, smoothSpinAction, smoothSpinAction, smoothSpinAction,
      spinMatrix_mul, linearSubstMap_matrixMul,
      show ((s * t : spinGroup (euclideanQuadraticForm n)) : EuclideanCliffordAlgebra n) =
        (s : EuclideanCliffordAlgebra n) * t from rfl, mul_assoc]

end CliffordAnalysis
