/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Smooth.HermiteOrthogonality
public import CliffordAnalysis.Polynomial.FischerScalarPart
public import CliffordAnalysis.Spherical.Restriction

/-!
# Clifford-valued integration and the `L²` pairing on `S^{n−1}`

`ClassicalAnalysis/Sphere/Polar.lean` supplies the surface measure `σ = sphereMeasure n` of the unit sphere and
the factorization of Gaussian integrals of homogeneous functions over `ℝⁿ`; everything there is
for functions with values in a real normed space.  `Cl_{0,n}` carries no norm in this library,
so this file integrates Clifford-valued functions on the sphere the way
`Smooth/HermiteOrthogonality.lean` integrates them on `ℝⁿ`: coordinatewise, in the canonical
monomial basis (`euclideanCliffordCoordinateEquiv`).  On top of that it builds the pairings of
`L²(S^{n−1})`,

`⟨f, g⟩_σ = ∫_{S^{n−1}} f̄ g dσ`  (Clifford-valued, `sphereInner`),
`[⟨f, g⟩_σ]₀ = ∫_{S^{n−1}} [f̄ g]₀ dσ`  (real, `sphereScalarInner`),

with `f̄` the Clifford conjugation and `[·]₀` the scalar part, the same conventions as the
Gaussian inner product `gaussianInner` on `ℝⁿ`, and the bridge between the two.

## Main results

* `sphereIntegral` — the Clifford-valued integral over `σ`, with linearity
  (`sphereIntegral_add`, `sphereIntegral_smul`, …), constants (`sphereIntegral_const`),
  conjugation (`cliffordConj_sphereIntegral`, no hypothesis) and constant Clifford factors on
  either side (`sphereIntegral_mul_left`, `sphereIntegral_mul_right`).
* `continuous_sphereCoordinates_sphereRestrict` — restrictions of Clifford polynomials are
  continuous, hence integrable (`integrable_sphereMeasure_of_continuous`,
  `ClassicalAnalysis/Sphere/Polar.lean`).
* `sphereInner`, `cliffordConj_sphereInner` — the Clifford-valued pairing and its conjugate
  symmetry `⟨f, g⟩‾ = ⟨g, f⟩`; bilinearity (`sphereInner_add_right`, `sphereInner_smul_right`,
  and the left-hand versions).
* `sphereScalarInner` — the real pairing `∫ [f̄ g]₀ dσ`: symmetric (`sphereScalarInner_comm`),
  bilinear, positive (`sphereScalarInner_self_nonneg`) and **definite on continuous functions**
  (`sphereScalarInner_self_eq_zero_iff`); it is the scalar part of `sphereInner` for continuous
  arguments (`sphereScalarInner_eq_cliffordScalarCoord_sphereInner`).
* `hermiteInner_eq_smul_sphereInner` — **the bridge**: for homogeneous Clifford polynomials `P`,
  `Q` of degrees `k`, `l` and `0 < n`,
  `⟨P, Q⟩_{e^{−|x|²/2}} = 2^{(n+k+l)/2−1} Γ((n+k+l)/2) · ⟨P|_S, Q|_S⟩_σ`,
  from `integral_gaussian_smul_homogeneous`; the factor is positive
  (`gaussianRadialFactor_pos`), so `hermiteInner_eq_zero_iff_sphereInner_eq_zero` turns Gaussian
  orthogonality into sphere orthogonality and back.
* `cliffordCoordIntegral` — the Clifford-valued integral against any measure, coordinatewise,
  `sphereIntegral` for `σ` (`cliffordCoordIntegral_sphereMeasure`), with linearity and
  real-linear maps commuting with it (`cliffordCoordIntegral_linearMap`).

## What is not here

No orthogonality theorem on the sphere is stated: that spherical monogenics (or harmonics) of
different degrees are `σ`-orthogonal follows from `hermiteInner_eq_zero_of_ne` and the bridge,
and is left to the modules that need it.  No completeness, no `L²(σ)` as a Hilbert space
(the pairings are on functions, not on `Lp` classes), and no closed-form norms (`docs/plan.md`
§4, items 1 and 4).  Definiteness is proved for continuous functions only, which is all the
polynomial theory needs.  The hypothesis `0 < n` of the bridge is genuine: for `n = 0` the sphere
is empty while `ℝ⁰` is a point.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open MeasureTheory Set

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

/-! ## Clifford-valued functions on the sphere, in coordinates -/

/-- The coordinate representation of a Clifford-valued function on the unit sphere, in the
canonical monomial basis: the sphere analogue of `cliffordCoordinates`. -/
def sphereCoordinates (F : unitSphere n → EuclideanCliffordAlgebra n) :
    unitSphere n → EuclideanCliffordCoordinates n :=
  fun ω => euclideanCliffordCoordinateEquiv n (F ω)

/-- Value of the coordinate representation; true by `rfl`. -/
@[simp]
theorem sphereCoordinates_apply (F : unitSphere n → EuclideanCliffordAlgebra n)
    (ω : unitSphere n) :
    sphereCoordinates F ω = euclideanCliffordCoordinateEquiv n (F ω) :=
  rfl

/-! ## The Clifford-valued integral over `σ` -/

/-- The Clifford-valued integral `∫_{S^{n−1}} F dσ`, taken coordinatewise; the sphere analogue of
`cliffordIntegral`. -/
def sphereIntegral (F : unitSphere n → EuclideanCliffordAlgebra n) :
    EuclideanCliffordAlgebra n :=
  (euclideanCliffordCoordinateEquiv n).symm (∫ ω, sphereCoordinates F ω ∂sphereMeasure n)

/-- The coordinates of the integral are the integrals of the coordinates. -/
theorem euclideanCliffordCoordinateEquiv_sphereIntegral
    (F : unitSphere n → EuclideanCliffordAlgebra n) :
    euclideanCliffordCoordinateEquiv n (sphereIntegral F) =
      ∫ ω, sphereCoordinates F ω ∂sphereMeasure n := by
  rw [sphereIntegral, LinearEquiv.apply_symm_apply]

/-- A coordinate of a sphere integral vanishes when it vanishes almost everywhere on the
integrand. -/
theorem coord_sphereIntegral_eq_zero {F : unitSphere n → EuclideanCliffordAlgebra n}
    {A : Finset (Fin n)} (hF : ∀ᵐ ζ ∂sphereMeasure n, euclideanCliffordCoordinateEquiv n (F ζ) A = 0) :
    euclideanCliffordCoordinateEquiv n (sphereIntegral F) A = 0 := by
  rw [euclideanCliffordCoordinateEquiv_sphereIntegral]
  by_cases hi : Integrable (sphereCoordinates F) (sphereMeasure n)
  · have := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin n) => ℝ) A).integral_comp_comm hi
    simp only [ContinuousLinearMap.proj_apply] at this
    rw [← this]
    exact integral_eq_zero_of_ae (hF.mono fun ζ h => h)
  · rw [integral_undef hi]; rfl

/-- The integral is additive, for integrable summands. -/
theorem sphereIntegral_add {F G : unitSphere n → EuclideanCliffordAlgebra n}
    (hF : Integrable (sphereCoordinates F) (sphereMeasure n))
    (hG : Integrable (sphereCoordinates G) (sphereMeasure n)) :
    sphereIntegral (fun ω => F ω + G ω) = sphereIntegral F + sphereIntegral G := by
  have h : sphereCoordinates (fun ω => F ω + G ω) =
      fun ω => sphereCoordinates F ω + sphereCoordinates G ω := by
    funext ω; simp
  rw [sphereIntegral, h, integral_add hF hG, map_add, ← sphereIntegral, ← sphereIntegral]

/-- The integral is real-homogeneous; no integrability is needed. -/
theorem sphereIntegral_smul (c : ℝ) (F : unitSphere n → EuclideanCliffordAlgebra n) :
    sphereIntegral (fun ω => c • F ω) = c • sphereIntegral F := by
  have h : sphereCoordinates (fun ω => c • F ω) = fun ω => c • sphereCoordinates F ω := by
    funext ω; simp
  rw [sphereIntegral, h, integral_smul, map_smul, ← sphereIntegral]

/-- The integral commutes with negation. -/
theorem sphereIntegral_neg (F : unitSphere n → EuclideanCliffordAlgebra n) :
    sphereIntegral (fun ω => -F ω) = -sphereIntegral F := by
  simpa using sphereIntegral_smul (-1) F

/-- The integral is subtractive, for integrable arguments. -/
theorem sphereIntegral_sub {F G : unitSphere n → EuclideanCliffordAlgebra n}
    (hF : Integrable (sphereCoordinates F) (sphereMeasure n))
    (hG : Integrable (sphereCoordinates G) (sphereMeasure n)) :
    sphereIntegral (fun ω => F ω - G ω) = sphereIntegral F - sphereIntegral G := by
  have hG' : Integrable (sphereCoordinates fun ω => -G ω) (sphereMeasure n) := by
    have h : sphereCoordinates (fun ω => -G ω) = fun ω => -sphereCoordinates G ω := by
      funext ω; simp
    rw [h]; exact hG.neg
  simp only [sub_eq_add_neg]
  rw [sphereIntegral_add hF hG', sphereIntegral_neg]

/-- The integral of `0` is `0`. -/
@[simp]
theorem sphereIntegral_zero :
    sphereIntegral (fun _ : unitSphere n => (0 : EuclideanCliffordAlgebra n)) = 0 := by
  simpa using sphereIntegral_smul 0 (fun _ : unitSphere n => (0 : EuclideanCliffordAlgebra n))

/-- **Constants**: `∫_{S^{n−1}} a dσ = σ(S^{n−1}) a`. -/
theorem sphereIntegral_const (a : EuclideanCliffordAlgebra n) :
    sphereIntegral (fun _ : unitSphere n => a) = (sphereMeasure n).real univ • a := by
  apply (euclideanCliffordCoordinateEquiv n).injective
  rw [euclideanCliffordCoordinateEquiv_sphereIntegral, map_smul]
  simp only [sphereCoordinates_apply, integral_const]

/-- Every real-linear map of `Cl_{0,n}` commutes with the integral of an integrable function. -/
theorem linearMap_sphereIntegral (L : EuclideanCliffordAlgebra n →ₗ[ℝ] EuclideanCliffordAlgebra n)
    {F : unitSphere n → EuclideanCliffordAlgebra n}
    (hF : Integrable (sphereCoordinates F) (sphereMeasure n)) :
    L (sphereIntegral F) = sphereIntegral fun ω => L (F ω) := by
  apply (euclideanCliffordCoordinateEquiv n).injective
  have h := (cliffordCoordinateMap L).integral_comp_comm hF
  rw [euclideanCliffordCoordinateEquiv_sphereIntegral]
  rw [← cliffordCoordinateMap_apply, euclideanCliffordCoordinateEquiv_sphereIntegral, ← h]
  simp only [sphereCoordinates_apply, cliffordCoordinateMap_apply]

/-- A real-linear functional of `Cl_{0,n}` (for instance the scalar part) commutes with the
integral of an integrable function. -/
theorem linearFunctional_sphereIntegral (L : EuclideanCliffordAlgebra n →ₗ[ℝ] ℝ)
    {F : unitSphere n → EuclideanCliffordAlgebra n}
    (hF : Integrable (sphereCoordinates F) (sphereMeasure n)) :
    L (sphereIntegral F) = ∫ ω, L (F ω) ∂sphereMeasure n := by
  set L' : EuclideanCliffordCoordinates n →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    (L ∘ₗ (euclideanCliffordCoordinateEquiv n).symm.toLinearMap)
  have h := L'.integral_comp_comm hF
  simp only [L', LinearMap.coe_toContinuousLinearMap', LinearMap.coe_comp,
    LinearEquiv.coe_coe, Function.comp_apply, sphereCoordinates_apply,
    LinearEquiv.symm_apply_apply] at h
  rw [h, sphereIntegral]
  rfl

/-- **A constant Clifford factor on the left comes out**: `∫ a F dσ = a ∫ F dσ`. -/
theorem sphereIntegral_mul_left (a : EuclideanCliffordAlgebra n)
    {F : unitSphere n → EuclideanCliffordAlgebra n}
    (hF : Integrable (sphereCoordinates F) (sphereMeasure n)) :
    sphereIntegral (fun ω => a * F ω) = a * sphereIntegral F :=
  (linearMap_sphereIntegral (LinearMap.mulLeft ℝ a) hF).symm

/-- **A constant Clifford factor on the right comes out**: `∫ F a dσ = (∫ F dσ) a`. -/
theorem sphereIntegral_mul_right (a : EuclideanCliffordAlgebra n)
    {F : unitSphere n → EuclideanCliffordAlgebra n}
    (hF : Integrable (sphereCoordinates F) (sphereMeasure n)) :
    sphereIntegral (fun ω => F ω * a) = sphereIntegral F * a :=
  (linearMap_sphereIntegral (LinearMap.mulRight ℝ a) hF).symm

/-- **Conjugation commutes with the integral**, with no hypothesis: on coordinates it is a
continuous linear *equivalence*. -/
theorem cliffordConj_sphereIntegral (F : unitSphere n → EuclideanCliffordAlgebra n) :
    cliffordConj (sphereIntegral F) = sphereIntegral fun ω => cliffordConj (F ω) := by
  apply (euclideanCliffordCoordinateEquiv n).injective
  rw [← cliffordConjCoordinates_apply, euclideanCliffordCoordinateEquiv_sphereIntegral,
    euclideanCliffordCoordinateEquiv_sphereIntegral]
  simp only [sphereCoordinates_apply, ← cliffordConjCoordinates_apply]
  exact (ContinuousLinearEquiv.integral_comp_comm _ _).symm

/-! ## Continuity and integrability -/

/-- Continuous Clifford-valued functions on the sphere are integrable. -/
theorem integrable_sphereCoordinates {F : unitSphere n → EuclideanCliffordAlgebra n}
    (hF : Continuous (sphereCoordinates F)) :
    Integrable (sphereCoordinates F) (sphereMeasure n) :=
  integrable_sphereMeasure_of_continuous hF

/-- **Restrictions of Clifford polynomials are continuous** on the sphere: realizations are
smooth on `ℝⁿ` (`cliffordPolynomialRealize_smooth`). -/
theorem continuous_sphereCoordinates_sphereRestrict (P : CliffordPolynomial n) :
    Continuous (sphereCoordinates (sphereRestrict n P)) :=
  (cliffordPolynomialRealize_smooth P).continuous.comp
    ((euclideanSpaceEquiv n).continuous.comp continuous_subtype_val)

/-- Restrictions of Clifford polynomials are `σ`-integrable. -/
theorem integrable_sphereCoordinates_sphereRestrict (P : CliffordPolynomial n) :
    Integrable (sphereCoordinates (sphereRestrict n P)) (sphereMeasure n) :=
  integrable_sphereCoordinates (continuous_sphereCoordinates_sphereRestrict P)

/-- Products of continuous Clifford-valued functions are continuous: the product is the
bilinear map `cliffordCoordinateMul` of finite-dimensional spaces. -/
theorem continuous_sphereCoordinates_mul {F G : unitSphere n → EuclideanCliffordAlgebra n}
    (hF : Continuous (sphereCoordinates F)) (hG : Continuous (sphereCoordinates G)) :
    Continuous (sphereCoordinates fun ω => F ω * G ω) := by
  have hmul : Continuous (cliffordCoordinateMul (n := n)) :=
    LinearMap.continuous_of_finiteDimensional _
  have h : sphereCoordinates (fun ω => F ω * G ω) =
      fun ω => cliffordCoordinateMul (sphereCoordinates F ω) (sphereCoordinates G ω) := by
    funext ω; simp
  rw [h]; exact (hmul.comp hF).clm_apply hG

/-- The conjugate of a continuous Clifford-valued function is continuous. -/
theorem continuous_sphereCoordinates_cliffordConj
    {F : unitSphere n → EuclideanCliffordAlgebra n} (hF : Continuous (sphereCoordinates F)) :
    Continuous (sphereCoordinates fun ω => cliffordConj (F ω)) := by
  have h : sphereCoordinates (fun ω => cliffordConj (F ω)) =
      fun ω => cliffordConjCoordinates n (sphereCoordinates F ω) := by
    funext ω; simp [cliffordConjCoordinates_apply]
  rw [h]; exact (cliffordConjCoordinates n).continuous.comp hF

/-- The scalar part of a continuous Clifford-valued function is continuous. -/
theorem continuous_cliffordScalarCoord {F : unitSphere n → EuclideanCliffordAlgebra n}
    (hF : Continuous (sphereCoordinates F)) :
    Continuous fun ω => cliffordScalarCoord n (F ω) := by
  refine ((scalarCoordL n).continuous.comp hF).congr fun ω => ?_
  simp [scalarCoordL]

/-! ## The Clifford-valued pairing -/

/-- **The Clifford-valued `L²(σ)` pairing** `⟨f, g⟩_σ = ∫_{S^{n−1}} f̄ g dσ`: the sphere analogue
of the Gaussian inner product `gaussianInner`, with the same conjugation on the same side. -/
def sphereInner (f g : unitSphere n → EuclideanCliffordAlgebra n) : EuclideanCliffordAlgebra n :=
  sphereIntegral fun ω => cliffordConj (f ω) * g ω

/-- The integrand of the pairing of continuous functions is continuous. -/
theorem continuous_sphereCoordinates_cliffordConj_mul
    {f g : unitSphere n → EuclideanCliffordAlgebra n}
    (hf : Continuous (sphereCoordinates f)) (hg : Continuous (sphereCoordinates g)) :
    Continuous (sphereCoordinates fun ω => cliffordConj (f ω) * g ω) :=
  continuous_sphereCoordinates_mul (continuous_sphereCoordinates_cliffordConj hf) hg

/-- **The pairing is conjugate-symmetric**: `⟨f, g⟩_σ‾ = ⟨g, f⟩_σ`, with no hypothesis. -/
theorem cliffordConj_sphereInner (f g : unitSphere n → EuclideanCliffordAlgebra n) :
    cliffordConj (sphereInner f g) = sphereInner g f := by
  rw [sphereInner, cliffordConj_sphereIntegral, sphereInner]
  congr 1
  funext ω
  rw [cliffordConj_mul, cliffordConj_cliffordConj]

/-- The pairing is additive in its second argument, for continuous functions. -/
theorem sphereInner_add_right {f g₁ g₂ : unitSphere n → EuclideanCliffordAlgebra n}
    (hf : Continuous (sphereCoordinates f)) (hg₁ : Continuous (sphereCoordinates g₁))
    (hg₂ : Continuous (sphereCoordinates g₂)) :
    sphereInner f (g₁ + g₂) = sphereInner f g₁ + sphereInner f g₂ := by
  rw [sphereInner, sphereInner, sphereInner, ← sphereIntegral_add
    (integrable_sphereCoordinates (continuous_sphereCoordinates_cliffordConj_mul hf hg₁))
    (integrable_sphereCoordinates (continuous_sphereCoordinates_cliffordConj_mul hf hg₂))]
  simp only [Pi.add_apply, mul_add]

/-- The pairing is additive in its first argument, for continuous functions. -/
theorem sphereInner_add_left {f₁ f₂ g : unitSphere n → EuclideanCliffordAlgebra n}
    (hf₁ : Continuous (sphereCoordinates f₁)) (hf₂ : Continuous (sphereCoordinates f₂))
    (hg : Continuous (sphereCoordinates g)) :
    sphereInner (f₁ + f₂) g = sphereInner f₁ g + sphereInner f₂ g := by
  rw [← cliffordConj_sphereInner g, sphereInner_add_right hg hf₁ hf₂, map_add,
    cliffordConj_sphereInner, cliffordConj_sphereInner]

/-- The pairing is real-homogeneous in its second argument; no hypothesis. -/
theorem sphereInner_smul_right (c : ℝ) (f g : unitSphere n → EuclideanCliffordAlgebra n) :
    sphereInner f (c • g) = c • sphereInner f g := by
  rw [sphereInner, sphereInner, ← sphereIntegral_smul]
  simp only [Pi.smul_apply, mul_smul_comm]

/-- The pairing is real-homogeneous in its first argument; no hypothesis. -/
theorem sphereInner_smul_left (c : ℝ) (f g : unitSphere n → EuclideanCliffordAlgebra n) :
    sphereInner (c • f) g = c • sphereInner f g := by
  rw [← cliffordConj_sphereInner g, sphereInner_smul_right, map_smul, cliffordConj_sphereInner]

/-- **The pairing is right Clifford-linear**: `⟨f, g a⟩_σ = ⟨f, g⟩_σ a`, for continuous
functions. -/
theorem sphereInner_mul_right {f g : unitSphere n → EuclideanCliffordAlgebra n}
    (hf : Continuous (sphereCoordinates f)) (hg : Continuous (sphereCoordinates g))
    (a : EuclideanCliffordAlgebra n) :
    sphereInner f (fun ω => g ω * a) = sphereInner f g * a := by
  rw [sphereInner, sphereInner, ← sphereIntegral_mul_right a
    (integrable_sphereCoordinates (continuous_sphereCoordinates_cliffordConj_mul hf hg))]
  simp only [mul_assoc]

/-- The pairing of constants: `⟨a, b⟩_σ = σ(S^{n−1}) ā b`. -/
theorem sphereInner_const (a b : EuclideanCliffordAlgebra n) :
    sphereInner (fun _ : unitSphere n => a) (fun _ => b) =
      (sphereMeasure n).real univ • (cliffordConj a * b) :=
  sphereIntegral_const _

/-! ## The real pairing -/

/-- `[ā b]₀ = [b̄ a]₀`: the scalar part of the conjugate product is symmetric. -/
theorem cliffordScalarCoord_cliffordConj_mul_comm (a b : EuclideanCliffordAlgebra n) :
    cliffordScalarCoord n (cliffordConj a * b) = cliffordScalarCoord n (cliffordConj b * a) := by
  rw [cliffordScalarCoord_cliffordConj_mul, cliffordScalarCoord_cliffordConj_mul]
  exact Finset.sum_congr rfl fun S _ => mul_comm _ _

/-- **The real `L²(σ)` pairing** `∫_{S^{n−1}} [f̄ g]₀ dσ`; for continuous `f`, `g` it is the
scalar part of `sphereInner f g` (`sphereScalarInner_eq_cliffordScalarCoord_sphereInner`). -/
def sphereScalarInner (f g : unitSphere n → EuclideanCliffordAlgebra n) : ℝ :=
  ∫ ω, cliffordScalarCoord n (cliffordConj (f ω) * g ω) ∂sphereMeasure n

/-- The real pairing is the scalar part of the Clifford-valued one, for continuous functions. -/
theorem sphereScalarInner_eq_cliffordScalarCoord_sphereInner
    {f g : unitSphere n → EuclideanCliffordAlgebra n}
    (hf : Continuous (sphereCoordinates f)) (hg : Continuous (sphereCoordinates g)) :
    sphereScalarInner f g = cliffordScalarCoord n (sphereInner f g) := by
  rw [sphereInner, linearFunctional_sphereIntegral _
    (integrable_sphereCoordinates (continuous_sphereCoordinates_cliffordConj_mul hf hg)),
    sphereScalarInner]

/-- The integrand of the real pairing of continuous functions is integrable. -/
theorem integrable_cliffordScalarCoord_cliffordConj_mul
    {f g : unitSphere n → EuclideanCliffordAlgebra n}
    (hf : Continuous (sphereCoordinates f)) (hg : Continuous (sphereCoordinates g)) :
    Integrable (fun ω => cliffordScalarCoord n (cliffordConj (f ω) * g ω)) (sphereMeasure n) :=
  integrable_sphereMeasure_of_continuous
    (continuous_cliffordScalarCoord (continuous_sphereCoordinates_cliffordConj_mul hf hg))

/-- **The real pairing is symmetric**, with no hypothesis. -/
theorem sphereScalarInner_comm (f g : unitSphere n → EuclideanCliffordAlgebra n) :
    sphereScalarInner f g = sphereScalarInner g f := by
  simp only [sphereScalarInner, cliffordScalarCoord_cliffordConj_mul_comm (f _)]

/-- The real pairing is additive in its second argument, for continuous functions. -/
theorem sphereScalarInner_add_right {f g₁ g₂ : unitSphere n → EuclideanCliffordAlgebra n}
    (hf : Continuous (sphereCoordinates f)) (hg₁ : Continuous (sphereCoordinates g₁))
    (hg₂ : Continuous (sphereCoordinates g₂)) :
    sphereScalarInner f (g₁ + g₂) = sphereScalarInner f g₁ + sphereScalarInner f g₂ := by
  rw [sphereScalarInner, sphereScalarInner, sphereScalarInner, ← integral_add
    (integrable_cliffordScalarCoord_cliffordConj_mul hf hg₁)
    (integrable_cliffordScalarCoord_cliffordConj_mul hf hg₂)]
  simp only [Pi.add_apply, mul_add, map_add]

/-- The real pairing is additive in its first argument, for continuous functions. -/
theorem sphereScalarInner_add_left {f₁ f₂ g : unitSphere n → EuclideanCliffordAlgebra n}
    (hf₁ : Continuous (sphereCoordinates f₁)) (hf₂ : Continuous (sphereCoordinates f₂))
    (hg : Continuous (sphereCoordinates g)) :
    sphereScalarInner (f₁ + f₂) g = sphereScalarInner f₁ g + sphereScalarInner f₂ g := by
  rw [sphereScalarInner_comm, sphereScalarInner_add_right hg hf₁ hf₂, sphereScalarInner_comm g,
    sphereScalarInner_comm g]

/-- The real pairing is homogeneous in its second argument; no hypothesis. -/
theorem sphereScalarInner_smul_right (c : ℝ) (f g : unitSphere n → EuclideanCliffordAlgebra n) :
    sphereScalarInner f (c • g) = c * sphereScalarInner f g := by
  rw [sphereScalarInner, sphereScalarInner, ← integral_const_mul]
  simp only [Pi.smul_apply, mul_smul_comm, map_smul, smul_eq_mul]

/-- The real pairing is homogeneous in its first argument; no hypothesis. -/
theorem sphereScalarInner_smul_left (c : ℝ) (f g : unitSphere n → EuclideanCliffordAlgebra n) :
    sphereScalarInner (c • f) g = c * sphereScalarInner f g := by
  rw [sphereScalarInner_comm, sphereScalarInner_smul_right, sphereScalarInner_comm]

/-- **Positivity**: `∫ [f̄ f]₀ dσ ≥ 0` for every `f`, since `[ā a]₀ = ∑_S a_S² ≥ 0`. -/
theorem sphereScalarInner_self_nonneg (f : unitSphere n → EuclideanCliffordAlgebra n) :
    0 ≤ sphereScalarInner f f :=
  integral_nonneg fun ω => cliffordScalarCoord_cliffordConj_mul_self_nonneg (f ω)

/-- **Definiteness on continuous functions**: for continuous `f`, `∫ [f̄ f]₀ dσ = 0` only if
`f = 0`.  The integrand is continuous, nonnegative and vanishes `σ`-almost everywhere, hence
everywhere because `σ` has full support; and `[ā a]₀ = 0` forces `a = 0`. -/
theorem sphereScalarInner_self_eq_zero_iff {f : unitSphere n → EuclideanCliffordAlgebra n}
    (hf : Continuous (sphereCoordinates f)) :
    sphereScalarInner f f = 0 ↔ f = 0 := by
  constructor
  · intro h
    have hint := integrable_cliffordScalarCoord_cliffordConj_mul hf hf
    have hae := (integral_eq_zero_iff_of_nonneg
      (fun ω => cliffordScalarCoord_cliffordConj_mul_self_nonneg (f ω)) hint).1 h
    have hcont :=
      continuous_cliffordScalarCoord (continuous_sphereCoordinates_cliffordConj_mul hf hf)
    have heq := (hcont.ae_eq_iff_eq (sphereMeasure n) continuous_const).1 hae
    funext ω
    exact (cliffordScalarCoord_cliffordConj_mul_self_eq_zero_iff (f ω)).1 (congrFun heq ω)
  · rintro rfl
    simp [sphereScalarInner]

/-- A continuous nonzero function has positive real norm-square. -/
theorem sphereScalarInner_self_pos {f : unitSphere n → EuclideanCliffordAlgebra n}
    (hf : Continuous (sphereCoordinates f)) (hf0 : f ≠ 0) :
    0 < sphereScalarInner f f :=
  lt_of_le_of_ne (sphereScalarInner_self_nonneg f)
    fun h => hf0 ((sphereScalarInner_self_eq_zero_iff hf).1 h.symm)

/-! ## The bridge from the Gaussian inner product -/

/-- **The Gaussian inner product of homogeneous polynomials is a sphere pairing.**  For `0 < n`
and Clifford polynomials `P`, `Q` homogeneous of degrees `k`, `l`,

`∫_{ℝⁿ} P̄ Q e^{−|x|²/2} dx = 2^{(n+k+l)/2−1} Γ((n+k+l)/2) · ∫_{S^{n−1}} P̄ Q dσ`.

`P̄ Q` is homogeneous of degree `k + l`, so this is `integral_gaussian_smul_homogeneous` applied
coordinatewise. -/
theorem hermiteInner_eq_smul_sphereInner (hn : 0 < n) {k l : ℕ} {P Q : CliffordPolynomial n}
    (hP : P ∈ homogeneousCliffordSubmodule n k) (hQ : Q ∈ homogeneousCliffordSubmodule n l) :
    hermiteInner P Q =
      gaussianRadialFactor (n + k + l) • sphereInner (sphereRestrict n P) (sphereRestrict n Q) := by
  set f : EuclideanPoint n → EuclideanCliffordCoordinates n := fun x =>
    euclideanCliffordCoordinateEquiv n
      (cliffordConj (cliffordPolynomialRealize n P x) * cliffordPolynomialRealize n Q x)
  have hf : ∀ ω : unitSphere n, ∀ r : ℝ, 0 < r →
      f (r • euclideanSpaceEquiv n ω) = r ^ (k + l) • f (euclideanSpaceEquiv n ω) := by
    intro ω r _
    simp only [f, cliffordPolynomialRealize_smul_of_mem_homogeneous hP,
      cliffordPolynomialRealize_smul_of_mem_homogeneous hQ, map_smul, smul_mul_smul_comm,
      pow_add]
  have h := integral_gaussian_smul_homogeneous hn f (k + l) hf
  have hcast : ((n : ℝ) + ((k + l : ℕ) : ℝ)) = ((n + k + l : ℕ) : ℝ) := by push_cast; ring
  rw [hcast] at h
  rw [hermiteInner, gaussianInner, cliffordIntegral]
  simp only [map_smul]
  rw [h, map_smul, gaussianRadialFactor, sphereInner, sphereIntegral]
  rfl

/-- **Gaussian orthogonality is sphere orthogonality**, for homogeneous polynomials and `0 < n`:
the radial factor is positive. -/
theorem hermiteInner_eq_zero_iff_sphereInner_eq_zero (hn : 0 < n) {k l : ℕ}
    {P Q : CliffordPolynomial n}
    (hP : P ∈ homogeneousCliffordSubmodule n k) (hQ : Q ∈ homogeneousCliffordSubmodule n l) :
    hermiteInner P Q = 0 ↔ sphereInner (sphereRestrict n P) (sphereRestrict n Q) = 0 := by
  rw [hermiteInner_eq_smul_sphereInner hn hP hQ,
    smul_eq_zero_iff_right (gaussianRadialFactor_pos (by omega)).ne']

/-- The bridge for the real pairings: `[⟨P, Q⟩]₀ = 2^{(n+k+l)/2−1} Γ((n+k+l)/2) · ∫ [P̄ Q]₀ dσ`. -/
theorem cliffordScalarCoord_hermiteInner_eq_mul_sphereScalarInner (hn : 0 < n) {k l : ℕ}
    {P Q : CliffordPolynomial n}
    (hP : P ∈ homogeneousCliffordSubmodule n k) (hQ : Q ∈ homogeneousCliffordSubmodule n l) :
    cliffordScalarCoord n (hermiteInner P Q) =
      gaussianRadialFactor (n + k + l) *
        sphereScalarInner (sphereRestrict n P) (sphereRestrict n Q) := by
  rw [hermiteInner_eq_smul_sphereInner hn hP hQ, map_smul, smul_eq_mul,
    sphereScalarInner_eq_cliffordScalarCoord_sphereInner
      (continuous_sphereCoordinates_sphereRestrict P)
      (continuous_sphereCoordinates_sphereRestrict Q)]

/-- **A normalized constant**: for `0 < n`, the constant `P = σ(S^{n−1})^{−1/2}` is a homogeneous
monogenic of degree `0` with `∫_{S^{n−1}} P̄ P dσ = 1`, the normalization of [DSS92, III.1.1.4,
p. 290]. -/
theorem exists_mem_homogeneousMonogenicSubmodule_zero_sphereInner_self_eq_one (hn : 0 < n) :
    ∃ P ∈ homogeneousMonogenicSubmodule n 0,
      sphereInner (sphereRestrict n P) (sphereRestrict n P) = 1 := by
  have hA := sphereMeasure_real_univ_pos hn
  set c := (Real.sqrt ((sphereMeasure n).real univ))⁻¹
  refine ⟨CliffordPolynomial.ofClifford (c • (1 : EuclideanCliffordAlgebra n)),
    (mem_homogeneousMonogenicSubmodule _).2
      ⟨CliffordPolynomial.ofClifford_mem_degree_zero _, polynomialDirac_ofClifford _⟩, ?_⟩
  have hr : sphereRestrict n
      (CliffordPolynomial.ofClifford (c • (1 : EuclideanCliffordAlgebra n))) =
        fun _ => c • (1 : EuclideanCliffordAlgebra n) := by
    funext u
    simp [CliffordPolynomial.ofClifford]
  have hc : (sphereMeasure n).real univ * (c * c) = 1 := by
    rw [← mul_inv, Real.mul_self_sqrt hA.le, mul_inv_cancel₀ hA.ne']
  rw [hr, sphereInner_const, map_smul, cliffordConj_one, smul_mul_smul_comm, one_mul, smul_smul,
    hc, one_smul]

/-! ## Clifford-valued integrals against a measure, in coordinates -/

section Integral

variable {M : ℕ} {X : Type*} [MeasurableSpace X]

/-- The Clifford-valued integral `∫ F dμ`, coordinatewise in the monomial basis. -/
def cliffordCoordIntegral (μ : Measure X) (F : X → EuclideanCliffordAlgebra M) :
    EuclideanCliffordAlgebra M :=
  (euclideanCliffordCoordinateEquiv M).symm (∫ x, euclideanCliffordCoordinateEquiv M (F x) ∂μ)

theorem euclideanCliffordCoordinateEquiv_cliffordCoordIntegral (μ : Measure X)
    (F : X → EuclideanCliffordAlgebra M) :
    euclideanCliffordCoordinateEquiv M (cliffordCoordIntegral μ F) =
      ∫ x, euclideanCliffordCoordinateEquiv M (F x) ∂μ := by
  rw [cliffordCoordIntegral, LinearEquiv.apply_symm_apply]

/-- On the sphere, `cliffordCoordIntegral` is `sphereIntegral`. -/
theorem cliffordCoordIntegral_sphereMeasure {n : ℕ}
    (F : unitSphere n → EuclideanCliffordAlgebra n) :
    cliffordCoordIntegral (sphereMeasure n) F = sphereIntegral F :=
  rfl

/-- A real-linear map between Clifford algebras commutes with the integral. -/
theorem cliffordCoordIntegral_linearMap {M' : ℕ}
    (L : EuclideanCliffordAlgebra M →ₗ[ℝ] EuclideanCliffordAlgebra M') {μ : Measure X}
    {F : X → EuclideanCliffordAlgebra M}
    (hF : Integrable (fun x => euclideanCliffordCoordinateEquiv M (F x)) μ) :
    cliffordCoordIntegral μ (fun x => L (F x)) = L (cliffordCoordIntegral μ F) := by
  set L' : EuclideanCliffordCoordinates M →L[ℝ] EuclideanCliffordCoordinates M' :=
    LinearMap.toContinuousLinearMap ((euclideanCliffordCoordinateEquiv M').toLinearMap ∘ₗ L ∘ₗ
      (euclideanCliffordCoordinateEquiv M).symm.toLinearMap)
  have hL : ∀ c, L' (euclideanCliffordCoordinateEquiv M c) =
      euclideanCliffordCoordinateEquiv M' (L c) := fun c => by simp [L']
  apply (euclideanCliffordCoordinateEquiv M').injective
  rw [euclideanCliffordCoordinateEquiv_cliffordCoordIntegral, ← hL,
    euclideanCliffordCoordinateEquiv_cliffordCoordIntegral, ← L'.integral_comp_comm hF]
  simp only [hL]

/-- A constant Clifford factor on the left comes out. -/
theorem cliffordCoordIntegral_mul_left (a : EuclideanCliffordAlgebra M) {μ : Measure X}
    {F : X → EuclideanCliffordAlgebra M}
    (hF : Integrable (fun x => euclideanCliffordCoordinateEquiv M (F x)) μ) :
    cliffordCoordIntegral μ (fun x => a * F x) = a * cliffordCoordIntegral μ F :=
  cliffordCoordIntegral_linearMap (LinearMap.mulLeft ℝ a) hF

/-- Real factors come out, with no hypothesis. -/
theorem cliffordCoordIntegral_smul (c : ℝ) (μ : Measure X) (F : X → EuclideanCliffordAlgebra M) :
    cliffordCoordIntegral μ (fun x => c • F x) = c • cliffordCoordIntegral μ F := by
  simp only [cliffordCoordIntegral, map_smul, integral_smul]

/-- Integrability passes through a real-linear map between Clifford algebras. -/
theorem integrable_coord_linearMap {M' : ℕ}
    (L : EuclideanCliffordAlgebra M →ₗ[ℝ] EuclideanCliffordAlgebra M') {μ : Measure X}
    {F : X → EuclideanCliffordAlgebra M}
    (hF : Integrable (fun x => euclideanCliffordCoordinateEquiv M (F x)) μ) :
    Integrable (fun x => euclideanCliffordCoordinateEquiv M' (L (F x))) μ := by
  set L' : EuclideanCliffordCoordinates M →L[ℝ] EuclideanCliffordCoordinates M' :=
    LinearMap.toContinuousLinearMap ((euclideanCliffordCoordinateEquiv M').toLinearMap ∘ₗ L ∘ₗ
      (euclideanCliffordCoordinateEquiv M).symm.toLinearMap)
  have hL : ∀ c, L' (euclideanCliffordCoordinateEquiv M c) =
      euclideanCliffordCoordinateEquiv M' (L c) := fun c => by simp [L']
  simpa only [hL] using L'.integrable_comp hF

/-- The integral is additive, for integrable summands. -/
theorem cliffordCoordIntegral_add {μ : Measure X} {F G : X → EuclideanCliffordAlgebra M}
    (hF : Integrable (fun x => euclideanCliffordCoordinateEquiv M (F x)) μ)
    (hG : Integrable (fun x => euclideanCliffordCoordinateEquiv M (G x)) μ) :
    cliffordCoordIntegral μ (fun x => F x + G x) =
      cliffordCoordIntegral μ F + cliffordCoordIntegral μ G := by
  apply (euclideanCliffordCoordinateEquiv M).injective
  simp only [euclideanCliffordCoordinateEquiv_cliffordCoordIntegral, map_add]
  exact integral_add hF hG

/-- The integral of a finite sum of integrable functions. -/
theorem cliffordCoordIntegral_finset_sum {ι : Type*} (t : Finset ι) {μ : Measure X}
    {F : ι → X → EuclideanCliffordAlgebra M}
    (hF : ∀ i ∈ t, Integrable (fun x => euclideanCliffordCoordinateEquiv M (F i x)) μ) :
    cliffordCoordIntegral μ (fun x => ∑ i ∈ t, F i x) = ∑ i ∈ t, cliffordCoordIntegral μ (F i) := by
  apply (euclideanCliffordCoordinateEquiv M).injective
  simp only [euclideanCliffordCoordinateEquiv_cliffordCoordIntegral, map_sum]
  exact integral_finsetSum _ hF

end Integral

end CliffordAnalysis
