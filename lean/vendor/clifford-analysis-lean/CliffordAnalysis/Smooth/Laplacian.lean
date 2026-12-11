/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Smooth.Dirac
public import CliffordAnalysis.Smooth.FDeriv
public import ClassicalAnalysis.Sphere.UnitSphere
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic

/-!
# The smooth Dirac square and mathlib's Laplacian

This file identifies the smooth Clifford-analytic Laplacian with `InnerProductSpace.laplacian`,
mathlib's Laplacian on real finite-dimensional inner product spaces, and proves the Dirac-square
identity against it:

`D (D f) = -Δ f`.

The coordinate model `EuclideanPoint n = Fin n → ℝ` used throughout the smooth layer carries the
supremum norm, so it is not mathlib's inner product space.  The two models are identified by the
canonical continuous linear equivalence `euclideanSpaceEquiv n`, under which the standard
coordinate vectors correspond to the standard orthonormal basis.  The Laplacian of a
Clifford-valued function is then *defined* as mathlib's Laplacian of its finite real coordinate
representation, and the identity `Δ = ∑ i, ∂ᵢ ∂ᵢ` becomes a theorem rather than a definition.

As a consequence, smooth monogenic functions are harmonic in mathlib's sense
(`InnerProductSpace.HarmonicAt`).

`Δ = ∑ i, ∂ᵢ ∂ᵢ` and `D (D f) = -Δ f` are also proved for `C²` functions, the regularity at which
they are classically stated (`smoothLaplacian_eq_sum_of_cliffordContDiff`,
`smoothDirac_sq_of_cliffordContDiff`); this closes finding `F5` of `docs/audit-smooth.md`.  The
`C^∞` statement `smoothDirac_sq` keeps its own proof as an instance of the abstract `dirac_sq`,
which the `C²` statement cannot be.
-/

@[expose] public section

open scoped BigOperators ContDiff
open Laplacian

noncomputable section

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

/-! ## The two models of Euclidean space -/

/-- **The load-bearing compatibility lemma of the smooth layer.**  The
identification `euclideanSpaceEquiv` carries mathlib's standard orthonormal basis
of `EuclideanSpace ℝ (Fin n)` to the coordinate directions
`standardBasisVector i` that `smoothPartial` differentiates along.

Short as it is, this is the *entire* reason the library may claim to use
mathlib's Laplacian rather than its own.  `smoothLaplacian` is defined through
`InnerProductSpace.laplacian`, which is coordinate-free and depends on the inner
product; `smoothPartial` knows only about coordinate directions.  The bridge to
`Δ f = ∑ i, ∂ᵢ ∂ᵢ f` holds *only* because the two models are identified
metrically — here, because `euclideanSpaceEquiv` is
`PiLp.continuousLinearEquiv`, the identity map, and `EuclideanSpace.basisFun` is
orthonormal for the inner product defining `Δ`.

A future refactor that replaced `euclideanSpaceEquiv` by any non-isometric linear
identification of the two models would leave every downstream statement in this
file type-correct and would break exactly one proof: `laplacian_cliffordCoordinatesL2`,
which is where this lemma is consumed.  Everything resting on that — the
coordinate formula `smoothLaplacian_eq_sum`, `smoothDirac_sq`, harmonicity of
smooth monogenics, the agreement with `polynomialLaplacian` — would then be
silently about a different operator.

This lemma is a regression test on that identification **only because
`laplacian_cliffordCoordinatesL2` cites it by name**; an earlier revision
discharged the same step with an anonymous `simp`, which left the lemma
unreferenced and the guarantee unenforced.  Do not weaken it, and do not replace
its use by automation.

(Its `@[simp]` attribute was deliberately removed for simp-normal-form reasons;
that is unrelated to the above.) -/
theorem euclideanSpaceEquiv_basisFun (i : Fin n) :
    euclideanSpaceEquiv n (EuclideanSpace.basisFun (Fin n) ℝ i) = standardBasisVector i := by
  rw [EuclideanSpace.basisFun_apply]
  rfl

/-- The finite real coordinate representation of a Clifford-valued function, read on mathlib's
Euclidean inner product space. -/
def cliffordCoordinatesL2 (f : EuclideanPoint n → EuclideanCliffordAlgebra n) :
    EuclideanSpace ℝ (Fin n) → EuclideanCliffordCoordinates n :=
  fun y => cliffordCoordinates f (euclideanSpaceEquiv n y)

/-- The two coordinate representations differ only by the identification of the two models
of Euclidean space.  True by `rfl`: `cliffordCoordinatesL2` is *defined* as that
composition, written pointwise.  A rewriting convenience. -/
theorem cliffordCoordinatesL2_eq_comp
    (f : EuclideanPoint n → EuclideanCliffordAlgebra n) :
    cliffordCoordinatesL2 f =
      cliffordCoordinates f ∘ (euclideanSpaceEquiv n : EuclideanSpace ℝ (Fin n) →L[ℝ]
        EuclideanPoint n) :=
  rfl

/-- `C^k` regularity transfers to the inner product model. -/
theorem CliffordContDiff.contDiff_cliffordCoordinatesL2 {k : ℕ}
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : CliffordContDiff k f) :
    ContDiff ℝ k (cliffordCoordinatesL2 f) :=
  ContDiff.comp hf (euclideanSpaceEquiv n : EuclideanSpace ℝ (Fin n) →L[ℝ]
    EuclideanPoint n).contDiff

/-- Smoothness transfers to the inner product model. -/
theorem CliffordSmooth.contDiff_cliffordCoordinatesL2
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : CliffordSmooth f) :
    ContDiff ℝ ∞ (cliffordCoordinatesL2 f) :=
  ContDiff.comp hf (euclideanSpaceEquiv n : EuclideanSpace ℝ (Fin n) →L[ℝ]
    EuclideanPoint n).contDiff

/-! ## The Laplacian -/

/-- The Laplacian of a Clifford-valued Euclidean function: mathlib's inner-product-space
Laplacian of its canonical finite real coordinate representation, transported back to the
Clifford algebra. -/
def smoothLaplacian (f : EuclideanPoint n → EuclideanCliffordAlgebra n) :
    EuclideanPoint n → EuclideanCliffordAlgebra n :=
  fun x =>
    (euclideanCliffordCoordinateEquiv n).symm
      (Δ (cliffordCoordinatesL2 f) ((euclideanSpaceEquiv n).symm x))

/-- Mathlib's Laplacian of the coordinate representation is the coordinate trace of the second
Fréchet derivative along the standard coordinate directions.  Needs `C²`, the regularity at
which the identity is classically stated. -/
theorem laplacian_cliffordCoordinatesL2_of_cliffordContDiff
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : CliffordContDiff 2 f)
    (x : EuclideanPoint n) :
    Δ (cliffordCoordinatesL2 f) ((euclideanSpaceEquiv n).symm x) =
      ∑ i, fderiv ℝ (fderiv ℝ (cliffordCoordinates f)) x
        (standardBasisVector i) (standardBasisVector i) := by
  have hG : ContDiff ℝ 2 (cliffordCoordinates f) := hf
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis (cliffordCoordinatesL2 f)
    (EuclideanSpace.basisFun (Fin n) ℝ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cliffordCoordinatesL2_eq_comp,
    ContinuousLinearMap.iteratedFDeriv_comp_right _ hG _ (by simp)]
  have hdir :
      (fun j : Fin 2 => (euclideanSpaceEquiv n : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanPoint n)
          (![EuclideanSpace.basisFun (Fin n) ℝ i, EuclideanSpace.basisFun (Fin n) ℝ i] j)) =
        ![standardBasisVector i, standardBasisVector i] := by
    funext j
    -- This is the metric step of the whole file, and `euclideanSpaceEquiv_basisFun`
    -- is what discharges it.  Keep the appeal explicit: proving it by `simp` here
    -- would leave that lemma unreferenced and the identification unguarded.
    fin_cases j <;> exact euclideanSpaceEquiv_basisFun i
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply, hdir]
  simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
    iteratedFDeriv_two_apply]
  rfl

/-- The `C^∞` case of `laplacian_cliffordCoordinatesL2_of_cliffordContDiff`. -/
theorem laplacian_cliffordCoordinatesL2
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : CliffordSmooth f)
    (x : EuclideanPoint n) :
    Δ (cliffordCoordinatesL2 f) ((euclideanSpaceEquiv n).symm x) =
      ∑ i, fderiv ℝ (fderiv ℝ (cliffordCoordinates f)) x
        (standardBasisVector i) (standardBasisVector i) :=
  laplacian_cliffordCoordinatesL2_of_cliffordContDiff (hf.cliffordContDiff 2) x

/-- The Laplacian is the sum of the second coordinate derivatives: the classical coordinate
formula `Δ = ∑ i, ∂ᵢ ∂ᵢ`.

**This is a theorem, not an unfolding.**  `smoothLaplacian` is defined through mathlib's
`InnerProductSpace.laplacian`, which is coordinate-free and depends on the inner product;
`smoothPartial` knows only about coordinate directions.  Recovering the sum consumes the
orthonormal-basis formula for `Δ` (`laplacian_cliffordCoordinatesL2`), the metric
identification of the two models of Euclidean space (via
`laplacian_cliffordCoordinatesL2`, which consumes `euclideanSpaceEquiv_basisFun`) and
the regularity hypothesis `hf`, which is `C²`.  None of that is definitional, and `rfl`
does not prove it.

The polynomial-layer namesakes `polynomialLaplacian_eq_sum`, `polynomialDirac_eq_sum` and
`ckSpatialDirac_eq_sum` have the same shape but are `rfl`: there the coordinate sum *is*
the definition.  The distinction is the point — a green build does not make it. -/
theorem smoothLaplacian_eq_sum_of_cliffordContDiff
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : CliffordContDiff 2 f) :
    smoothLaplacian f = fun x => ∑ i, smoothPartial i (smoothPartial i f) x := by
  funext x
  apply (euclideanCliffordCoordinateEquiv n).injective
  rw [smoothLaplacian, LinearEquiv.apply_symm_apply,
    laplacian_cliffordCoordinatesL2_of_cliffordContDiff hf, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (cliffordCoordinates_smoothPartial_smoothPartial_of_cliffordContDiff i i hf x).symm

/-- The `C^∞` case of `smoothLaplacian_eq_sum_of_cliffordContDiff`. -/
theorem smoothLaplacian_eq_sum
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : CliffordSmooth f) :
    smoothLaplacian f = fun x => ∑ i, smoothPartial i (smoothPartial i f) x :=
  smoothLaplacian_eq_sum_of_cliffordContDiff (hf.cliffordContDiff 2)

/-! ## The Dirac square -/

@[simp]
theorem smoothDirac_zero :
    smoothDirac (0 : EuclideanPoint n → EuclideanCliffordAlgebra n) = 0 := by
  funext x
  simp [smoothDirac, show (0 : EuclideanPoint n → EuclideanCliffordAlgebra n) = fun _ => 0 from rfl]

/-- Coordinate differentiation of the Dirac operator of a `C²` function, expanded over the
frame. -/
theorem smoothPartial_smoothDirac_of_cliffordContDiff (i : Fin n)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : CliffordContDiff 2 f) :
    smoothPartial i (smoothDirac f) =
      fun x =>
        ∑ j, CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector j) •
          smoothPartial i (smoothPartial j f) x := by
  have hpartial : ∀ j : Fin n, CliffordContDiff 1 (smoothPartial j f) := fun j =>
    CliffordContDiff.smoothPartial (k := 1) hf j
  rw [show smoothDirac f = fun x => ∑ j, CliffordAlgebra.ι (euclideanQuadraticForm n)
      (standardBasisVector j) • smoothPartial j f x from rfl,
    smoothPartial_sum_of_cliffordContDiff i Finset.univ fun j _ => (hpartial j).clifford_smul _]
  funext x
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smoothPartial_clifford_smul_of_cliffordContDiff i (hpartial j)]

/-- Coordinate differentiation of the smooth Dirac operator, expanded over the frame. -/
theorem smoothPartial_smoothDirac (i : Fin n)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : CliffordSmooth f) :
    smoothPartial i (smoothDirac f) =
      fun x =>
        ∑ j, CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector j) •
          smoothPartial i (smoothPartial j f) x :=
  smoothPartial_smoothDirac_of_cliffordContDiff i (hf.cliffordContDiff 2)

/-! ### The smooth functions as a Clifford module

The abstract identity `dirac_sq` is stated for a family of *Clifford-linear endomorphisms* of a
Clifford module whose members commute unconditionally.  Coordinate differentiation on all
Clifford-valued functions is neither: `smoothPartial` is additive and commutes with the
coordinate derivatives only on smooth functions.

The smooth functions, however, form a submodule of the Clifford module of all functions — they
are closed under sums and under left Clifford multiplication by constants — and `smoothPartial`
restricts to a Clifford-linear endomorphism *of that submodule*, on which the commutation
hypothesis becomes unconditional.  Instantiating `dirac_sq` there and transporting back along
the coercion gives the smooth Dirac square with no Clifford-algebra computation in this file. -/

/-- The smooth Clifford-valued functions, as a submodule of all Clifford-valued functions over
the Euclidean Clifford algebra acting by pointwise left multiplication. -/
def smoothCliffordSubmodule (n : ℕ) :
    Submodule (EuclideanCliffordAlgebra n)
      (EuclideanPoint n → EuclideanCliffordAlgebra n) where
  carrier := {f | CliffordSmooth f}
  add_mem' hf hg := CliffordSmooth.add hf hg
  zero_mem' := cliffordSmooth_const (0 : EuclideanCliffordAlgebra n)
  smul_mem' a _ hf := CliffordSmooth.clifford_smul hf a

/-- Membership unfolding, `Iff.rfl`: the carrier of `smoothCliffordSubmodule` is *defined*
as `{f | CliffordSmooth f}`.  The content of the definition is its closure fields. -/
@[simp]
theorem mem_smoothCliffordSubmodule
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} :
    f ∈ smoothCliffordSubmodule n ↔ CliffordSmooth f :=
  Iff.rfl

/-- Coordinate differentiation as a Clifford-linear endomorphism of the smooth functions.

This is the operator the abstract Dirac-square identity is instantiated at.  Neither
`map_add'` nor `map_smul'` holds for `smoothPartial` on arbitrary functions; both are theorems
about smooth ones, which is exactly what membership in the submodule supplies. -/
def smoothPartialLinear (n : ℕ) (i : Fin n) :
    smoothCliffordSubmodule n →ₗ[EuclideanCliffordAlgebra n] smoothCliffordSubmodule n where
  toFun f := ⟨smoothPartial i f.1, f.2.smoothPartial i⟩
  map_add' f g := Subtype.ext (smoothPartial_add i f.2 g.2)
  map_smul' a f := Subtype.ext (smoothPartial_clifford_smul i f.2 a)

/-- The bundled coordinate derivative has `smoothPartial` as its underlying value, by
`rfl`: bundling only attaches the proof that smoothness is preserved.  The content is in
the `map_add'` and `map_smul'` fields, which are theorems about smooth functions. -/
@[simp]
theorem smoothPartialLinear_coe (i : Fin n) (f : smoothCliffordSubmodule n) :
    (smoothPartialLinear n i f : EuclideanPoint n → EuclideanCliffordAlgebra n) =
      smoothPartial i (f : EuclideanPoint n → EuclideanCliffordAlgebra n) :=
  rfl

/-- On the smooth functions the coordinate derivatives commute **unconditionally**: the
smoothness side condition of `smoothPartial_comm` is discharged by membership. -/
theorem smoothPartialLinear_comm (i j : Fin n) (f : smoothCliffordSubmodule n) :
    smoothPartialLinear n i (smoothPartialLinear n j f) =
      smoothPartialLinear n j (smoothPartialLinear n i f) :=
  Subtype.ext (smoothPartial_comm i j f.2)

/-- The abstract Dirac operator over the standard frame, read on the smooth functions, is the
smooth Euclidean Dirac operator. -/
theorem coe_dirac_smoothPartialLinear (f : smoothCliffordSubmodule n) :
    ((dirac (standardCliffordFrame n) (smoothPartialLinear n) f :
        smoothCliffordSubmodule n) : EuclideanPoint n → EuclideanCliffordAlgebra n) =
      smoothDirac (f : EuclideanPoint n → EuclideanCliffordAlgebra n) := by
  funext x
  simp only [dirac, smoothDirac, standardCliffordFrame_vec, Submodule.coe_sum,
    SetLike.val_smul, smoothPartialLinear_coe, Finset.sum_apply, Pi.smul_apply]

/-- The abstract coordinate Laplacian, read on the smooth functions, is mathlib's Laplacian of
the coordinate representation. -/
theorem coe_coordinateLaplacian_smoothPartialLinear (f : smoothCliffordSubmodule n) :
    ((coordinateLaplacian (smoothPartialLinear n) f :
        smoothCliffordSubmodule n) : EuclideanPoint n → EuclideanCliffordAlgebra n) =
      smoothLaplacian (f : EuclideanPoint n → EuclideanCliffordAlgebra n) := by
  rw [smoothLaplacian_eq_sum f.2]
  funext x
  simp only [coordinateLaplacian, Submodule.coe_sum, smoothPartialLinear_coe, Finset.sum_apply]

/-- **The Dirac operator squares to minus the Laplacian.**  Both operators are the smooth
Euclidean ones: `smoothDirac` is left Clifford multiplication contracted with the coordinate
derivatives, and `smoothLaplacian` is mathlib's `InnerProductSpace` Laplacian of the coordinate
representation.

The Clifford-algebra content is not repeated here: this is the abstract `dirac_sq` instantiated
at the Clifford module of smooth functions. -/
theorem smoothDirac_sq
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : CliffordSmooth f) :
    smoothDirac (smoothDirac f) = -smoothLaplacian f := by
  have hsq :=
    congrArg (fun g : smoothCliffordSubmodule n =>
        (g : EuclideanPoint n → EuclideanCliffordAlgebra n))
      (dirac_sq (standardCliffordFrame n) (smoothPartialLinear n)
        (fun i j g => smoothPartialLinear_comm i j g)
        (⟨f, hf⟩ : smoothCliffordSubmodule n))
  simpa only [coe_dirac_smoothPartialLinear, coe_coordinateLaplacian_smoothPartialLinear,
    Submodule.coe_neg] using hsq

/-- **The Dirac operator squares to minus the Laplacian on `C²` functions** — the classical
statement, at its classical regularity.  This closes finding `F5` of `docs/audit-smooth.md`
for the Dirac square.

`dirac_sq` cannot be instantiated here: `∂ᵢ` sends `C²` functions to `C¹` functions, so it is
not an endomorphism of any module of `C²` functions.  The proof therefore expands `D (D f)` into
the double sum `∑ᵢⱼ eᵢeⱼ • ∂ᵢ∂ⱼ f` (linearity of `∂ᵢ` on the `C¹` functions `eⱼ • ∂ⱼ f`) and
applies `CliffordFrame.contract_symmetric` — the same, single Clifford-algebra computation that
`dirac_sq` consumes — with symmetry supplied by Clairaut at `C²`,
`smoothPartial_comm_of_cliffordContDiff`.  `smoothDirac_sq` is the `C^∞` case, proved
independently as an instance of `dirac_sq`. -/
theorem smoothDirac_sq_of_cliffordContDiff
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : CliffordContDiff 2 f) :
    smoothDirac (smoothDirac f) = -smoothLaplacian f := by
  have hexpand : smoothDirac (smoothDirac f) =
      ∑ i, ∑ j,
        (CliffordAlgebra.ι (euclideanQuadraticForm n) ((standardCliffordFrame n).vec i) *
          CliffordAlgebra.ι (euclideanQuadraticForm n) ((standardCliffordFrame n).vec j)) •
            smoothPartial i (smoothPartial j f) := by
    funext x
    simp only [smoothDirac.eq_1 (smoothDirac f), smoothPartial_smoothDirac_of_cliffordContDiff _ hf,
      standardCliffordFrame_vec, Finset.smul_sum, mul_smul, Finset.sum_apply, Pi.smul_apply]
  rw [hexpand, (standardCliffordFrame n).contract_symmetric _
      (fun i j => smoothPartial_comm_of_cliffordContDiff i j hf),
    smoothLaplacian_eq_sum_of_cliffordContDiff hf]
  funext x
  simp [Finset.sum_apply]

/-- The polynomial layer's own coordinate Laplacian is mathlib's Laplacian: realization
intertwines `polynomialLaplacian` with `smoothLaplacian`. -/
theorem smoothLaplacian_cliffordPolynomialRealize (P : CliffordPolynomial n) :
    smoothLaplacian (cliffordPolynomialRealize n P) =
      cliffordPolynomialRealize n (polynomialLaplacian P) := by
  have hstep : ∀ i : Fin n,
      smoothPartial i (smoothPartial i (cliffordPolynomialRealize n P)) =
        cliffordPolynomialRealize n
          (polynomialPartialDerivative i (polynomialPartialDerivative i P)) := by
    intro i
    rw [smoothPartial_cliffordPolynomialRealize, smoothPartial_cliffordPolynomialRealize]
  rw [smoothLaplacian_eq_sum (cliffordPolynomialRealize_smooth P), polynomialLaplacian_eq_sum,
    map_sum]
  funext x
  simp [hstep, Finset.sum_apply]

/-! ## Monogenic implies harmonic -/

/-- A `C²` function annihilated by the Dirac operator is annihilated by the Laplacian. -/
theorem smoothLaplacian_eq_zero_of_cliffordContDiff
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : CliffordContDiff 2 f)
    (hD : smoothDirac f = 0) :
    smoothLaplacian f = 0 := by
  have h : smoothDirac (smoothDirac f) = 0 := by rw [hD, smoothDirac_zero]
  rw [smoothDirac_sq_of_cliffordContDiff hf] at h
  simpa using congrArg Neg.neg h

/-- A smooth monogenic function is annihilated by the Laplacian. -/
theorem SmoothMonogenic.smoothLaplacian_eq_zero
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : SmoothMonogenic f) :
    smoothLaplacian f = 0 :=
  smoothLaplacian_eq_zero_of_cliffordContDiff (hf.1.cliffordContDiff 2) hf.2

/-- The coordinate representation of a smooth monogenic function has vanishing mathlib
Laplacian. -/
theorem SmoothMonogenic.laplacian_cliffordCoordinatesL2_eq_zero
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : SmoothMonogenic f) :
    Δ (cliffordCoordinatesL2 f) = 0 := by
  funext y
  have h := congrFun hf.smoothLaplacian_eq_zero (euclideanSpaceEquiv n y)
  rw [smoothLaplacian, ContinuousLinearEquiv.symm_apply_apply] at h
  simpa using (euclideanCliffordCoordinateEquiv n).symm.injective (by simpa using h)

/-- **Monogenic implies harmonic**, in mathlib's sense: the finite real coordinate
representation of a smooth monogenic function is a harmonic function on the Euclidean inner
product space. -/
theorem SmoothMonogenic.harmonicAt
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : SmoothMonogenic f)
    (y : EuclideanSpace ℝ (Fin n)) :
    InnerProductSpace.HarmonicAt (cliffordCoordinatesL2 f) y :=
  ⟨(hf.1.contDiff_cliffordCoordinatesL2.of_le (by simp)).contDiffAt,
    by rw [hf.laplacian_cliffordCoordinatesL2_eq_zero]⟩

/-- Polynomial monogenics realize as harmonic functions in mathlib's sense. -/
theorem polynomialMonogenic_harmonicAt
    {P : CliffordPolynomial n} (hP : PolynomialMonogenic P)
    (y : EuclideanSpace ℝ (Fin n)) :
    InnerProductSpace.HarmonicAt
      (cliffordCoordinatesL2 (cliffordPolynomialRealize n P)) y :=
  (polynomialMonogenic_realize_smoothMonogenic hP).harmonicAt y

/-- **The Laplacian of a real function read in the inner-product model**. -/
theorem smoothLaplacian_algebraMap_comp_symm {q : EuclideanSpace ℝ (Fin n) → ℝ}
    {z : EuclideanPoint n} (hq : ContDiffAt ℝ 2 q ((euclideanSpaceEquiv n).symm z)) :
    smoothLaplacian (fun y => algebraMap ℝ (EuclideanCliffordAlgebra n)
        (q ((euclideanSpaceEquiv n).symm y))) z =
      algebraMap ℝ (EuclideanCliffordAlgebra n) (Δ q ((euclideanSpaceEquiv n).symm z)) := by
  set L : ℝ →L[ℝ] EuclideanCliffordCoordinates n :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight
      (euclideanCliffordCoordinateEquiv n (1 : EuclideanCliffordAlgebra n))
  have hcomp : cliffordCoordinatesL2 (fun y => algebraMap ℝ (EuclideanCliffordAlgebra n)
      (q ((euclideanSpaceEquiv n).symm y))) = L ∘ q := by
    funext Y
    simp [cliffordCoordinatesL2, cliffordCoordinates_apply, L, Algebra.algebraMap_eq_smul_one]
  apply (euclideanCliffordCoordinateEquiv n).injective
  rw [smoothLaplacian, LinearEquiv.apply_symm_apply, hcomp, hq.laplacian_CLM_comp_left]
  simp [L, Algebra.algebraMap_eq_smul_one]

end CliffordAnalysis
