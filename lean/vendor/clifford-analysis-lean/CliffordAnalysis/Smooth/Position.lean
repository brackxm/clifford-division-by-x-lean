/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Smooth.Local
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The position operator on smooth functions, and `Δ(x f) = 2 D f + x Δ f`

`Polynomial/MonogenicCriterion.lean` proves, on polynomials,

`Δ(X f) = X Δ f + 2 D f`,  so  `D f = 0 ⟺ Δ f = 0 and Δ(X f) = 0`,

which is [DSS92, II.0.2.5, eq. (0.24), p. 155] — stated there for `f ∈ C²(Ω; V)`, i.e. for
functions, not polynomials.  This file proves the source's statement, on the smooth layer.

The obstruction was a product rule.  The smooth layer carries no norm on `Cl_{0,n}` — that is a
design decision, `Smooth/BasisIndependence.lean` — so mathlib's `HasDerivAt.mul` for normed
algebras does not apply, and differentiation happens in the coordinate representation, where the
multiplication is the bilinear map `cliffordCoordinateMul` of a finite-dimensional real space.
What is proved is the **general** product rule,

`∂ᵢ (u · f) = (∂ᵢ u) · f + u · (∂ᵢ f)`  (`smoothPartial_mul_apply`),

at any point where both factors are differentiable in coordinates; the linear-left-factor case
`smoothPartial_linearMul_apply` is the corollary the position operator `X f (x) = x · f(x)`
needs.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ContDiff Topology

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ} {f : EuclideanPoint n → EuclideanCliffordAlgebra n} {x : EuclideanPoint n}

/-- The multiplication of `Cl_{0,n}`, read on coordinates: a bilinear map of finite-dimensional
real spaces, hence continuous in each argument and jointly. -/
def cliffordCoordinateMul :
    EuclideanCliffordCoordinates n →ₗ[ℝ]
      (EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n) where
  toFun a := cliffordCoordinateMap
    (LinearMap.mulLeft ℝ ((euclideanCliffordCoordinateEquiv n).symm a))
  map_add' a b := by
    refine ContinuousLinearMap.ext fun v => ?_
    obtain ⟨c, rfl⟩ : ∃ c, euclideanCliffordCoordinateEquiv n c = v :=
      ⟨_, (euclideanCliffordCoordinateEquiv n).apply_symm_apply v⟩
    simp [cliffordCoordinateMap_apply, add_mul, map_add]
  map_smul' r a := by
    refine ContinuousLinearMap.ext fun v => ?_
    obtain ⟨c, rfl⟩ : ∃ c, euclideanCliffordCoordinateEquiv n c = v :=
      ⟨_, (euclideanCliffordCoordinateEquiv n).apply_symm_apply v⟩
    simp [cliffordCoordinateMap_apply, map_smul]

@[simp]
theorem cliffordCoordinateMul_apply (a b : EuclideanCliffordAlgebra n) :
    cliffordCoordinateMul (euclideanCliffordCoordinateEquiv n a)
        (euclideanCliffordCoordinateEquiv n b) =
      euclideanCliffordCoordinateEquiv n (a * b) := by
  simp [cliffordCoordinateMul, cliffordCoordinateMap_apply]

/-- **The product rule**: at a point where both factors are differentiable in coordinates,
`∂ᵢ (u · f) = (∂ᵢ u) · f + u · (∂ᵢ f)`.

The layer carries no norm on `Cl_{0,n}`, so mathlib's `HasDerivAt.mul` for normed algebras does
not apply; the multiplication is differentiated as the bilinear map `cliffordCoordinateMul` of
the finite-dimensional coordinate space. -/
theorem smoothPartial_mul_apply (i : Fin n)
    {u : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hu : DifferentiableAt ℝ (cliffordCoordinates u) x)
    (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) :
    smoothPartial i (fun y => u y * f y) x =
      smoothPartial i u x * f x + u x * smoothPartial i f x := by
  classical
  have hline : HasDerivAt (Function.update x i) (standardBasisVector i) (x i) :=
    hasDerivAt_update x i (x i)
  have hx : Function.update x i (x i) = x := Function.update_eq_self i x
  have hcoords : ∀ g : EuclideanPoint n → EuclideanCliffordAlgebra n,
      DifferentiableAt ℝ (cliffordCoordinates g) x →
      HasDerivAt (fun t : ℝ => cliffordCoordinates g (Function.update x i t))
        (fderiv ℝ (cliffordCoordinates g) x (standardBasisVector i)) (x i) := by
    intro g hg
    have hgf : HasFDerivAt (cliffordCoordinates g) (fderiv ℝ (cliffordCoordinates g) x)
        (Function.update x i (x i)) := by
      rw [hx]; exact hg.hasFDerivAt
    exact hgf.comp_hasDerivAt (x i) hline
  have hcu := hcoords u hu
  have hcf := hcoords f hf
  -- the left factor as a CLM-valued function
  have hc := ((LinearMap.toContinuousLinearMap
    (cliffordCoordinateMul (n := n))).hasFDerivAt).comp_hasDerivAt (x i) hcu
  have hprod := hc.clm_apply hcf
  rw [hx] at hprod
  apply (euclideanCliffordCoordinateEquiv n).injective
  simp only [smoothPartial, LinearEquiv.apply_symm_apply]
  funext s
  have hfun : (fun t : ℝ => euclideanCliffordCoordinateEquiv n
      (u (Function.update x i t) * f (Function.update x i t)) s) =
      fun t : ℝ => (((LinearMap.toContinuousLinearMap (cliffordCoordinateMul (n := n))) ∘
        fun r : ℝ => cliffordCoordinates u (Function.update x i r)) t
          (cliffordCoordinates f (Function.update x i t))) s := by
    funext t
    simp only [Function.comp_apply, LinearMap.coe_toContinuousLinearMap',
      cliffordCoordinates_apply, cliffordCoordinateMul_apply]
  have hpi := hasDerivAt_pi.mp hprod
  rw [hfun, (hpi s).deriv]
  have hvalu : cliffordCoordinates (smoothPartial i u) x =
      fderiv ℝ (cliffordCoordinates u) x (standardBasisVector i) :=
    cliffordCoordinates_smoothPartial_apply i u x hu
  have hvalf : cliffordCoordinates (smoothPartial i f) x =
      fderiv ℝ (cliffordCoordinates f) x (standardBasisVector i) :=
    cliffordCoordinates_smoothPartial_apply i f x hf
  simp only [Function.comp_apply, LinearMap.coe_toContinuousLinearMap', hx, Pi.add_apply,
    map_add]
  rw [← hvalu, ← hvalf, cliffordCoordinates_apply, cliffordCoordinates_apply,
    cliffordCoordinates_apply, cliffordCoordinates_apply, cliffordCoordinateMul_apply,
    cliffordCoordinateMul_apply]
  rfl

/-! ## Linear functions, and the linear-factor case -/

/-- The coordinates of a product are differentiable where those of the factors are. -/
theorem differentiableAt_cliffordCoordinates_mul {u f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {x : EuclideanPoint n} (hu : DifferentiableAt ℝ (cliffordCoordinates u) x)
    (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) :
    DifferentiableAt ℝ (cliffordCoordinates fun y => u y * f y) x := by
  have hcoord : cliffordCoordinates (fun y => u y * f y) = fun y =>
      (LinearMap.toContinuousLinearMap (cliffordCoordinateMul (n := n))
        (cliffordCoordinates u y)) (cliffordCoordinates f y) := by
    funext y
    simp only [cliffordCoordinates_apply, LinearMap.coe_toContinuousLinearMap',
      cliffordCoordinateMul_apply]
  rw [hcoord]
  exact ((LinearMap.toContinuousLinearMap (cliffordCoordinateMul (n := n))).differentiableAt.comp
    x hu).clm_apply hf

/-- The coordinate representation of a linear Clifford-valued function is linear. -/
theorem cliffordCoordinates_linearMap (T : EuclideanPoint n →ₗ[ℝ] EuclideanCliffordAlgebra n) :
    cliffordCoordinates (fun y => T y) =
      fun y => LinearMap.toContinuousLinearMap
        ((euclideanCliffordCoordinateEquiv n).toLinearMap.comp T) y := by
  funext y
  simp [cliffordCoordinates_apply]

theorem contDiff_cliffordCoordinates_linearMap
    (T : EuclideanPoint n →ₗ[ℝ] EuclideanCliffordAlgebra n) :
    ContDiff ℝ ∞ (cliffordCoordinates fun y => T y) := by
  rw [cliffordCoordinates_linearMap]
  exact (LinearMap.toContinuousLinearMap
    ((euclideanCliffordCoordinateEquiv n).toLinearMap.comp T)).contDiff

theorem differentiableAt_cliffordCoordinates_linearMap
    (T : EuclideanPoint n →ₗ[ℝ] EuclideanCliffordAlgebra n) (x : EuclideanPoint n) :
    DifferentiableAt ℝ (cliffordCoordinates fun y => T y) x :=
  ((contDiff_cliffordCoordinates_linearMap T).differentiable (by simp)) x

/-- A coordinate derivative of a linear function is its value on the basis vector. -/
theorem smoothPartial_linearMap (i : Fin n)
    (T : EuclideanPoint n →ₗ[ℝ] EuclideanCliffordAlgebra n) (x : EuclideanPoint n) :
    smoothPartial i (fun y => T y) x = T (standardBasisVector i) := by
  apply (euclideanCliffordCoordinateEquiv n).injective
  rw [← cliffordCoordinates_apply, cliffordCoordinates_smoothPartial_apply i _ x
    (differentiableAt_cliffordCoordinates_linearMap T x), cliffordCoordinates_linearMap]
  rw [(LinearMap.toContinuousLinearMap
    ((euclideanCliffordCoordinateEquiv n).toLinearMap.comp T)).hasFDerivAt.fderiv]
  simp

/-- **The product rule with a linear left factor**, the case the position operator needs:
`∂ᵢ (T y · f y) = T(eᵢ) · f(x) + T(x) · ∂ᵢ f (x)`. -/
theorem smoothPartial_linearMul_apply (i : Fin n)
    (T : EuclideanPoint n →ₗ[ℝ] EuclideanCliffordAlgebra n)
    (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) :
    smoothPartial i (fun y => T y * f y) x =
      T (standardBasisVector i) * f x + T x * smoothPartial i f x := by
  rw [smoothPartial_mul_apply i (differentiableAt_cliffordCoordinates_linearMap T x) hf,
    smoothPartial_linearMap]

/-! ## The position operator -/


/-- The position operator on smooth functions: `X f (x) = x · f(x)`, with `x` read in the
Clifford algebra through `ι`. -/
def smoothPosition (f : EuclideanPoint n → EuclideanCliffordAlgebra n) :
    EuclideanPoint n → EuclideanCliffordAlgebra n :=
  fun x => CliffordAlgebra.ι (euclideanQuadraticForm n) x * f x

/-- `X f` is smooth when `f` is. -/
theorem cliffordSmooth_smoothPosition (hf : CliffordSmooth f) :
    CliffordSmooth (smoothPosition f) := by
  have hcoord : cliffordCoordinates (smoothPosition f) = fun y =>
      (LinearMap.toContinuousLinearMap (cliffordCoordinateMul (n := n))
        (cliffordCoordinates (fun z => CliffordAlgebra.ι (euclideanQuadraticForm n) z) y))
        (cliffordCoordinates f y) := by
    funext y
    simp only [cliffordCoordinates_apply, smoothPosition, LinearMap.coe_toContinuousLinearMap',
      cliffordCoordinateMul_apply]
  rw [cliffordSmooth_iff, hcoord]
  exact ContDiff.clm_apply
    ((LinearMap.toContinuousLinearMap (cliffordCoordinateMul (n := n))).contDiff.comp
      (contDiff_cliffordCoordinates_linearMap
        (CliffordAlgebra.ι (euclideanQuadraticForm n)))) hf

/-- `∂ᵢ (X f) = eᵢ f + x ∂ᵢ f`, the product rule at the position operator. -/
theorem smoothPartial_smoothPosition (i : Fin n)
    (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) :
    smoothPartial i (smoothPosition f) x =
      CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) * f x +
        CliffordAlgebra.ι (euclideanQuadraticForm n) x * smoothPartial i f x :=
  smoothPartial_linearMul_apply i (CliffordAlgebra.ι (euclideanQuadraticForm n)) hf

/-- **`Δ(x f) = 2 D f + x Δ f`** ([DSS92, II.0.2.5, eq. (0.24), p. 155], the source's statement,
for smooth `f`; `Polynomial/MonogenicCriterion.lean` has the polynomial form). -/
theorem smoothLaplacian_smoothPosition (hf : CliffordSmooth f) :
    smoothLaplacian (smoothPosition f) =
      fun x => (2 : ℝ) • smoothDirac f x + smoothPosition (smoothLaplacian f) x := by
  have hXf : CliffordSmooth (smoothPosition f) := cliffordSmooth_smoothPosition hf
  funext x
  rw [smoothLaplacian_eq_sum hXf, smoothLaplacian_eq_sum hf]
  have hterm : ∀ i : Fin n, smoothPartial i (smoothPartial i (smoothPosition f)) x =
      (2 : ℝ) • (CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) * smoothPartial i f x) +
        CliffordAlgebra.ι (euclideanQuadraticForm n) x *
          smoothPartial i (smoothPartial i f) x := by
    intro i
    have hstep : smoothPartial i (smoothPosition f) = fun y =>
        CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) * f y +
          CliffordAlgebra.ι (euclideanQuadraticForm n) y * smoothPartial i f y := by
      funext y
      exact smoothPartial_smoothPosition i (hf.differentiable_cliffordCoordinates y)
    rw [hstep]
    have h1 : CliffordSmooth (fun y => CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) * f y) :=
      hf.clifford_smul _
    have h2 : CliffordSmooth (fun y => CliffordAlgebra.ι (euclideanQuadraticForm n) y *
        smoothPartial i f y) := cliffordSmooth_smoothPosition (hf.smoothPartial i)
    rw [smoothPartial_add i h1 h2]
    show smoothPartial i (fun y => CliffordAlgebra.ι (euclideanQuadraticForm n)
        (standardBasisVector i) * f y) x +
      smoothPartial i (fun y => CliffordAlgebra.ι (euclideanQuadraticForm n) y *
        smoothPartial i f y) x = _
    have hA : smoothPartial i (fun y => CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) * f y) x =
        CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) * smoothPartial i f x := by
      have := smoothPartial_clifford_smul i hf (CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i))
      exact congrFun this x
    have hB : smoothPartial i (fun y => CliffordAlgebra.ι (euclideanQuadraticForm n) y *
        smoothPartial i f y) x =
        CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) * smoothPartial i f x +
          CliffordAlgebra.ι (euclideanQuadraticForm n) x *
            smoothPartial i (smoothPartial i f) x :=
      smoothPartial_smoothPosition i ((hf.smoothPartial i).differentiable_cliffordCoordinates x)
    rw [hA, hB, two_smul]
    abel
  simp only [hterm]
  rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.mul_sum]
  rfl

/-- **The criterion** ([DSS92, II.0.2.5, eq. (0.24), p. 155]): a smooth function is monogenic
exactly when it and `x f` are both harmonic. -/
theorem smoothMonogenic_iff_harmonic_and_position (hf : CliffordSmooth f) :
    SmoothMonogenic f ↔ smoothLaplacian f = 0 ∧ smoothLaplacian (smoothPosition f) = 0 := by
  constructor
  · rintro ⟨-, hD⟩
    have hΔ : smoothLaplacian f = 0 := by
      have := smoothDirac_sq hf
      rw [hD] at this
      have hz : smoothDirac (0 : EuclideanPoint n → EuclideanCliffordAlgebra n) = 0 := by
        funext y
        show ∑ i, CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) •
          smoothPartial i (fun _ : EuclideanPoint n => (0 : EuclideanCliffordAlgebra n)) y = 0
        simp [smoothPartial_const]
      rw [hz] at this
      simpa using this.symm
    refine ⟨hΔ, ?_⟩
    rw [smoothLaplacian_smoothPosition hf, hD, hΔ]
    funext y
    simp [smoothPosition]
  · rintro ⟨hΔ, hΔX⟩
    refine ⟨hf, ?_⟩
    funext y
    have h := congrFun (smoothLaplacian_smoothPosition hf) y
    rw [hΔX, hΔ] at h
    have h2 : (2 : ℝ) • smoothDirac f y = 0 := by
      simpa [smoothPosition] using h.symm
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-! ## The local form, on an open set

`smoothLaplacian_eq_sum` needs global smoothness, so the statements above are global.  The
local versions follow the pattern of `Smooth/Local.lean`: hypotheses `CliffordSmoothOn f Ω` and
`IsOpen Ω`, conclusions as `Set.EqOn` on `Ω`, and the proofs transport the global statements
along a globally smooth function agreeing with `f` near each point
(`CliffordSmoothOn.exists_cliffordSmooth_eventuallyEq`).

`CliffordSmoothAt` would not do: `ContDiffAt ℝ ∞` at a point does **not** give `ContDiffOn ℝ ∞`
on a neighbourhood in mathlib's formalization, which is why the whole local layer is written on
open sets. -/

/-- Pointwise additivity of a coordinate derivative, from differentiability at the point. -/
theorem smoothPartial_add_apply (i : Fin n)
    {u : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hu : DifferentiableAt ℝ (cliffordCoordinates u) x)
    (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) :
    smoothPartial i (fun y => u y + f y) x = smoothPartial i u x + smoothPartial i f x := by
  apply (euclideanCliffordCoordinateEquiv n).injective
  have hsum : DifferentiableAt ℝ (cliffordCoordinates fun y => u y + f y) x := by
    rw [cliffordCoordinates_add]; exact hu.add hf
  rw [← cliffordCoordinates_apply, cliffordCoordinates_smoothPartial_apply i _ x hsum,
    cliffordCoordinates_add, fderiv_add hu hf]
  have hpu := cliffordCoordinates_smoothPartial_apply i u x hu
  have hpf := cliffordCoordinates_smoothPartial_apply i f x hf
  simp only [cliffordCoordinates_apply] at hpu hpf
  simp [hpu, hpf]

/-- `X f` is smooth on `Ω` when `f` is. -/
theorem cliffordSmoothOn_smoothPosition (hf : CliffordSmoothOn f Ω) :
    CliffordSmoothOn (smoothPosition f) Ω := by
  have hcoord : cliffordCoordinates (smoothPosition f) = fun y =>
      (LinearMap.toContinuousLinearMap (cliffordCoordinateMul (n := n))
        (cliffordCoordinates (fun z => CliffordAlgebra.ι (euclideanQuadraticForm n) z) y))
        (cliffordCoordinates f y) := by
    funext y
    simp only [cliffordCoordinates_apply, smoothPosition, LinearMap.coe_toContinuousLinearMap',
      cliffordCoordinateMul_apply]
  rw [cliffordSmoothOn_iff, hcoord]
  exact ContDiffOn.clm_apply
    (((LinearMap.toContinuousLinearMap (cliffordCoordinateMul (n := n))).contDiff.comp
      (contDiff_cliffordCoordinates_linearMap
        (CliffordAlgebra.ι (euclideanQuadraticForm n)))).contDiffOn) hf

/-- The Laplacian as the coordinate sum, on an open set. -/
theorem cliffordSmoothOn_smoothLaplacian_eqOn_sum (hf : CliffordSmoothOn f Ω) (hΩ : IsOpen Ω) :
    Set.EqOn (smoothLaplacian f) (fun y => ∑ i, smoothPartial i (smoothPartial i f) y) Ω := by
  intro x hx
  obtain ⟨g, hg, hfg⟩ := hf.exists_cliffordSmooth_eventuallyEq hΩ hx
  have hpartial : ∀ i : Fin n, smoothPartial i f =ᶠ[𝓝 x] smoothPartial i g := by
    intro i
    filter_upwards [Filter.Eventually.eventually_nhds hfg] with y hy
    exact smoothPartial_congr_of_eventuallyEq i hy
  calc smoothLaplacian f x
      = smoothLaplacian g x := smoothLaplacian_congr_of_eventuallyEq hfg
    _ = ∑ i, smoothPartial i (smoothPartial i g) x := by rw [smoothLaplacian_eq_sum hg]
    _ = ∑ i, smoothPartial i (smoothPartial i f) x :=
        Finset.sum_congr rfl fun i _ =>
          (smoothPartial_congr_of_eventuallyEq i (hpartial i)).symm

/-- **`Δ(x f) = 2 D f + x Δ f` on an open set**, the local form of
[DSS92, II.0.2.5, eq. (0.24), p. 155]. -/
theorem smoothLaplacian_smoothPosition_eqOn (hf : CliffordSmoothOn f Ω) (hΩ : IsOpen Ω) :
    Set.EqOn (smoothLaplacian (smoothPosition f))
      (fun y => (2 : ℝ) • smoothDirac f y + smoothPosition (smoothLaplacian f) y) Ω := by
  intro x hx
  have hdiff : ∀ y ∈ Ω, DifferentiableAt ℝ (cliffordCoordinates f) y := fun y hy =>
    ((hf.cliffordSmoothAt hΩ hy).differentiableAt (by simp))
  have hpartialOn : ∀ i : Fin n, CliffordSmoothOn (smoothPartial i f) Ω := fun i =>
    CliffordSmoothOn.smoothPartial hf hΩ i
  have hterm : ∀ i : Fin n, smoothPartial i (smoothPartial i (smoothPosition f)) x =
      (2 : ℝ) • (CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) *
          smoothPartial i f x) +
        CliffordAlgebra.ι (euclideanQuadraticForm n) x *
          smoothPartial i (smoothPartial i f) x := by
    intro i
    have hstep : ∀ y ∈ Ω, smoothPartial i (smoothPosition f) y =
        CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) * f y +
          CliffordAlgebra.ι (euclideanQuadraticForm n) y * smoothPartial i f y := fun y hy =>
      smoothPartial_smoothPosition i (hdiff y hy)
    have heq : smoothPartial i (smoothPosition f) =ᶠ[𝓝 x] fun y =>
        CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) * f y +
          CliffordAlgebra.ι (euclideanQuadraticForm n) y * smoothPartial i f y :=
      Filter.eventuallyEq_of_mem (hΩ.mem_nhds hx) hstep
    rw [smoothPartial_congr_of_eventuallyEq i heq]
    have hconst : DifferentiableAt ℝ (cliffordCoordinates fun _ : EuclideanPoint n =>
        CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i)) x := by
      have : cliffordCoordinates (fun _ : EuclideanPoint n =>
          CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i)) =
          fun _ => euclideanCliffordCoordinateEquiv n
            (CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i)) := rfl
      rw [this]
      exact differentiableAt_const _
    have hA : DifferentiableAt ℝ (cliffordCoordinates fun y =>
        CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) * f y) x := by
      have hmul : (fun y => CliffordAlgebra.ι (euclideanQuadraticForm n)
          (standardBasisVector i) * f y) =
          fun y => (LinearMap.mulLeft ℝ (CliffordAlgebra.ι (euclideanQuadraticForm n)
            (standardBasisVector i))) (f y) := rfl
      rw [hmul, cliffordCoordinates_comp_linearMap]
      exact (cliffordCoordinateMap _).differentiableAt.comp x (hdiff x hx)
    have hB : DifferentiableAt ℝ (cliffordCoordinates fun y =>
        CliffordAlgebra.ι (euclideanQuadraticForm n) y * smoothPartial i f y) x :=
      ((cliffordSmoothOn_smoothPosition (hpartialOn i)).cliffordSmoothAt hΩ hx).differentiableAt
        (by simp)
    rw [smoothPartial_add_apply i hA hB]
    have h1 : smoothPartial i (fun y =>
        CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) * f y) x =
        CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) *
          smoothPartial i f x := by
      rw [smoothPartial_mul_apply i hconst (hdiff x hx),
        show smoothPartial i (fun _ : EuclideanPoint n =>
            CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i)) x = 0 from
          congrFun (smoothPartial_const i _) x]
      rw [zero_mul, zero_add]
    have h2 : smoothPartial i (fun y =>
        CliffordAlgebra.ι (euclideanQuadraticForm n) y * smoothPartial i f y) x =
        CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) *
            smoothPartial i f x +
          CliffordAlgebra.ι (euclideanQuadraticForm n) x *
            smoothPartial i (smoothPartial i f) x :=
      smoothPartial_smoothPosition i
        (((hpartialOn i).cliffordSmoothAt hΩ hx).differentiableAt (by simp))
    rw [h1, h2, two_smul]
    abel
  rw [cliffordSmoothOn_smoothLaplacian_eqOn_sum (cliffordSmoothOn_smoothPosition hf) hΩ hx]
  simp only [hterm]
  rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.mul_sum]
  simp only [smoothPosition]
  rw [cliffordSmoothOn_smoothLaplacian_eqOn_sum hf hΩ hx]
  rfl

/-- **The criterion on an open set**: a function smooth on `Ω` is monogenic there exactly when it
and `x f` are both harmonic there. -/
theorem smoothMonogenicOnNhd_iff_harmonic_and_position (hf : CliffordSmoothOn f Ω)
    (hΩ : IsOpen Ω) :
    SmoothMonogenicOnNhd f Ω ↔
      Set.EqOn (smoothLaplacian f) 0 Ω ∧ Set.EqOn (smoothLaplacian (smoothPosition f)) 0 Ω := by
  constructor
  · intro hmono
    have hΔ := hmono.smoothLaplacian_eqOn_zero hΩ
    refine ⟨hΔ, ?_⟩
    intro x hx
    rw [smoothLaplacian_smoothPosition_eqOn hf hΩ hx]
    have hD : smoothDirac f x = 0 := (hmono x hx).2
    show (2 : ℝ) • smoothDirac f x + smoothPosition (smoothLaplacian f) x = 0
    rw [hD, smoothPosition, show smoothLaplacian f x = 0 from hΔ hx]
    simp
  · rintro ⟨hΔ, hΔX⟩
    rw [smoothMonogenicOnNhd_iff_of_isOpen hΩ]
    refine ⟨hf, ?_⟩
    intro x hx
    have h := smoothLaplacian_smoothPosition_eqOn hf hΩ hx
    rw [hΔX hx] at h
    have h2 : (2 : ℝ) • smoothDirac f x = 0 := by
      have hx0 : smoothPosition (smoothLaplacian f) x = 0 := by
        rw [smoothPosition, show smoothLaplacian f x = 0 from hΔ hx, mul_zero]
      show (2 : ℝ) • smoothDirac f x = 0
      have h' : (0 : EuclideanCliffordAlgebra n) =
          (2 : ℝ) • smoothDirac f x + smoothPosition (smoothLaplacian f) x := h
      rw [hx0, add_zero] at h'
      exact h'.symm
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

end CliffordAnalysis
