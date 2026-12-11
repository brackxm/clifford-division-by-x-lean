/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Smooth.RightDirac
public import CliffordAnalysis.Polynomial.TwoSided

/-!
# Two-sided monogenic functions, locally

`Smooth/RightDirac.lean` supplies the smooth right Dirac operator, and `Polynomial/TwoSided.lean`
does for polynomials what this file does for smooth functions: define the two-sided condition
`D f = 0 ∧ D_r f = 0` and prove the little that comes for free.

* `SmoothTwoSidedMonogenicAt`, `SmoothTwoSidedMonogenicOnNhd`: the predicates, as germ conditions
  at each point, with the same smoothness conjunct as the one-sided ones;
* `smoothTwoSidedMonogenicAt_smoothReverse_iff`: reversion exchanges the two one-sided
  conditions, so it preserves the two-sided one;
* `SmoothTwoSidedMonogenicOnNhd.harmonicOnNhd`: two-sided monogenic functions on an open set are
  harmonic there — immediate, being left monogenic;
* the Cauchy kernel is two-sided monogenic off the origin
  (`smoothTwoSidedMonogenicOnNhd_cauchyKernel`, in `Smooth/CauchyKernel.lean`, which imports
  this file).

**The two-sided condition is strictly stronger**, at the smooth level as at the polynomial one:
`Examples/TwoSided.lean` exhibits `x₀ + x₁e₁e₀`, left but not right monogenic, and
`Examples.not_smoothTwoSidedMonogenicAt_realize_twoSidedWitness` transports that to the smooth
layer through realization.

## Scope

As in the polynomial case: no decomposition, dimension count or basis for the two-sided
functions.  The definition and its invariances, so that later work has a name to attach to.
-/

@[expose] public section

noncomputable section

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ} {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
  {Ω : Set (EuclideanPoint n)} {x : EuclideanPoint n}

/-- `f` is **two-sided monogenic at `x`**: monogenic at `x` for both Dirac operators. -/
def SmoothTwoSidedMonogenicAt (f : EuclideanPoint n → EuclideanCliffordAlgebra n)
    (x : EuclideanPoint n) : Prop :=
  SmoothMonogenicAt f x ∧ smoothRightDirac f x = 0

/-- `f` is two-sided monogenic at every point of `Ω`. -/
def SmoothTwoSidedMonogenicOnNhd (f : EuclideanPoint n → EuclideanCliffordAlgebra n)
    (Ω : Set (EuclideanPoint n)) : Prop :=
  ∀ x ∈ Ω, SmoothTwoSidedMonogenicAt f x

theorem SmoothTwoSidedMonogenicAt.smoothMonogenicAt (hf : SmoothTwoSidedMonogenicAt f x) :
    SmoothMonogenicAt f x := hf.1

theorem SmoothTwoSidedMonogenicAt.smoothRightMonogenicAt (hf : SmoothTwoSidedMonogenicAt f x) :
    SmoothRightMonogenicAt f x := ⟨hf.1.1, hf.2⟩

/-- **Reversion preserves two-sided monogenicity**: it exchanges the two one-sided conditions. -/
theorem smoothTwoSidedMonogenicAt_smoothReverse_iff :
    SmoothTwoSidedMonogenicAt (smoothReverse f) x ↔ SmoothTwoSidedMonogenicAt f x := by
  constructor
  · rintro ⟨hleft, hright⟩
    have h1 : SmoothRightMonogenicAt f x :=
      smoothRightMonogenicAt_iff_smoothMonogenicAt_smoothReverse.mpr hleft
    have h2 : SmoothMonogenicAt f x :=
      smoothRightMonogenicAt_smoothReverse_iff.mp ⟨hleft.1, hright⟩
    exact ⟨h2, h1.2⟩
  · rintro ⟨hleft, hright⟩
    have h1 : SmoothRightMonogenicAt (smoothReverse f) x :=
      smoothRightMonogenicAt_smoothReverse_iff.mpr hleft
    have h2 : SmoothMonogenicAt (smoothReverse f) x :=
      smoothRightMonogenicAt_iff_smoothMonogenicAt_smoothReverse.mp ⟨hleft.1, hright⟩
    exact ⟨h2, h1.2⟩

theorem smoothTwoSidedMonogenicOnNhd_smoothReverse_iff :
    SmoothTwoSidedMonogenicOnNhd (smoothReverse f) Ω ↔ SmoothTwoSidedMonogenicOnNhd f Ω :=
  forall₂_congr fun _ _ => smoothTwoSidedMonogenicAt_smoothReverse_iff

/-- Two-sided monogenic functions on an open set are harmonic there. -/
theorem SmoothTwoSidedMonogenicOnNhd.harmonicOnNhd (hf : SmoothTwoSidedMonogenicOnNhd f Ω)
    (hΩ : IsOpen Ω) :
    InnerProductSpace.HarmonicOnNhd (cliffordCoordinatesL2 f) ((euclideanSpaceEquiv n) ⁻¹' Ω) :=
  SmoothMonogenicOnNhd.harmonicOnNhd (fun x hx => (hf x hx).1) hΩ

/-- A two-sided monogenic polynomial realizes to a two-sided monogenic function. -/
theorem polynomialTwoSidedMonogenic_realize {P : CliffordPolynomial n}
    (hP : PolynomialTwoSidedMonogenic P) (x : EuclideanPoint n) :
    SmoothTwoSidedMonogenicAt (cliffordPolynomialRealize n P) x := by
  refine ⟨⟨(cliffordPolynomialRealize_smooth P).cliffordSmoothAt x, ?_⟩, ?_⟩
  · rw [smoothDirac_cliffordPolynomialRealize, hP.1]
    exact congrFun (map_zero (cliffordPolynomialRealize n)) x
  · rw [smoothRightDirac_cliffordPolynomialRealize, hP.2]
    exact congrFun (map_zero (cliffordPolynomialRealize n)) x

end CliffordAnalysis
