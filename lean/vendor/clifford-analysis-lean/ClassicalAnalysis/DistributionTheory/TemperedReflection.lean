/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Analysis.Distribution.TemperedDistribution

/-!
# The reflection of tempered distributions and `F⁻¹ = RF = FR`

[Bra24b, §2, p. 7]: the flip operator `R[T](x) = T(−x)`, on tempered distributions
`⟨RT, φ⟩ = ⟨T, φ(−·)⟩`, through mathlib's composition of Schwartz functions with the linear
equivalence `−id` (`temperedReflect`); and the inverse Fourier transform as the Fourier transform
followed or preceded by it, `F⁻¹ = RF = FR` (`fourierInv_eq_temperedReflect_fourier`,
`fourierInv_eq_fourier_temperedReflect`), from mathlib's `𝓕⁻ f(w) = 𝓕 f(−w)`.

Clifford-free.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open scoped SchwartzMap FourierTransform

namespace ClassicalAnalysis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable (V) in
/-- The reflection `φ ↦ φ(−·)` of Schwartz functions. -/
abbrev schwartzFlip : 𝓢(V, ℂ) →L[ℂ] 𝓢(V, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (LinearIsometryEquiv.neg ℝ (E := V)).toContinuousLinearEquiv

theorem schwartzFlip_apply (φ : 𝓢(V, ℂ)) (x : V) : schwartzFlip V φ x = φ (-x) := rfl

variable (V) in
/-- **The flip operator** `R`, `⟨RT, φ⟩ = ⟨T, φ(−·)⟩` [Bra24b, p. 7]. -/
def temperedReflect : 𝓢'(V, ℂ) →L[ℂ] 𝓢'(V, ℂ) :=
  PointwiseConvergenceCLM.precomp ℂ (schwartzFlip V)

theorem temperedReflect_apply (T : 𝓢'(V, ℂ)) (φ : 𝓢(V, ℂ)) :
    temperedReflect V T φ = T (schwartzFlip V φ) := rfl

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- On Schwartz functions, `F⁻¹[φ] = F[φ(−·)]`. -/
theorem schwartz_fourierInv_eq_fourier_reflect (φ : 𝓢(V, ℂ)) :
    𝓕⁻ φ = 𝓕 (schwartzFlip V φ) := by
  ext x
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_comp_neg,
    SchwartzMap.fourier_coe]
  rfl

/-- **`F⁻¹ = RF`** [Bra24b, p. 7] on tempered distributions. -/
theorem fourierInv_eq_temperedReflect_fourier (T : 𝓢'(V, ℂ)) :
    𝓕⁻ T = temperedReflect V (𝓕 T) := by
  ext φ
  rw [TemperedDistribution.fourierInv_apply, temperedReflect_apply,
    TemperedDistribution.fourier_apply, schwartz_fourierInv_eq_fourier_reflect]

/-- **`F⁻¹ = FR`** [Bra24b, p. 7] on tempered distributions. -/
theorem fourierInv_eq_fourier_temperedReflect (T : 𝓢'(V, ℂ)) :
    𝓕⁻ T = 𝓕 (temperedReflect V T) := by
  ext φ
  rw [TemperedDistribution.fourierInv_apply, TemperedDistribution.fourier_apply,
    temperedReflect_apply, SchwartzMap.fourierInv_apply_eq]

end ClassicalAnalysis
