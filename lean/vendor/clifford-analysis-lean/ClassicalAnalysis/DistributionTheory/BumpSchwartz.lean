/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.Basic

/-!
# Real test functions and smooth bumps as complex Schwartz functions

* `realTestSchwartz` — a smooth compactly supported real function `φ` as the complex Schwartz
  function `x ↦ (φ x : ℂ)`, `realTestSchwartz_apply`;
* `contDiffBumpSchwartz` — a smooth bump as one, `contDiffBumpSchwartz_apply`.

The test functions of the witnesses and of the uniqueness arguments in
`ClassicalAnalysis/NormalizedRadial/`, `ClassicalAnalysis/DistributionTheory/TemperedProduct.lean` and
`ClassicalAnalysis/Fourier/ConvolutionKernelSymbols.lean` are instances. Clifford-free.
-/

@[expose] public section

noncomputable section

open scoped ContDiff SchwartzMap

namespace ClassicalAnalysis

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A smooth compactly supported real function as a complex Schwartz function. -/
def realTestSchwartz {φ : V → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) :
    𝓢(V, ℂ) :=
  (hcs.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hφ)

theorem realTestSchwartz_apply {φ : V → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
    (x : V) : realTestSchwartz hφ hcs x = (φ x : ℂ) := rfl

/-- A smooth bump as a complex Schwartz function. -/
def contDiffBumpSchwartz [HasContDiffBump V] [FiniteDimensional ℝ V] {c : V}
    (f : ContDiffBump c) : 𝓢(V, ℂ) :=
  realTestSchwartz f.contDiff f.hasCompactSupport

theorem contDiffBumpSchwartz_apply [HasContDiffBump V] [FiniteDimensional ℝ V] {c : V}
    (f : ContDiffBump c) (x : V) : contDiffBumpSchwartz f x = ((f x : ℝ) : ℂ) := rfl

end ClassicalAnalysis
