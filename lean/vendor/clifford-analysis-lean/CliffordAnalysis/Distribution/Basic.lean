/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Smooth.FDeriv
public import ClassicalAnalysis.DistributionTheory.EuclideanOpens
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Clifford-valued distributions on Euclidean space

Mathlib's distribution space `𝓓'^{n}(Ω, F)` is vector-valued from the start and asks only
that the codomain `F` be a locally convex real topological vector space.  It therefore
accepts the same coordinate codomain `EuclideanCliffordCoordinates n = Finset (Fin n) → ℝ`
that the smooth layer already uses, and no norm has to be chosen on the Clifford algebra.

This file fixes the whole of `ℝⁿ` as the underlying open set, defines Clifford-valued
distributions as

`CliffordDistribution n = 𝓓'(⊤, EuclideanCliffordCoordinates n)`,

the left `A`-distributions of [BDS82, 4.1–4.3] restricted to real-valued test functions,
and embeds smooth Clifford-valued functions into it through `Distribution.ofFun` applied to
the canonical coordinate representation `cliffordCoordinates` (the embedding of [BDS82, 4.5]).

The three transport lemmas proved here are what make the embedding usable:

* `cliffordOfFun_sum` — the embedding turns finite pointwise sums into finite sums;
* `mapCLM_cliffordOfFun` — mathlib's `Distribution.mapCLM` realizes postcomposition with a
  real-linear map of the Clifford coefficient, in particular left Clifford multiplication;
* `lineDerivCLM_cliffordOfFun` — mathlib's `Distribution.lineDerivCLM` realizes the smooth
  layer's coordinate derivative `smoothPartial`.

The last one is the only analytic input: it is integration by parts,
`Mathlib/Analysis/Calculus/LineDeriv/IntegrationByParts.lean`.

Together they reduce every identity between distributional operators built from `mapCLM` and
`lineDerivCLM` to the corresponding identity between smooth functions.  The distributional
Dirac operator in `CliffordAnalysis.Distribution.Dirac` is exactly such an operator.

The two classical facts, injectivity (`cliffordOfFun_injective`) and the derivative
(`lineDerivCLM_cliffordOfFun`), are cited from [Sch66], the reference [BDS82, 4.7] gives, stated
there for complex-valued functions; the passage from almost-everywhere to pointwise equality is
proved here.
-/

@[expose] public section

open MeasureTheory TopologicalSpace
open scoped Distributions

noncomputable section

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

/-! ## The distribution space

On the whole space `euclideanOpens n = ⊤` (`ClassicalAnalysis/DistributionTheory/EuclideanOpens.lean`). -/

/-- Clifford-valued distributions on Euclidean `n`-space, taking values in the canonical
finite real coordinate space of the Clifford basis.

Using the coordinate codomain rather than the Clifford algebra itself matches the smooth
layer's convention exactly, and keeps the Clifford algebra free of any chosen norm.  These are the
left `A`-distributions of [BDS82, 4.1–4.3] restricted to real-valued test functions. -/
abbrev CliffordDistribution (n : ℕ) :=
  𝓓'(euclideanOpens n, EuclideanCliffordCoordinates n)

/-! ## Local integrability of smooth coordinate representations -/

/-- The coordinate representation of a smooth Clifford-valued function is continuous. -/
theorem CliffordSmooth.continuous_cliffordCoordinates
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : CliffordSmooth f) :
    Continuous (cliffordCoordinates f) :=
  hf.differentiable_cliffordCoordinates.continuous

/-- The coordinate representation of a smooth Clifford-valued function is locally integrable,
which is the hypothesis every `Distribution.ofFun` lemma asks for. -/
theorem CliffordSmooth.locallyIntegrableOn_cliffordCoordinates
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : CliffordSmooth f) :
    LocallyIntegrableOn (cliffordCoordinates f) (euclideanOpens n) volume :=
  (hf.continuous_cliffordCoordinates.locallyIntegrable).locallyIntegrableOn _

/-! ## Smooth functions as distributions -/

/-- The distribution induced by a Clifford-valued function on `ℝⁿ`, through its canonical
finite coordinate representation and Lebesgue measure.

This is mathlib's `Distribution.ofFun` composed with `cliffordCoordinates`; it is the zero
distribution when the coordinate representation fails to be locally integrable. -/
def cliffordOfFun (f : EuclideanPoint n → EuclideanCliffordAlgebra n) :
    CliffordDistribution n :=
  Distribution.ofFun (euclideanOpens n) (cliffordCoordinates f) volume ⊤

theorem cliffordOfFun_apply {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : CliffordSmooth f) (φ : 𝓓(euclideanOpens n, ℝ)) :
    cliffordOfFun f φ = ∫ x, φ x • cliffordCoordinates f x :=
  Distribution.ofFun_apply hf.locallyIntegrableOn_cliffordCoordinates

@[simp]
theorem cliffordCoordinates_zero :
    cliffordCoordinates (0 : EuclideanPoint n → EuclideanCliffordAlgebra n) = 0 := by
  funext x
  simp [cliffordCoordinates]

@[simp]
theorem cliffordOfFun_zero :
    cliffordOfFun (0 : EuclideanPoint n → EuclideanCliffordAlgebra n) = 0 := by
  rw [cliffordOfFun, cliffordCoordinates_zero]
  exact Distribution.ofFun_zero

/-- Smooth functions that induce the same distribution are equal ([Sch66, I §1, p. 18, and I §2,
Théorème III, p. 25]).  This is the honest statement that the embedding loses nothing: it is
mathlib's `Distribution.ofFun_injective` (almost-everywhere equality) upgraded by continuity. -/
theorem cliffordOfFun_injective {f g : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : CliffordSmooth f) (hg : CliffordSmooth g) (h : cliffordOfFun f = cliffordOfFun g) :
    f = g := by
  have hae : cliffordCoordinates f =ᵐ[volume.restrict (euclideanOpens n)] cliffordCoordinates g :=
    Distribution.ofFun_injective hf.locallyIntegrableOn_cliffordCoordinates
      hg.locallyIntegrableOn_cliffordCoordinates h
  rw [Opens.coe_top, Measure.restrict_univ] at hae
  refine cliffordCoordinates_injective ?_
  exact (hf.continuous_cliffordCoordinates.ae_eq_iff_eq volume
    hg.continuous_cliffordCoordinates).mp hae

/-! ## Transport of finite sums -/

/-- The embedding turns a finite pointwise sum of smooth functions into the corresponding
finite sum of distributions. -/
theorem cliffordOfFun_sum {ι : Type*} (s : Finset ι)
    {g : ι → EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hg : ∀ i ∈ s, CliffordSmooth (g i)) :
    cliffordOfFun (fun x => ∑ i ∈ s, g i x) = ∑ i ∈ s, cliffordOfFun (g i) := by
  have hsum : CliffordSmooth (fun x => ∑ i ∈ s, g i x) := CliffordSmooth.sum s hg
  ext φ : 1
  rw [cliffordOfFun_apply hsum]
  have hcoord : ∀ x, cliffordCoordinates (fun y => ∑ i ∈ s, g i y) x =
      ∑ i ∈ s, cliffordCoordinates (g i) x := fun x => by
    simp [cliffordCoordinates, map_sum]
  simp only [hcoord, Finset.smul_sum]
  rw [integral_finsetSum s fun i hi => φ.integrable_smul
    (hg i hi).locallyIntegrableOn_cliffordCoordinates]
  rw [sum_apply]
  exact Finset.sum_congr rfl fun i hi => (cliffordOfFun_apply (hg i hi) φ).symm

/-! ## Transport of real-linear maps of the Clifford coefficient -/

/-- Mathlib's `Distribution.mapCLM`, applied to the continuous coordinate realization of a
real-linear map `L` of the Clifford coefficient, is postcomposition with `L`.

For `L = LinearMap.mulLeft ℝ a` this says that left Clifford multiplication by a constant
passes through the embedding, which is what the distributional Dirac operator needs. -/
theorem mapCLM_cliffordOfFun
    (L : EuclideanCliffordAlgebra n →ₗ[ℝ] EuclideanCliffordAlgebra n)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : CliffordSmooth f) :
    Distribution.mapCLM (cliffordCoordinateMap L) (cliffordOfFun f) =
      cliffordOfFun (fun x => L (f x)) := by
  have hL : CliffordSmooth (fun x => L (f x)) := hf.comp_linearMap L
  ext φ : 1
  rw [Distribution.mapCLM_apply, cliffordOfFun_apply hf, cliffordOfFun_apply hL,
    ← ContinuousLinearMap.integral_comp_comm (cliffordCoordinateMap L)
      (φ.integrable_smul hf.locallyIntegrableOn_cliffordCoordinates)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp [cliffordCoordinates, map_smul]

/-! ## Transport of the distributional derivative

This is the one place where an analytic theorem is used, namely integration by parts. -/

/-- **Mathlib's distributional line derivative agrees with the smooth layer's coordinate
derivative.**

`Distribution.lineDerivCLM v` is defined by duality, `(∂_v T) φ = - T (∂_v φ)` [BDS82, 4.4];
the content here is that for smooth `f` the dual derivative is the honest one ([Sch66, II §1,
eq. (II, 1; 4), p. 35]).  The proof is integration by parts in the direction
`standardBasisVector i`, using that a test function is compactly supported. -/
theorem lineDerivCLM_cliffordOfFun (i : Fin n)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : CliffordSmooth f) :
    Distribution.lineDerivCLM (standardBasisVector i) (cliffordOfFun f) =
      cliffordOfFun (smoothPartial i f) := by
  have hpartial : CliffordSmooth (smoothPartial i f) := hf.smoothPartial i
  have hfli := hf.locallyIntegrableOn_cliffordCoordinates
  have hpli := hpartial.locallyIntegrableOn_cliffordCoordinates
  -- The coordinate representation of `smoothPartial i f` is the directional derivative.
  have hcoord : cliffordCoordinates (smoothPartial i f) =
      fun x => fderiv ℝ (cliffordCoordinates f) x (standardBasisVector i) :=
    cliffordCoordinates_smoothPartial i hf
  ext φ : 1
  have hφ : Differentiable ℝ (⇑φ) := φ.contDiff.differentiable (by simp)
  -- The test function `∂_{eᵢ} φ`, and the identification of its values with `fderiv`.
  set ψ : 𝓓(euclideanOpens n, ℝ) :=
    TestFunction.lineDerivCLM ℝ (standardBasisVector i) φ with hψ
  have hψ_apply : ∀ x, ψ x = fderiv ℝ (⇑φ) x (standardBasisVector i) := fun x => by
    rw [hψ, TestFunction.lineDerivCLM_apply_of_le le_top,
      (hφ x).lineDeriv_eq_fderiv]
  rw [Distribution.lineDerivCLM_apply, cliffordOfFun_apply hf ψ, cliffordOfFun_apply hpartial]
  simp only [hcoord, hψ_apply]
  refine (integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ := volume)
    (f := ⇑φ) (g := cliffordCoordinates f) (v := standardBasisVector i) ?_ ?_ ?_ ?_ ?_).symm
  · exact (ψ.integrable_smul hfli).congr (.of_forall fun x => by simp only [hψ_apply])
  · exact (φ.integrable_smul hpli).congr (.of_forall fun x => by simp only [hcoord])
  · exact φ.integrable_smul hfli
  · exact fun x _ => hφ x
  · exact fun x _ => hf.differentiable_cliffordCoordinates x

end CliffordAnalysis
