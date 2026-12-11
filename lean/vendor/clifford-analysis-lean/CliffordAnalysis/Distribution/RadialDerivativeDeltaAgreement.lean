/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Distribution.DeltaSignumCalculus
public import CliffordAnalysis.Distribution.PointSupportClasses

/-!
# The radial derivatives of `δ`: [Bra18] and [BSV17] agree

[Bra18] defines the radial derivatives of a distribution `T` in two ways: the even order ones of
`δ` directly, `⟨∂_r^{2ℓ}δ, φ⟩ = m(m + 1)⋯(m + 2ℓ − 1)/(2ℓ)! ⟨δ^{(2ℓ)}(r), Σ⁰[φ](r)⟩` [Bra18, (3)],
a distribution in its own right (`radialSecondPowDelta`, its spherical form
`radialSecondPowDelta_apply_sphericalMean`); and for every `T` through the cartesian operators,
`(ω∂_r)T = [−x⁻¹ET]`, `∂_rT = [x⁻¹ET]^∨`, `∂_r²T = [r⁻²E(E − 1)T]`, `r⁻¹∂_rT = [r⁻²ET]`
[Bra18, Definitions 1, 4, Proposition 4], classes of (signum)distributions. [BSV17] defines no
`∂_r` on distributions; its values on `δ` are the unique solutions of the relations it uses
(`ClassicalAnalysis/RadialDistribution/RadialDeltaRelations.lean`). This file proves that the
readings agree on `δ`:

* `realScalarD` — a real distribution `T ∈ D′(ℝ^m)` as the scalar distribution `T · 1` with values
  in `ℂ ⊗ ℝ_{0,m}`; `lapD_iterate_deltaD_eq_realScalarD`, `coordDerivD_deltaD_eq_realScalarD`:
  `Δᵏδ`, `∂ⱼδ` are the real ones;
* `radialSecondPowDelta_eq_realScalarD`, `radialSecondPowDelta_eq_of_relations` — **(3) is
  [BSV17]'s value**: [Bra18]'s `∂_r^{2k}δ` is `(m + 1)(m + 3)⋯(m + 2k − 1)/(2ᵏk!) Δᵏδ`, the value
  [BSV17, Corollary 1] forces;
* `IsContinuousD` closure (`isContinuousD_deltaD`, `IsContinuousD.coordDerivD`,
  `IsContinuousD.lmulD`, …), so that the full classes of [Bra18] are pinned by
  `ClassicalAnalysis/DistributionTheory/PointSupport.lean`:
  `eq_of_mem_radialSecondD_deltaD`, `eq_of_mem_radialFirstOverRD_deltaD` — **the continuous radial
  members of degree `−m − 2` of `∂_r²δ = [r⁻²E(E − 1)δ]` and `r⁻¹∂_rδ = [r⁻²Eδ]` are [BSV17]'s
  `½(m + 1)Δδ` and `−½Δδ`** (`m ≥ 2`); `eq_of_mem_radialDiracD_deltaD` — the continuous
  signum-radial member of `(ω∂_r)δ = [−x⁻¹Eδ]` is `∂δ` [BSV17, Proposition 2], in [BSV17]'s real
  components (`diracDeltaPow_one_eq_sum`); `eq_of_mem_radialDerivD_deltaD` — so the radial
  derivative `[∂_rδ] = [x⁻¹Eδ]^∨` of [Bra18, Definition 4] has the one member `−ω∂δ`
  [Bra18, Example 9] whose associated distribution is continuous and signum-radial.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open scoped Distributions

open ClassicalAnalysis

namespace CliffordAnalysis

variable {m : ℕ}

/-! ## Continuity -/

theorem continuous_testFunction_apply (y : EuclideanPoint m) :
    Continuous fun φ : 𝓓(euclideanOpens m, ℝ) => φ y :=
  (BoundedContinuousFunction.evalCLM ℝ y).continuous.comp
    (TestFunction.toBoundedContinuousFunctionCLM ℝ).continuous

theorem isContinuousD_deltaD : IsContinuousD (deltaD m) := fun ℓ => by
  have h : (fun φ : 𝓓(euclideanOpens m, ℝ) => ℓ (deltaD m φ)) =
      fun φ => ((φ 0 : ℝ) : ℂ) * ℓ 1 := by
    funext φ
    rw [deltaD_apply, map_smul, smul_eq_mul]
  rw [h]
  exact (Complex.continuous_ofReal.comp (continuous_testFunction_apply 0)).mul continuous_const

theorem isContinuousD_zero : IsContinuousD (0 : CliffordDist m) := fun ℓ =>
  (continuous_const (y := (0 : ℂ))).congr fun _ => by simp

theorem IsContinuousD.add {A B : CliffordDist m} (hA : IsContinuousD A) (hB : IsContinuousD B) :
    IsContinuousD (A + B) := fun ℓ =>
  ((hA ℓ).add (hB ℓ)).congr fun φ => by simp

theorem IsContinuousD.neg {A : CliffordDist m} (hA : IsContinuousD A) : IsContinuousD (-A) :=
  fun ℓ => (hA ℓ).neg.congr fun φ => by simp

theorem IsContinuousD.smul {A : CliffordDist m} (hA : IsContinuousD A) (c : ℂ) :
    IsContinuousD (c • A) := fun ℓ =>
  ((continuous_const (y := c)).mul (hA ℓ)).congr fun _ => by simp

theorem IsContinuousD.sum {ι : Type*} (s : Finset ι) {A : ι → CliffordDist m}
    (h : ∀ i ∈ s, IsContinuousD (A i)) : IsContinuousD (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isContinuousD_zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem IsContinuousD.lmulD {A : CliffordDist m} (hA : IsContinuousD A) (a : ComplexClifford m) :
    IsContinuousD (lmulD a A) := fun ℓ =>
  (hA (ℓ ∘ₗ LinearMap.mulLeft ℂ a)).congr fun _ => rfl

theorem IsContinuousD.rmulD {A : CliffordDist m} (hA : IsContinuousD A) (a : ComplexClifford m) :
    IsContinuousD (rmulD a A) := fun ℓ =>
  (hA (ℓ ∘ₗ LinearMap.mulRight ℂ a)).congr fun _ => rfl

theorem IsContinuousD.coordDerivD {A : CliffordDist m} (hA : IsContinuousD A) (j : Fin m) :
    IsContinuousD (coordDerivD j A) := fun ℓ =>
  ((hA ℓ).comp (testCoordDeriv m j).continuous).neg.congr fun φ => by simp

theorem IsContinuousD.coordMulD {A : CliffordDist m} (hA : IsContinuousD A) (j : Fin m) :
    IsContinuousD (coordMulD j A) := fun ℓ =>
  ((hA ℓ).comp (testCoordMul m j).continuous).congr fun _ => rfl

theorem IsContinuousD.lapD {A : CliffordDist m} (hA : IsContinuousD A) :
    IsContinuousD (lapD A) := by
  rw [lapD_apply]
  exact IsContinuousD.sum _ fun j _ => (hA.coordDerivD j).coordDerivD j

theorem IsContinuousD.diracD {A : CliffordDist m} (hA : IsContinuousD A) :
    IsContinuousD (diracD A) := by
  rw [diracD_apply]
  exact IsContinuousD.sum _ fun j _ => (hA.coordDerivD j).lmulD _

theorem isContinuousD_lapD_iterate_deltaD (k : ℕ) : IsContinuousD (lapD^[k] (deltaD m)) := by
  induction k with
  | zero => exact isContinuousD_deltaD
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.lapD

theorem isContinuousD_diracDeltaPow (k : ℕ) : IsContinuousD (diracDeltaPow m k) := by
  induction k with
  | zero => exact isContinuousD_deltaD
  | succ k ih => rw [diracDeltaPow_succ]; exact ih.diracD

/-! ## Real distributions as scalar ones -/

/-- **A real distribution `T ∈ D′(ℝ^m)` as the scalar distribution `T · 1`**. -/
def realScalarD (T : 𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] ℝ) : CliffordDist m :=
  scalarD (Complex.ofRealCLM.toLinearMap ∘ₗ T)

@[simp] theorem realScalarD_apply (T : 𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] ℝ)
    (φ : 𝓓(euclideanOpens m, ℝ)) : realScalarD T φ = ((T φ : ℝ) : ℂ) • (1 : ComplexClifford m) :=
  rfl

theorem realScalarD_smul (c : ℝ) (T : 𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] ℝ) :
    realScalarD (c • T) = (c : ℂ) • realScalarD T := by
  ext φ
  rw [LinearMap.smul_apply, realScalarD_apply, realScalarD_apply, LinearMap.smul_apply,
    smul_eq_mul, Complex.ofReal_mul, mul_smul]

/-- `δ` is the real `δ`. -/
theorem deltaD_eq_realScalarD : deltaD m = realScalarD (deltaLinear m) := by
  ext φ; rfl

/-- **`Δᵏδ` is the real one**: `lapD^[k] δ = (distLaplacian^[k] δ) · 1`. -/
theorem lapD_iterate_deltaD_eq_realScalarD (k : ℕ) :
    lapD^[k] (deltaD m) = realScalarD ((distLaplacian m)^[k] (deltaLinear m)) := by
  ext φ
  rw [lapD_iterate_apply, deltaD_apply, realScalarD_apply, distLaplacian_iterate_delta_apply,
    coe_testLaplacian_iterate]

/-- **`∂ⱼδ` is the real one**. -/
theorem coordDerivD_deltaD_eq_realScalarD (j : Fin m) :
    coordDerivD j (deltaD m) = realScalarD (distCoordDeriv m j (deltaLinear m)) := by
  ext φ
  simp [distCoordDeriv_apply, deltaLinear, neg_smul]

/-- **`∂δ = Σⱼ eⱼ∂ⱼδ`**, in [BSV17]'s real components. -/
theorem diracDeltaPow_one_eq_sum :
    diracDeltaPow m 1 =
      ∑ j, lmulD (cliffordE j) (realScalarD (distCoordDeriv m j (deltaLinear m))) := by
  rw [diracDeltaPow_succ, diracDeltaPow_zero, diracD_apply]
  simp_rw [coordDerivD_deltaD_eq_realScalarD]

/-! ## (3) is [BSV17]'s value -/

/-- **[Bra18]'s `∂_r^{2k}δ` of (3) is [BSV17]'s value**: `∂_r^{2k}δ =
(m + 1)(m + 3)⋯(m + 2k − 1)/(2ᵏk!) Δᵏδ`, the real distribution of [BSV17, Corollary 1]. -/
theorem radialSecondPowDelta_eq_realScalarD (k : ℕ) :
    radialSecondPowDelta m k = realScalarD ((1 / (2 ^ k * (k.factorial : ℝ)) *
      ∏ j ∈ Finset.range k, ((m : ℝ) + 2 * j + 1)) • (distLaplacian m)^[k] (deltaLinear m)) := by
  rw [radialSecondPowDelta_eq, diracDeltaPow_two_mul, smul_smul, realScalarD_smul,
    ← lapD_iterate_deltaD_eq_realScalarD]
  congr 1
  have hp : ((-1 : ℂ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
  rw [radialCoeff]
  push_cast
  linear_combination (∏ i ∈ Finset.range k, ((m : ℂ) + 2 * i + 1)) /
    (2 ^ k * (k.factorial : ℂ)) * hp

/-- **[Bra18] and [BSV17] agree on `∂_r^{2k}δ`**: the distribution of [Bra18, (3)] is the value
of `∂_r^{2k}δ` that the relations of [BSV17, Proposition 1, Corollary 1] force. -/
theorem radialSecondPowDelta_eq_of_relations {P B : ℕ → 𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] ℝ}
    (h₀ : P 0 = deltaLinear m) (h₁ : ∀ k, B k + P (k + 1) = (-((m : ℝ) + 2 * k)) • B k)
    (h₂ : ∀ k, distLaplacian m (P k) = P (k + 1) + ((m : ℝ) - 1) • B k) (k : ℕ) :
    radialSecondPowDelta m k = realScalarD (P k) := by
  rw [radialSecondPowDelta_eq_realScalarD, radialSecond_pow_delta_eq h₀ h₁ h₂]

/-! ## The classes of [Bra18] on `δ` are pinned at [BSV17]'s values -/

theorem isSignumRadialD_diracDeltaPow_one : IsSignumRadialD (diracDeltaPow m 1) :=
  gammaD_diracDeltaPow_odd 0

/-- **`∂_r²δ`**: for `m ≥ 2` the continuous radial member of degree `−m − 2` of
`∂_r²δ = [r⁻²E(E − 1)δ]` [Bra18, Proposition 4] is [BSV17]'s `½(m + 1)Δδ`. -/
theorem eq_of_mem_radialSecondD_deltaD (hm : 2 ≤ m) {S : CliffordDist m}
    (hS : S ∈ radialSecondD (deltaD m)) (hc : IsContinuousD S) (hr : IsRadialD S)
    (hh : IsHomogeneousD (-(m : ℂ) - 2) S) :
    S = realScalarD ((1 / 2 * ((m : ℝ) + 1)) • distLaplacian m (deltaLinear m)) := by
  have hk : -(m : ℂ) ≠ -(m : ℂ) + 2 := by intro h; norm_num at h
  have h := subsingleton_divNormSq_isRadialD hm hk (eulerD (eulerD (deltaD m)) - eulerD (deltaD m))
    ⟨hS, hc, hr, hh⟩ ⟨half_lapD_deltaD_mem_radialSecondD,
      (isContinuousD_lapD_iterate_deltaD 1).smul _, isRadialD_lapD_deltaD.smul _,
      isHomogeneousD_lapD_deltaD.smul _⟩
  rw [h, realScalarD_smul, ← Function.iterate_one (distLaplacian m),
    ← lapD_iterate_deltaD_eq_realScalarD, Function.iterate_one]
  congr 1
  push_cast
  ring

/-- **`r⁻¹∂_rδ`**: for `m ≥ 2` the continuous radial member of degree `−m − 2` of
`r⁻¹∂_rδ = [r⁻²Eδ]` [Bra18, Proposition 4] is [BSV17]'s `−½Δδ`. -/
theorem eq_of_mem_radialFirstOverRD_deltaD (hm : 2 ≤ m) {S : CliffordDist m}
    (hS : S ∈ radialFirstOverRD (deltaD m)) (hc : IsContinuousD S) (hr : IsRadialD S)
    (hh : IsHomogeneousD (-(m : ℂ) - 2) S) :
    S = realScalarD ((-(1 / 2 : ℝ)) • distLaplacian m (deltaLinear m)) := by
  have hk : -(m : ℂ) ≠ -(m : ℂ) + 2 := by intro h; norm_num at h
  have h := subsingleton_divNormSq_isRadialD hm hk (eulerD (deltaD m))
    ⟨hS, hc, hr, hh⟩ ⟨neg_half_lapD_deltaD_mem_radialFirstOverRD,
      (isContinuousD_lapD_iterate_deltaD 1).smul _, isRadialD_lapD_deltaD.smul _,
      isHomogeneousD_lapD_deltaD.smul _⟩
  rw [h, realScalarD_smul, ← Function.iterate_one (distLaplacian m),
    ← lapD_iterate_deltaD_eq_realScalarD, Function.iterate_one]
  congr 1
  push_cast
  ring

/-- **`(ω∂_r)δ`**: for `m ≥ 2` the continuous signum-radial member of `(ω∂_r)δ = [−x⁻¹Eδ]`
[Bra18, Definition 1] is `∂δ`, [BSV17, Proposition 2]. -/
theorem eq_of_mem_radialDiracD_deltaD (hm : 2 ≤ m) {S : CliffordDist m}
    (hS : S ∈ radialDiracD (deltaD m)) (hc : IsContinuousD S) (hs : IsSignumRadialD S) :
    S = diracDeltaPow m 1 :=
  subsingleton_divX_isSignumRadialD hm _ ⟨hS, hc, hs⟩
    ⟨diracDeltaPow_one_mem_radialDiracD, isContinuousD_diracDeltaPow 1,
      isSignumRadialD_diracDeltaPow_one⟩

/-- **`∂_rδ`**: for `m ≥ 2` the radial derivative `[∂_rδ] = [x⁻¹Eδ]^∨` of [Bra18, Definition 4]
has exactly one member whose associated distribution is continuous and signum-radial, the
signumdistribution `∂_rδ = −ω∂δ` of [Bra18, Example 9]. -/
theorem eq_of_mem_radialDerivD_deltaD (hm : 2 ≤ m) {S : CliffordSignum m}
    (hS : S ∈ radialDerivD (deltaD m)) (hc : IsContinuousD (wedge S))
    (hs : IsSignumRadialD (wedge S)) : S = radialDerivDelta m := by
  obtain ⟨R, hR, rfl⟩ := hS
  rw [wedge_vee] at hc hs
  have hR' : -R ∈ radialDiracD (deltaD m) := by
    change vecMulD (-R) = -eulerD (deltaD m)
    rw [map_neg, show vecMulD R = eulerD (deltaD m) from hR]
  have hsR : IsSignumRadialD (-R) := by
    change gammaD (-R) = ((m : ℂ) - 1) • (-R)
    rw [map_neg, hs, smul_neg]
  have h := eq_of_mem_radialDiracD_deltaD hm hR' hc.neg hsR
  rw [radialDerivDelta, omegaD, ← h, map_neg, neg_neg]

/-- `−ω∂δ` is in `[∂_rδ]`, with a continuous signum-radial associated distribution `−∂δ`. -/
theorem radialDerivDelta_wedge :
    wedge (radialDerivDelta m) = -diracDeltaPow m 1 ∧
      IsContinuousD (wedge (radialDerivDelta m)) ∧
      IsSignumRadialD (wedge (radialDerivDelta m)) := by
  have hw : wedge (radialDerivDelta m) = -diracDeltaPow m 1 := by
    rw [radialDerivDelta, omegaD, map_neg, wedge_vee]
  refine ⟨hw, hw ▸ (isContinuousD_diracDeltaPow 1).neg, ?_⟩
  rw [hw]
  change gammaD (-diracDeltaPow m 1) = ((m : ℂ) - 1) • (-diracDeltaPow m 1)
  rw [map_neg, isSignumRadialD_diracDeltaPow_one, smul_neg]

end CliffordAnalysis
