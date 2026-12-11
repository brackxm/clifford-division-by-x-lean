/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Distribution.RadialFamiliesCartesian
public import CliffordAnalysis.Distribution.TemperedClifford
public import ClassicalAnalysis.DistributionTheory.PointSupport

/-!
# Action uniqueness on the full classes, by the structure of distributions supported at the origin

[Bra24a, §6] (i), (iv), (v) on the full classes of all solutions. The library's distributions with
values in `ℂ ⊗ ℝ_{0,m}` (`CliffordDist m`) are linear functionals on the test functions without
topology; a distribution in the sense of [Bra24a] is continuous, and so is every member of its
classes. Here continuity is the predicate `IsContinuousD`: every complex linear functional on the
algebra turns `T` into a continuous scalar functional (on a finite-dimensional algebra this is
continuity for its unique Hausdorff vector topology).

* `isVanishingOn_of_normSqMulD_eq_zero` — a null-solution of `r²` vanishes on the test functions
  supported away from the origin (they are `r²ψ`, `exists_testNormSqMul_eq`);
* `eulerD_apply_test` — `⟨ET, φ⟩ = −⟨T, mφ + Eφ⟩`, `Eφ(x) = Dφ(x)x` (`testEulerAt 0`);
* `eq_zero_of_normSqMulD_eq_zero_of_eulerD` — **a continuous null-solution of `r²` homogeneous of
  degree `μ ∉ {−m, −m − 1, …}` vanishes**, and `eq_rmulD_deltaD_of_normSqMulD_eq_zero_of_eulerD` —
  one of degree `−m` is `δc`: the homogeneous distributions supported at the origin
  (`ClassicalAnalysis/DistributionTheory/PointSupport.lean`, through the functionals on the
  algebra);
* `lapD_normSqMulD` — `Δr² = r²Δ + 4E + 2m` on distributions;
* `subsingleton_divX_isSignumRadialD` — **[Bra24a, §6 (i)] on the full class**: the class
  `[x⁻¹T] = {S : xS = T}` has at most one continuous signum-radial member (`m ≥ 2`): the difference
  `D` of two has `xD = 0`, so `r²D = 0`, and `ΓD = (m − 1)D` with `∂xD = −ED + ΓD − mD` gives
  `ED = −D`, a degree no distribution supported at the origin has;
* `subsingleton_divNormSq_isRadialD` — **[Bra24a, §6 (iv)] on the full class**: for
  `k ≠ −m + 2`, `[r⁻²T] = {S : r²S = T}` has at most one continuous radial member homogeneous of
  degree `k − 2` (`m ≥ 2`): with `μ = k − 2`, `Δ(r²D) = 0` and `r²Δ = E(E − 1) + (m − 1)E + Δ*`,
  `Δ*D = 0`, give `(μ + 2)(μ + m)D = 0`, and `μ = −2 ≠ −m` is not a degree at the origin;
* `subsingleton_divNormSq_isSignumRadialD` — **[Bra24a, §6 (v)] on the full class**: for
  `k ≠ −m + 1`, at most one continuous signum-radial member homogeneous of degree `k − 2`
  (`m ≥ 2`): now `Δ*D = −(m − 1)D` and `(μ + 1)(μ + m + 1)D = 0`.

[Bra24a, §6] (ii) and (iii) fail on the full classes (`not_subsingleton_divX_homogeneous`,
`not_subsingleton_divNormSq_homogeneous`: their witnesses `e₁∂₂δ + e₂∂₁δ`, `∂₁∂₂δ` are continuous).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped Distributions ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {m : ℕ}

/-! ## Continuity -/

/-- **A continuous distribution with values in `ℂ ⊗ ℝ_{0,m}`**: every complex linear functional
`ℓ` on the algebra turns `T` into a continuous functional `φ ↦ ℓ⟨T, φ⟩` on `𝓓(ℝ^m)`. -/
def IsContinuousD (T : CliffordDist m) : Prop :=
  ∀ ℓ : Module.Dual ℂ (ComplexClifford m), Continuous fun φ : 𝓓(euclideanOpens m, ℝ) => ℓ (T φ)

theorem IsContinuousD.sub {A B : CliffordDist m} (hA : IsContinuousD A) (hB : IsContinuousD B) :
    IsContinuousD (A - B) := fun ℓ =>
  ((hA ℓ).sub (hB ℓ)).congr fun φ => by simp

/-! ## Null-solutions of `r²` are supported at the origin -/

/-- `⟨r²T, φ⟩ = ⟨T, r²φ⟩`. -/
theorem normSqMulD_apply_test (T : CliffordDist m) (φ : 𝓓(euclideanOpens m, ℝ)) :
    normSqMulD T φ = T (testNormSqMul m φ) := by
  rw [normSqMulD_apply, LinearMap.sum_apply, testNormSqMul_eq_sum, map_sum]
  rfl

/-- **A test function vanishing near the origin is `r²ψ`** for a test function `ψ`. -/
theorem exists_testNormSqMul_eq {φ : 𝓓(euclideanOpens m, ℝ)}
    (hφ : (0 : EuclideanPoint m) ∉ tsupport φ) : ∃ ψ, testNormSqMul m ψ = φ := by
  set q : EuclideanPoint m → ℝ := fun y => ∑ k, y k * y k with hqdef
  have hev : ⇑φ =ᶠ[𝓝 0] 0 := notMem_tsupport_iff_eventuallyEq.1 hφ
  set g : EuclideanPoint m → ℝ := fun y => φ y / q y with hgdef
  have hg : ContDiff ℝ ∞ g := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y = 0
    · subst hy
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hev] with z hz
      simp [g, hz]
    · exact φ.contDiff.contDiffAt.div contDiff_normSq_sum.contDiffAt
        fun h => hy ((sum_mul_self_eq_zero_iff y).1 h)
  have hgs : HasCompactSupport g := φ.hasCompactSupport.mono fun y hy => by
    simp only [Function.mem_support, g] at hy ⊢
    exact fun h => hy (by rw [h, zero_div])
  refine ⟨⟨g, hg, hgs, by simp⟩, ?_⟩
  ext y
  change g y * q y = φ y
  by_cases hy : φ y = 0
  · simp [g, hy]
  · have hy0 : y ≠ 0 := by rintro rfl; exact hy hev.self_of_nhds
    have hqy : q y ≠ 0 := fun h => hy0 ((sum_mul_self_eq_zero_iff y).1 h)
    simp only [g]
    rw [div_mul_cancel₀ _ hqy]

/-- **A null-solution of `r²` vanishes on the test functions supported away from the origin.** -/
theorem isVanishingOn_of_normSqMulD_eq_zero {T : CliffordDist m} (h : normSqMulD T = 0) :
    Distribution.IsVanishingOn T {0}ᶜ := by
  intro φ hφ
  obtain ⟨ψ, rfl⟩ := exists_testNormSqMul_eq (Set.subset_compl_singleton_iff.1 hφ)
  rw [← normSqMulD_apply_test, h, LinearMap.zero_apply]

/-! ## The Euler operator on test functions -/

/-- `∑ₖ ∂ₖ(xₖφ) = mφ + Eφ` as test functions. -/
theorem sum_testCoordDeriv_testCoordMul_eq (φ : 𝓓(euclideanOpens m, ℝ)) :
    ∑ k, testCoordDeriv m k (testCoordMul m k φ) = (m : ℝ) • φ + testEulerAt 0 φ := by
  ext y
  rw [congrFun (coe_sum_testCoordDeriv_testCoordMul φ) y, eulerOp_eq_fderiv]
  simp

/-- **`⟨ET, φ⟩ = −⟨T, mφ + Eφ⟩`**. -/
theorem eulerD_apply_test (T : CliffordDist m) (φ : 𝓓(euclideanOpens m, ℝ)) :
    eulerD T φ = -T ((m : ℝ) • φ + testEulerAt 0 φ) := by
  rw [← sum_testCoordDeriv_testCoordMul_eq, eulerD_apply, LinearMap.sum_apply, map_sum,
    ← Finset.sum_neg_distrib]
  rfl

/-! ## Homogeneous distributions supported at the origin -/

/-- The scalar functional `φ ↦ ℓ⟨T, φ⟩`. -/
def dualCoordD (ℓ : Module.Dual ℂ (ComplexClifford m)) (T : CliffordDist m) :
    𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] ℂ :=
  (ℓ.restrictScalars ℝ) ∘ₗ T

theorem dualCoordD_apply (ℓ : Module.Dual ℂ (ComplexClifford m)) (T : CliffordDist m)
    (φ : 𝓓(euclideanOpens m, ℝ)) : dualCoordD ℓ T φ = ℓ (T φ) := rfl

/-- The hypotheses of the point-support theorems, read through `ℓ`. -/
theorem dualCoordD_hyps {D : CliffordDist m} (hc : IsContinuousD D) (hr : normSqMulD D = 0)
    {μ : ℂ} (hE : eulerD D = μ • D) (ℓ : Module.Dual ℂ (ComplexClifford m)) :
    Continuous (dualCoordD ℓ D) ∧ Distribution.IsVanishingOn (dualCoordD ℓ D) {0}ᶜ ∧
      ∀ ψ, dualCoordD ℓ D (testEulerAt 0 ψ) = (-μ - m) • dualCoordD ℓ D ψ := by
  refine ⟨hc ℓ, fun u hu => ?_, fun ψ => ?_⟩
  · rw [dualCoordD_apply, isVanishingOn_of_normSqMulD_eq_zero hr u hu, map_zero]
  · have h1 := congrArg (fun S : CliffordDist m => S ψ) hE
    simp only [LinearMap.smul_apply, eulerD_apply_test, map_add] at h1
    rw [LinearMap.map_smul, ← Complex.coe_smul, Complex.ofReal_natCast] at h1
    have h2 : D (testEulerAt 0 ψ) = (-μ - m) • D ψ := by
      linear_combination (norm := module) -h1
    rw [dualCoordD_apply, dualCoordD_apply, h2, map_smul]

/-- **A continuous null-solution of `r²`, homogeneous of a degree `μ ∉ {−m, −m − 1, …}`,
vanishes**: a distribution supported at the origin and homogeneous of degree `μ` has
`μ ∈ {−m, −m − 1, …}` or vanishes (`ClassicalAnalysis.eq_zero_of_isVanishingOn_of_testEulerAt'`). -/
theorem eq_zero_of_normSqMulD_eq_zero_of_eulerD {D : CliffordDist m} (hc : IsContinuousD D)
    (hr : normSqMulD D = 0) {μ : ℂ} (hE : eulerD D = μ • D) (hμ : ∀ j : ℕ, μ ≠ -(m : ℂ) - j) :
    D = 0 := by
  ext φ
  refine complexClifford_ext_dual fun ℓ => ?_
  obtain ⟨h1, h2, h3⟩ := dualCoordD_hyps hc hr hE ℓ
  have := eq_zero_of_isVanishingOn_of_testEulerAt' (dualCoordD ℓ D) h1 h2 h3
    fun j hj => hμ j (by linear_combination -hj)
  rw [LinearMap.zero_apply, map_zero, ← dualCoordD_apply, this, LinearMap.zero_apply]

/-- **A continuous null-solution of `r²`, homogeneous of degree `−m`, is `δc`**, with
`c = ⟨D, φ₀⟩` for any test function `φ₀` with `φ₀(0) = 1` (the bump `originBumpTest`). -/
theorem eq_rmulD_deltaD_of_normSqMulD_eq_zero_of_eulerD {D : CliffordDist m}
    (hc : IsContinuousD D) (hr : normSqMulD D = 0) (hE : eulerD D = -(m : ℂ) • D) :
    D = rmulD (D (originBumpTest m)) (deltaD m) := by
  ext φ
  refine complexClifford_ext_dual fun ℓ => ?_
  obtain ⟨h1, h2, h3⟩ := dualCoordD_hyps hc hr hE ℓ
  set ψ := φ - φ 0 • originBumpTest m
  have hψ := eq_zero_of_isVanishingOn_of_testEulerAt (dualCoordD ℓ D) h1 h2 h3 ψ
    fun j hj => by
      have hj0 : j = 0 := by exact_mod_cast (by linear_combination -hj : (j : ℂ) = 0)
      subst hj0
      ext v
      simp [ψ, originBumpTest_zero]
  rw [dualCoordD_apply, map_sub, map_smul, map_sub, LinearMap.map_smul_of_tower,
    sub_eq_zero] at hψ
  rw [rmulD_apply, deltaD_apply, smul_mul_assoc, one_mul, map_smul, hψ, Complex.real_smul,
    smul_eq_mul]

/-! ## `Δr² = r²Δ + 4E + 2m` -/

/-- **`Δ(r²T) = r²ΔT + 4ET + 2mT`**. -/
theorem lapD_normSqMulD (T : CliffordDist m) :
    lapD (normSqMulD T) = normSqMulD (lapD T) + (4 : ℂ) • eulerD T + (2 * (m : ℂ)) • T := by
  rw [normSqMulD_apply, normSqMulD_apply, eulerD_apply, map_sum]
  simp only [lapD_coordMulD, map_add, map_smul, coordDerivD_coordMulD, ite_true, smul_add,
    Finset.sum_add_distrib, ← Finset.smul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℂ]
  module

/-! ## [Bra24a, §6] (i), (iv), (v) on the full classes -/

/-- **[Bra24a, §6 (i)] on the full class**: `[x⁻¹T] = {S : xS = T}` has at most one continuous
signum-radial member (`m ≥ 2`). -/
theorem subsingleton_divX_isSignumRadialD (hm : 2 ≤ m) (T : CliffordDist m) :
    {S ∈ divX T | IsContinuousD S ∧ IsSignumRadialD S}.Subsingleton := by
  rintro S₁ ⟨h₁, hc₁, hs₁⟩ S₂ ⟨h₂, hc₂, hs₂⟩
  have hx : vecMulD (S₁ - S₂) = 0 := sub_mem_divX_zero h₁ h₂
  have hs : gammaD (S₁ - S₂) = ((m : ℂ) - 1) • (S₁ - S₂) := hs₁.sub hs₂
  have hr : normSqMulD (S₁ - S₂) = 0 := by
    have := vecMulD_vecMulD (S₁ - S₂)
    rw [hx, map_zero, eq_comm, neg_eq_zero] at this
    exact this
  have hE : eulerD (S₁ - S₂) = (-1 : ℂ) • (S₁ - S₂) := by
    have := diracD_vecMulD (S₁ - S₂)
    rw [hx, map_zero, hs] at this
    linear_combination (norm := module) this
  refine sub_eq_zero.1 (eq_zero_of_normSqMulD_eq_zero_of_eulerD (hc₁.sub hc₂) hr hE fun j hj => ?_)
  have : ((m + j : ℕ) : ℂ) = 1 := by push_cast; linear_combination hj
  norm_cast at this; omega

/-- With `r²D = 0` and `ED = μD`: `(μ² + (m + 2)μ + 2m)D + Δ*D = 0`. -/
theorem lapBeltramiD_of_normSqMulD_eq_zero {D : CliffordDist m} (hr : normSqMulD D = 0) {μ : ℂ}
    (hE : eulerD D = μ • D) :
    (μ ^ 2 + ((m : ℂ) + 2) * μ + 2 * m) • D + lapBeltramiD D = 0 := by
  have h1 := lapD_normSqMulD D
  rw [hr, map_zero, normSqMulD_lapD, hE, map_smul, hE] at h1
  linear_combination (norm := module) -h1

/-- **[Bra24a, §6 (iv)] on the full class**: for `k ≠ −m + 2`, `[r⁻²T] = {S : r²S = T}` has at
most one continuous radial member homogeneous of degree `k − 2` (`m ≥ 2`). -/
theorem subsingleton_divNormSq_isRadialD (hm : 2 ≤ m) {k : ℂ} (hk : k ≠ -(m : ℂ) + 2)
    (T : CliffordDist m) :
    {S ∈ divNormSq T | IsContinuousD S ∧ IsRadialD S ∧ IsHomogeneousD (k - 2) S}.Subsingleton := by
  rintro S₁ ⟨h₁, hc₁, hR₁, hh₁⟩ S₂ ⟨h₂, hc₂, hR₂, hh₂⟩
  have hr : normSqMulD (S₁ - S₂) = 0 := by
    rw [map_sub, mem_divNormSq.1 h₁, mem_divNormSq.1 h₂, sub_self]
  have hE : eulerD (S₁ - S₂) = (k - 2) • (S₁ - S₂) := hh₁.sub hh₂
  have hΓ : gammaD (S₁ - S₂) = 0 := gammaD_eq_zero_of_isRadialD (hR₁.sub hR₂)
  have h0 := lapBeltramiD_of_normSqMulD_eq_zero hr hE
  rw [lapBeltramiD_apply, hΓ, map_zero, smul_zero, sub_zero, add_zero] at h0
  refine sub_eq_zero.1 ?_
  by_cases hμ : (k - 2) ^ 2 + ((m : ℂ) + 2) * (k - 2) + 2 * m = 0
  · -- `(μ + 2)(μ + m) = 0` with `μ ≠ −m`: `μ = −2`, not a degree at the origin
    have hk2 : k - 2 = -2 := by
      have hf : (k - 2 + 2) * (k - 2 + m) = 0 := by linear_combination hμ
      rcases mul_eq_zero.1 hf with h | h
      · linear_combination h
      · exact absurd (by linear_combination h) hk
    refine eq_zero_of_normSqMulD_eq_zero_of_eulerD (hc₁.sub hc₂) hr hE fun j hj => ?_
    have : ((m + j : ℕ) : ℂ) = 2 := by push_cast; linear_combination hj - hk2
    norm_cast at this
    have hj0 : j = 0 := by omega
    subst hj0
    exact hk (by push_cast at hj; linear_combination hj)
  · exact (smul_eq_zero.1 h0).resolve_left hμ

/-- **[Bra24a, §6 (v)] on the full class**: for `k ≠ −m + 1`, `[r⁻²T] = {S : r²S = T}` has at
most one continuous signum-radial member homogeneous of degree `k − 2` (`m ≥ 2`). -/
theorem subsingleton_divNormSq_isSignumRadialD (hm : 2 ≤ m) {k : ℂ} (hk : k ≠ -(m : ℂ) + 1)
    (T : CliffordDist m) :
    {S ∈ divNormSq T | IsContinuousD S ∧ IsSignumRadialD S ∧
      IsHomogeneousD (k - 2) S}.Subsingleton := by
  rintro S₁ ⟨h₁, hc₁, hs₁, hh₁⟩ S₂ ⟨h₂, hc₂, hs₂, hh₂⟩
  have hr : normSqMulD (S₁ - S₂) = 0 := by
    rw [map_sub, mem_divNormSq.1 h₁, mem_divNormSq.1 h₂, sub_self]
  have hE : eulerD (S₁ - S₂) = (k - 2) • (S₁ - S₂) := hh₁.sub hh₂
  have hΓ : gammaD (S₁ - S₂) = ((m : ℂ) - 1) • (S₁ - S₂) := hs₁.sub hs₂
  have h0 := lapBeltramiD_of_normSqMulD_eq_zero hr hE
  rw [lapBeltramiD_apply, hΓ, map_smul, hΓ] at h0
  have h0' : ((k - 2 + 1) * (k - 2 + m + 1)) • (S₁ - S₂) = 0 := by
    linear_combination (norm := module) h0
  refine sub_eq_zero.1 ?_
  by_cases hμ : k - 2 + 1 = 0
  · refine eq_zero_of_normSqMulD_eq_zero_of_eulerD (hc₁.sub hc₂) hr hE fun j hj => ?_
    have : ((m + j : ℕ) : ℂ) = 1 := by push_cast; linear_combination hj - hμ
    norm_cast at this; omega
  · refine (smul_eq_zero.1 h0').resolve_left (mul_ne_zero hμ fun h => hk ?_)
    linear_combination h

end CliffordAnalysis
