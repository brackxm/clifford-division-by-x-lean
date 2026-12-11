/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import DivisionByX.Powers.PowerFluxCriterion

/-!
# The obstruction at the exceptional degrees, intrinsically (Corollary 5.7)

For `T` continuous and homogeneous of degree `1 − m`, the obstruction of
`exists_homogeneous_mem_divX_iff` (`DivisionByX.Existence.MomentObstruction`) is the single moment
`⟨(E + m)S₀, χ⟩ = −⟨S₀, Eχ⟩`. Since `Eχ` vanishes near the origin, `Eχ = r²ψ` with
`ψ = Eχ/r²` a test function, and `⟨S₀, r²ψ⟩ = ⟨r²S₀, ψ⟩ = −⟨xT, ψ⟩`. So a homogeneous solution
of `xS = T` of degree `−m` exists iff `⟨xT, ψ⟩ = 0`, a condition on `T` alone
(`exists_homogeneous_mem_divX_iff_flux`). At degree `1 − m − j₀` the moments of order `j₀` give
`⟨x^β xT, ψ⟩ = 0` for `|β| = j₀` (`exists_homogeneous_mem_divX_iff_flux_pow`), and likewise for
`r²` (`exists_homogeneous_mem_divNormSq_iff_flux_pow`). These are the case `n = 1` of Corollary 6.4
(`exists_homogeneous_vecMulD_iterate_iff_flux`, `exists_homogeneous_normSqMulD_iterate_iff_flux` in
`DivisionByX.Powers.PowerFluxCriterion`).

* `fluxTest` — the test function `ψ = Eχ/r²`;
* `coordMul_fluxTest_eq` — off the origin `xⱼψ = ωⱼ∂_rχ`, so that `⟨xT, ψ⟩ = Σⱼ eⱼ⟨T, ωⱼ∂_rχ⟩`
  is a flux of `T`.
-/

@[expose] public section

open scoped Distributions

namespace DivisionByX

open CliffordAnalysis ClassicalAnalysis

variable {m : ℕ}

variable (m) in
/-- **The flux test function** `ψ = Eχ/r²` (`Eχ = 0` where the auxiliary bump is nonzero). -/
noncomputable def fluxTest : 𝓓(euclideanOpens m, ℝ) :=
  fluxTestPow m 1

/-- **The intrinsic obstruction at every exceptional degree** (`m ≥ 1`): for `T` continuous and
homogeneous of degree `k = 1 − m − j₀`, `xS = T` has a continuous solution homogeneous of degree
`k − 1` iff `⟨x^β xT, ψ⟩ = 0` for every `|β| = j₀`, with the fixed test function `ψ = Eχ/r²`.
Corollary 6.4 with `n = 1`. -/
theorem exists_homogeneous_mem_divX_iff_flux_pow (hm : 0 < m) (j₀ : ℕ) {T : CliffordDist m}
    (hTc : IsContinuousD T) (hT : IsHomogeneousD (1 - m - j₀) T) :
    (∃ S ∈ divX T, IsContinuousD S ∧ IsHomogeneousD (1 - m - j₀ - 1) S) ↔
      ∀ β : Fin m → ℕ, ∑ j, β j = j₀ → coordMulPowD β (vecMulD T) (fluxTest m) = 0 := by
  have h := exists_homogeneous_vecMulD_iterate_iff_flux hm 1 j₀ hTc (by rwa [Nat.cast_one])
  simp only [Nat.cast_one, Function.iterate_one] at h
  exact h

/-- **The intrinsic obstruction** (`m ≥ 1`): for `T` continuous and homogeneous of degree `1 − m`,
`xS = T` has a continuous solution homogeneous of degree `−m` iff `⟨xT, ψ⟩ = 0`, with the fixed
test function `ψ = Eχ/r²`. The case `j₀ = 0` of `exists_homogeneous_mem_divX_iff_flux_pow`. -/
theorem exists_homogeneous_mem_divX_iff_flux (hm : 0 < m) {T : CliffordDist m}
    (hTc : IsContinuousD T) (hT : IsHomogeneousD (1 - m) T) :
    (∃ S ∈ divX T, IsContinuousD S ∧ IsHomogeneousD (-(m : ℂ)) S) ↔
      vecMulD T (fluxTest m) = 0 := by
  have h := exists_homogeneous_mem_divX_iff_flux_pow hm 0 hTc (by simpa using hT)
  rw [Nat.cast_zero, sub_zero, show (1 : ℂ) - m - 1 = -(m : ℂ) by ring] at h
  rw [h]
  constructor
  · intro h0
    simpa [coordMulPowD] using h0 0 (by simp)
  · intro h0 β hβ
    obtain rfl : β = 0 := funext fun j => (Finset.sum_eq_zero_iff.1 hβ) j (Finset.mem_univ j)
    simpa [coordMulPowD] using h0

/-- **The intrinsic obstruction for `r²` at every exceptional degree** (`m ≥ 1`): for `T` continuous
and homogeneous of degree `k = 2 − m − j₀`, `r²S = T` has a continuous solution homogeneous of
degree `k − 2` iff `⟨x^β T, ψ⟩ = 0` for every `|β| = j₀`, with `ψ = Eχ/r²`. Corollary 6.4 with
`n = 1`. -/
theorem exists_homogeneous_mem_divNormSq_iff_flux_pow (hm : 0 < m) (j₀ : ℕ)
    {T : CliffordDist m} (hTc : IsContinuousD T) (hT : IsHomogeneousD (2 - m - j₀) T) :
    (∃ S ∈ divNormSq T, IsContinuousD S ∧ IsHomogeneousD (2 - m - j₀ - 2) S) ↔
      ∀ β : Fin m → ℕ, ∑ j, β j = j₀ → coordMulPowD β T (fluxTest m) = 0 := by
  have h := exists_homogeneous_normSqMulD_iterate_iff_flux hm 1 j₀ hTc
    (by rwa [Nat.cast_one, mul_one])
  simp only [Nat.cast_one, mul_one, Function.iterate_one] at h
  exact h

/-- **The flux form of `x_jψ`** (`y ≠ 0`): `y_jψ(y) = ω_j ∂_rχ(y)`, with `ω = y/r`,
`r = √(r²)` and `∂_rχ = Σᵢ ωᵢ ∂ᵢχ`; so `⟨xT, ψ⟩ = Σⱼ eⱼ⟨T, ωⱼ∂_rχ⟩`. -/
theorem coordMul_fluxTest_eq (j : Fin m) {y : EuclideanPoint m} (hy : y ≠ 0) :
    testCoordMul m j (fluxTest m) y = (y j / √(rSq y)) *
      ∑ i, (y i / √(rSq y)) * fderiv ℝ (⇑(originBumpTest m)) y (Pi.single i 1) := by
  have hr : 0 < rSq y := by
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hy
    exact lt_of_lt_of_le (mul_self_pos.2 hk) (Finset.single_le_sum
      (f := fun k => y k * y k) (fun i _ => mul_self_nonneg (y i)) (Finset.mem_univ k))
  have hsum : fderiv ℝ (⇑(originBumpTest m)) y y =
      ∑ i, y i * fderiv ℝ (⇑(originBumpTest m)) y (Pi.single i 1) := by
    have e : y = ∑ i, y i • (Pi.single i (1 : ℝ) : EuclideanPoint m) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    have key := congrArg (fderiv ℝ (⇑(originBumpTest m)) y) e
    rw [key, map_sum]
    simp only [map_smul, smul_eq_mul]
  rw [coe_testCoordMul]
  change y j * fluxTestPow m 1 y = _
  rw [fluxTestPow_apply, pow_one]
  by_cases h1 : ‖y‖ < 1
  · rw [testEulerAt_originBump_eq_zero h1, fderiv_originBump_eq_zero h1]
    simp
  · have h0 := innerBump_eq_zero h1
    rw [testEulerAt_apply, h0, add_zero, sub_zero, hsum, Finset.sum_mul, Finset.mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
    rw [Real.sq_sqrt hr.le]

end DivisionByX
