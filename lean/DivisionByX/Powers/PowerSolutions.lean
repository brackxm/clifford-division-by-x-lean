/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import DivisionByX.Kernel.PointMultiplication
import DivisionByX.Kernel.HomogeneousPoint
import DivisionByX.Powers.NullSolutions
import DivisionByX.Tempered.FourierReading
import DivisionByX.Tempered.Solutions

/-!
# Division by powers of `x` and of `r²`

The note's results for `x` and `r² = −x²` extend to every power; the null-solutions are in
`DivisionByX.Powers.NullSolutions`.

* `exists_isContinuousD_vecMulD_iterate_eq`, `exists_isContinuousD_normSqMulD_iterate_eq`,
  `exists_isContinuousD_vecMulD_iterate_eq_iff`, `exists_isContinuousD_normSqMulD_iterate_eq_iff`
  — for continuous `T`, `xⁿS = T` and `r^{2n}S = T` have continuous solutions (by iterating,
  `exists_iterate_eq_of_forall_exists`), and all of them are one plus a null-solution;
* `subsingleton_vecMulD_iterate_isHomogeneousD`, `subsingleton_normSqMulD_iterate_isHomogeneousD`
  — for `m ≥ 1`, the homogeneous `x⁻ⁿT` (`r^{−2n}T`) is unique off these degrees
  (`subsingleton_isHomogeneousD_of_pointD_kernel`, for any operator with a point kernel);
* `subsingleton_vecMulD_iterate_isHomogeneousD_iff`,
  `subsingleton_normSqMulD_iterate_isHomogeneousD_iff` — for `m ≥ 2`, `n ≥ 1`, the homogeneous
  `x⁻ⁿT` (degree `μ − n`) is unique exactly for `μ ∉ {n − m − j}`, the homogeneous `r^{−2n}T`
  (degree `μ − 2n`) exactly for `μ ∉ {2n − m − j}`; the witnesses are the `W^jδ`;
* `exists_isTemperedD_vecMulD_iterate_eq_and_isTemperedD`,
  `exists_isTemperedD_normSqMulD_iterate_eq_and_isTemperedD` — for tempered `T`, `xⁿS = T` and
  `r^{2n}S = T` have tempered solutions, and every continuous solution is tempered.
-/

@[expose] public section

open Filter Topology
open scoped Distributions ContDiff

namespace DivisionByX

open CliffordAnalysis ClassicalAnalysis

variable {m : ℕ}

/-! ## Existence -/

/-- A property `P` with a `P`-solution of `fS = T` for every `P`-distribution `T` has one of
`fᵏS = T`. -/
theorem exists_iterate_eq_of_forall_exists {P : CliffordDist m → Prop}
    {f : CliffordDist m → CliffordDist m}
    (h : ∀ T, P T → ∃ S, P S ∧ f S = T) (k : ℕ) {T : CliffordDist m} (hT : P T) :
    ∃ S, P S ∧ f^[k] S = T := by
  induction k generalizing T with
  | zero => exact ⟨T, hT, rfl⟩
  | succ k ih =>
    obtain ⟨S₁, h₁, e₁⟩ := h T hT
    obtain ⟨S, hS, e⟩ := ih h₁
    exact ⟨S, hS, by rw [Function.iterate_succ_apply', e, e₁]⟩

/-- **`xᵏS = T` has a continuous solution** (`m ≥ 1`, `T` continuous). -/
theorem exists_isContinuousD_vecMulD_iterate_eq (hm : 0 < m) (k : ℕ) {T : CliffordDist m}
    (hT : IsContinuousD T) : ∃ S, IsContinuousD S ∧ vecMulD^[k] S = T :=
  exists_iterate_eq_of_forall_exists (fun _ hT => (exists_isContinuousD_mem_divX hm hT).imp
    fun _ h => ⟨h.2, mem_divX.1 h.1⟩) k hT

/-- **`r^{2k}S = T` has a continuous solution** (`m ≥ 1`, `T` continuous). -/
theorem exists_isContinuousD_normSqMulD_iterate_eq (hm : 0 < m) (k : ℕ) {T : CliffordDist m}
    (hT : IsContinuousD T) : ∃ S, IsContinuousD S ∧ normSqMulD^[k] S = T :=
  exists_iterate_eq_of_forall_exists (fun _ hT => exists_isContinuousD_normSqMulD_eq hm hT) k hT

/-- **Homogeneous uniqueness, for an operator with a point kernel**: if `L` is additive and its
continuous null-solutions are `P(∇)δ`'s, `LS = T` has at most one continuous solution homogeneous
of a degree `ν ∉ {−m − j}`. -/
private theorem subsingleton_isHomogeneousD_of_pointD_kernel {L : CliffordDist m → CliffordDist m}
    {K : ((Fin m → ℕ) → ComplexClifford m) → Prop} (hL : ∀ A B, L (A - B) = L A - L B)
    (hker : ∀ {S}, IsContinuousD S →
      (L S = 0 ↔ ∃ (s : Finset (Fin m → ℕ)) (c : (Fin m → ℕ) → ComplexClifford m),
        (∀ β ∉ s, c β = 0) ∧ K c ∧ S = pointD s c))
    {ν : ℂ} (hν : ∀ j : ℕ, ν ≠ -(m : ℂ) - j) (T : CliffordDist m) :
    {S | L S = T ∧ IsContinuousD S ∧ IsHomogeneousD ν S}.Subsingleton := by
  rintro S₁ ⟨h₁, hc₁, hh₁⟩ S₂ ⟨h₂, hc₂, hh₂⟩
  rw [← sub_eq_zero]
  obtain ⟨s, c, hc, -, hD⟩ := (hker (hc₁.sub hc₂)).1 (by rw [hL, h₁, h₂, sub_self])
  rw [hD]
  exact pointD_eq_zero_of_eulerD hc (hD ▸ hh₁.sub hh₂) hν

/-- **Uniqueness for `x⁻ᵏ` off `{k − m − j}`** (`m ≥ 1`): for `T` homogeneous of degree `μ` with
`μ ∉ {k − m − j : j ∈ ℕ}`, `xᵏS = T` has at most one continuous solution homogeneous of degree
`μ − k`. -/
theorem subsingleton_vecMulD_iterate_isHomogeneousD (hm : 0 < m) (k : ℕ) {μ : ℂ}
    (hμ : ∀ j : ℕ, μ ≠ k - m - j) (T : CliffordDist m) :
    {S | vecMulD^[k] S = T ∧ IsContinuousD S ∧ IsHomogeneousD (μ - k) S}.Subsingleton :=
  subsingleton_isHomogeneousD_of_pointD_kernel (iterate_map_sub vecMulD k)
    (vecMulD_iterate_eq_zero_iff hm k) (fun j h => hμ j (by linear_combination h)) T

/-- **Uniqueness for `r^{−2k}` off `{2k − m − j}`** (`m ≥ 1`). -/
theorem subsingleton_normSqMulD_iterate_isHomogeneousD (hm : 0 < m) (k : ℕ) {μ : ℂ}
    (hμ : ∀ j : ℕ, μ ≠ 2 * k - m - j) (T : CliffordDist m) :
    {S | normSqMulD^[k] S = T ∧ IsContinuousD S ∧ IsHomogeneousD (μ - 2 * k) S}.Subsingleton :=
  subsingleton_isHomogeneousD_of_pointD_kernel (iterate_map_sub normSqMulD k)
    (normSqMulD_iterate_eq_zero_iff hm k) (fun j h => hμ j (by linear_combination h)) T

/-- **Uniqueness for `x⁻ᵏ` holds exactly off `{k − m − j}`** (`m ≥ 2`, `k ≥ 1`). -/
theorem subsingleton_vecMulD_iterate_isHomogeneousD_iff (hm : 2 ≤ m) (k : ℕ) (hk : 0 < k)
    (μ : ℂ) :
    (∀ T : CliffordDist m,
      {S | vecMulD^[k] S = T ∧ IsContinuousD S ∧ IsHomogeneousD (μ - k) S}.Subsingleton) ↔
      ∀ j : ℕ, μ ≠ k - m - j := by
  refine ⟨fun h j hμ => ?_, fun hμ T => subsingleton_vecMulD_iterate_isHomogeneousD (by omega) k
    hμ T⟩
  obtain ⟨hx, -, hc, hh, hne⟩ := iterate_fueterStepD_pow_deltaD_eq_zero_and_ne_zero hm k j hk
  have hdeg : μ - k = -(m : ℂ) - j := by rw [hμ]; ring
  exact hne (h 0 ⟨hx, hc, by rw [hdeg]; exact hh⟩
    ⟨iterate_map_zero vecMulD k, isContinuousD_zero, by simp [IsHomogeneousD]⟩)

/-- **Uniqueness for `r^{−2k}` holds exactly off `{2k − m − j}`** (`m ≥ 2`, `k ≥ 1`). -/
theorem subsingleton_normSqMulD_iterate_isHomogeneousD_iff (hm : 2 ≤ m) (k : ℕ) (hk : 0 < k)
    (μ : ℂ) :
    (∀ T : CliffordDist m,
      {S | normSqMulD^[k] S = T ∧ IsContinuousD S ∧
        IsHomogeneousD (μ - 2 * k) S}.Subsingleton) ↔
      ∀ j : ℕ, μ ≠ 2 * k - m - j := by
  refine ⟨fun h j hμ => ?_, fun hμ T => subsingleton_normSqMulD_iterate_isHomogeneousD
    (by omega) k hμ T⟩
  obtain ⟨-, hr, hc, hh, hne⟩ := iterate_fueterStepD_pow_deltaD_eq_zero_and_ne_zero hm k j hk
  have hdeg : μ - 2 * k = -(m : ℂ) - j := by rw [hμ]; ring
  exact hne (h 0 ⟨hr, hc, by rw [hdeg]; exact hh⟩
    ⟨iterate_map_zero normSqMulD k, isContinuousD_zero, by simp [IsHomogeneousD]⟩)

/-- **All continuous solutions of `xᵏS = T`** (`m ≥ 1`, `T` continuous): there is one, `S₁`, and
the others are the `S₁ + P(∇)δ` with `∂_ξᵏP = 0`. -/
theorem exists_isContinuousD_vecMulD_iterate_eq_iff (hm : 0 < m) (k : ℕ) {T : CliffordDist m}
    (hT : IsContinuousD T) :
    ∃ S₁, IsContinuousD S₁ ∧ vecMulD^[k] S₁ = T ∧ ∀ S : CliffordDist m,
      (vecMulD^[k] S = T ∧ IsContinuousD S) ↔
        ∃ (s : Finset (Fin m → ℕ)) (c : (Fin m → ℕ) → ComplexClifford m),
          (∀ β ∉ s, c β = 0) ∧ diracXiCoeff^[k] c = 0 ∧ S = S₁ + pointD s c := by
  obtain ⟨S₁, hc₁, rfl⟩ := exists_isContinuousD_vecMulD_iterate_eq hm k hT
  exact ⟨S₁, hc₁, rfl,
    eq_and_isContinuousD_iff_of_pointD_kernel (iterate_map_sub vecMulD k)
      (vecMulD_iterate_eq_zero_iff hm k) hc₁⟩

/-- **All continuous solutions of `r^{2k}S = T`** (`m ≥ 1`, `T` continuous): the `S₁ + P(∇)δ`
with `Δ_ξᵏP = 0`. -/
theorem exists_isContinuousD_normSqMulD_iterate_eq_iff (hm : 0 < m) (k : ℕ)
    {T : CliffordDist m} (hT : IsContinuousD T) :
    ∃ S₁, IsContinuousD S₁ ∧ normSqMulD^[k] S₁ = T ∧ ∀ S : CliffordDist m,
      (normSqMulD^[k] S = T ∧ IsContinuousD S) ↔
        ∃ (s : Finset (Fin m → ℕ)) (c : (Fin m → ℕ) → ComplexClifford m),
          (∀ β ∉ s, c β = 0) ∧ lapXiCoeff^[k] c = 0 ∧ S = S₁ + pointD s c := by
  obtain ⟨S₁, hc₁, rfl⟩ := exists_isContinuousD_normSqMulD_iterate_eq hm k hT
  exact ⟨S₁, hc₁, rfl,
    eq_and_isContinuousD_iff_of_pointD_kernel (iterate_map_sub normSqMulD k)
      (normSqMulD_iterate_eq_zero_iff hm k)
      hc₁⟩

/-! ## Tempered solutions -/

/-- **`xᵏS = T` has a tempered solution, and every continuous solution is tempered**
(`m ≥ 1`, `T` tempered). -/
theorem exists_isTemperedD_vecMulD_iterate_eq_and_isTemperedD (hm : 0 < m) (k : ℕ)
    {T : CliffordDist m}
    (hT : IsTemperedD T) :
    (∃ S, IsTemperedD S ∧ vecMulD^[k] S = T) ∧
      ∀ S, vecMulD^[k] S = T → IsContinuousD S → IsTemperedD S := by
  have hex : ∃ S, IsTemperedD S ∧ vecMulD^[k] S = T :=
    exists_iterate_eq_of_forall_exists (fun _ hT => (exists_isTemperedD_mem_divX hm hT).imp
      fun _ h => ⟨h.1, mem_divX.1 h.2⟩) k hT
  exact ⟨hex, fun S hS hc => isTemperedD_of_pointD_kernel (iterate_map_sub vecMulD k)
    (vecMulD_iterate_eq_zero_iff hm k) hex hS hc⟩

/-- **`r^{2k}S = T` has a tempered solution, and every continuous solution is tempered**
(`m ≥ 1`, `T` tempered). -/
theorem exists_isTemperedD_normSqMulD_iterate_eq_and_isTemperedD (hm : 0 < m) (k : ℕ)
    {T : CliffordDist m}
    (hT : IsTemperedD T) :
    (∃ S, IsTemperedD S ∧ normSqMulD^[k] S = T) ∧
      ∀ S, normSqMulD^[k] S = T → IsContinuousD S → IsTemperedD S := by
  have hex : ∃ S, IsTemperedD S ∧ normSqMulD^[k] S = T :=
    exists_iterate_eq_of_forall_exists (fun _ hT => exists_isTemperedD_normSqMulD_eq hm hT) k hT
  exact ⟨hex, fun S hS hc => isTemperedD_of_pointD_kernel (iterate_map_sub normSqMulD k)
    (normSqMulD_iterate_eq_zero_iff hm k) hex hS hc⟩

end DivisionByX
