/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import DivisionByX.Kernel.PointMultiplication
import DivisionByX.Kernel.HomogeneousPoint

/-!
# The null-solutions of `xⁿ` and of `r^{2n}`

* `isVanishingOn_of_vecMulD_iterate`, `isVanishingOn_of_normSqMulD_iterate` — a distribution `S`
  with `xⁿS` (or `r^{2n}S`) supported at the origin is itself supported at the origin
  (`exists_testNormSqMul_eq_of_notMem`, `isVanishingOn_of_normSqMulD`: a test function vanishing
  near the origin is `r²ψ`);
* `sub_isVanishingOn_of_vecMulD_iterate_eq`, `sub_isVanishingOn_of_normSqMulD_iterate_eq` — hence
  two solutions of `xⁿS = T` (of `r^{2n}S = T`), linear and not necessarily continuous, agree on
  every test function vanishing near the origin;
* `vecMulD_iterate_pointD`, `normSqMulD_iterate_pointD` — `xⁿP(∇)δ = (−1)ⁿ(∂_ξⁿP)(∇)δ` and
  `r^{2n}P(∇)δ = (Δ_ξⁿP)(∇)δ`;
* `vecMulD_iterate_eq_zero_iff`, `normSqMulD_iterate_eq_zero_iff` — the continuous null-solutions
  of `xⁿ` are the `P(∇)δ` with `∂_ξⁿP = 0`, those of `r^{2n}` the `P(∇)δ` with `Δ_ξⁿP = 0`;
* `exists_eq_pointD` — a continuous distribution supported at the origin is a `P(∇)δ`;
* `iterate_fueterStepD_pow_deltaD_eq_zero_and_ne_zero` — `W^jδ` is a nonzero continuous
  null-solution of every `xⁿ` and every `r^{2n}`, `n ≥ 1`, homogeneous of degree `−m − j` (`m ≥ 2`);
* `vecMulD_iterate_eulerD`, `IsHomogeneousD.vecMulD_iterate` and their `r²` versions — `xⁿ`
  raises the degree by `n`, `r^{2n}` by `2n` (continuity along the iterates:
  `DivisionByX.Kernel.PredicateClosure`).
-/

@[expose] public section

open Filter Topology
open scoped Distributions ContDiff

namespace DivisionByX

open CliffordAnalysis ClassicalAnalysis

variable {m : ℕ}

/-! ## Support at the origin -/

/-- **A test function vanishing near the origin is `r²ψ` with `ψ` vanishing near the origin**
(`m ≥ 1`). -/
private theorem exists_testNormSqMul_eq_of_notMem (hm : 0 < m) {φ : 𝓓(euclideanOpens m, ℝ)}
    (hφ : (0 : EuclideanPoint m) ∉ tsupport φ) :
    ∃ ψ, testNormSqMul m ψ = φ ∧ (0 : EuclideanPoint m) ∉ tsupport ψ := by
  obtain ⟨ψ, hψ⟩ := exists_testNormSqMul_eq hφ
  refine ⟨ψ, hψ, ?_⟩
  have hev : ⇑φ =ᶠ[𝓝 0] 0 := notMem_tsupport_iff_eventuallyEq.1 hφ
  have hpt : ∀ y, φ y = (∑ k, y k * y k) * ψ y := fun y => by
    rw [← hψ, coe_testNormSqMul, normSqMul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hpunct : ∀ᶠ y in 𝓝 (0 : EuclideanPoint m), y ≠ 0 → ψ y = 0 :=
    hev.mono fun y hy hy0 => by
      have hq : (∑ k, y k * y k) ≠ 0 := fun h => hy0 ((sum_mul_self_eq_zero_iff y).1 h)
      have h1 := hpt y
      rw [hy, Pi.zero_apply] at h1
      exact (mul_eq_zero.1 h1.symm).resolve_left hq
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have h0 : ψ 0 = 0 := by
    have hc : Tendsto ψ (𝓝[≠] (0 : EuclideanPoint m)) (𝓝 (ψ 0)) :=
      ψ.contDiff.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hz : ∀ᶠ y in 𝓝[≠] (0 : EuclideanPoint m), ψ y = 0 := by
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds hpunct, self_mem_nhdsWithin]
        with y hy hy0 using hy hy0
    exact tendsto_nhds_unique hc (tendsto_const_nhds.congr' (hz.mono fun y hy => hy.symm))
  apply notMem_tsupport_iff_eventuallyEq.2
  filter_upwards [hpunct] with y hy
  by_cases hy0 : y = 0
  · subst hy0; exact h0
  · exact hy hy0

/-- If `r²T` vanishes away from the origin, so does `T` (`m ≥ 1`). -/
private theorem isVanishingOn_of_normSqMulD (hm : 0 < m) {T : CliffordDist m}
    (h : Distribution.IsVanishingOn (normSqMulD T) {0}ᶜ) :
    Distribution.IsVanishingOn T {0}ᶜ := fun φ hφ => by
  obtain ⟨ψ, rfl, hψ⟩ :=
    exists_testNormSqMul_eq_of_notMem hm (Set.subset_compl_singleton_iff.1 hφ)
  rw [← normSqMulD_apply_test]
  exact h ψ (Set.subset_compl_singleton_iff.2 hψ)

private theorem isVanishingOn_zero : Distribution.IsVanishingOn (0 : CliffordDist m) {0}ᶜ :=
  fun _ _ => rfl

/-- **`xᵏS` supported at the origin forces `S` supported at the origin** (`m ≥ 1`). -/
private theorem isVanishingOn_of_vecMulD_iterate (hm : 0 < m) (k : ℕ) {S : CliffordDist m}
    (h : Distribution.IsVanishingOn (vecMulD^[k] S) {0}ᶜ) :
    Distribution.IsVanishingOn S {0}ᶜ := by
  induction k generalizing S with
  | zero => simpa using h
  | succ k ih =>
    rw [Function.iterate_succ_apply] at h
    have h1 := ih h
    apply isVanishingOn_of_normSqMulD hm
    rw [normSqMulD_eq_neg_vecMulD_vecMulD]
    exact isVanishingOn_neg (isVanishingOn_vecMulD h1)

/-- **`r^{2k}S` supported at the origin forces `S` supported at the origin** (`m ≥ 1`). -/
private theorem isVanishingOn_of_normSqMulD_iterate (hm : 0 < m) (k : ℕ) {S : CliffordDist m}
    (h : Distribution.IsVanishingOn (normSqMulD^[k] S) {0}ᶜ) :
    Distribution.IsVanishingOn S {0}ᶜ := by
  induction k generalizing S with
  | zero => simpa using h
  | succ k ih =>
    rw [Function.iterate_succ_apply] at h
    exact isVanishingOn_of_normSqMulD hm (ih h)

/-- **Two solutions of `xⁿS = T` agree away from the origin** (`m ≥ 1`): linear and not
necessarily continuous, they differ by a distribution that vanishes on every test function
vanishing near the origin. -/
theorem sub_isVanishingOn_of_vecMulD_iterate_eq (hm : 0 < m) (n : ℕ) {T S₁ S₂ : CliffordDist m}
    (h₁ : vecMulD^[n] S₁ = T) (h₂ : vecMulD^[n] S₂ = T) :
    Distribution.IsVanishingOn (S₁ - S₂) {0}ᶜ :=
  isVanishingOn_of_vecMulD_iterate hm n
    (by rw [iterate_map_sub, h₁, h₂, sub_self]; exact isVanishingOn_zero)

/-- **Two solutions of `r^{2n}S = T` agree away from the origin** (`m ≥ 1`), linear and not
necessarily continuous. -/
theorem sub_isVanishingOn_of_normSqMulD_iterate_eq (hm : 0 < m) (n : ℕ)
    {T S₁ S₂ : CliffordDist m} (h₁ : normSqMulD^[n] S₁ = T) (h₂ : normSqMulD^[n] S₂ = T) :
    Distribution.IsVanishingOn (S₁ - S₂) {0}ᶜ :=
  isVanishingOn_of_normSqMulD_iterate hm n
    (by rw [iterate_map_sub, h₁, h₂, sub_self]; exact isVanishingOn_zero)

/-! ## Lemma 3.1, iterated -/

/-- **`xᵏP(∇)δ = (−1)ᵏ(∂_ξᵏP)(∇)δ`**. -/
private theorem vecMulD_iterate_pointD (k : ℕ) {s : Finset (Fin m → ℕ)}
    {c : (Fin m → ℕ) → ComplexClifford m} (hc : ∀ β ∉ s, c β = 0) :
    vecMulD^[k] (pointD s c) =
        ((-1 : ℂ) ^ k) • pointD (shiftOne^[k] s) (diracXiCoeff^[k] c) ∧
      ∀ β ∉ shiftOne^[k] s, (diracXiCoeff^[k] c) β = 0 := by
  induction k with
  | zero => simpa using hc
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [Function.iterate_succ_apply', h1, map_smul, vecMulD_pointD h2,
      Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ, mul_smul,
      neg_smul, one_smul, smul_neg]
    exact ⟨rfl, diracXiCoeff_eq_zero h2⟩

/-- **`r^{2k}P(∇)δ = (Δ_ξᵏP)(∇)δ`**. -/
private theorem normSqMulD_iterate_pointD (k : ℕ) {s : Finset (Fin m → ℕ)}
    {c : (Fin m → ℕ) → ComplexClifford m} (hc : ∀ β ∉ s, c β = 0) :
    normSqMulD^[k] (pointD s c) = pointD (shiftTwo^[k] s) (lapXiCoeff^[k] c) ∧
      ∀ β ∉ shiftTwo^[k] s, (lapXiCoeff^[k] c) β = 0 := by
  induction k with
  | zero => simpa using hc
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [Function.iterate_succ_apply', h1, normSqMulD_pointD h2, Function.iterate_succ_apply',
      Function.iterate_succ_apply']
    exact ⟨rfl, lapXiCoeff_eq_zero h2⟩

/-- A continuous distribution supported at the origin is some `P(∇)δ`. -/
private theorem exists_eq_pointD {S : CliffordDist m} (hS : IsContinuousD S)
    (hv : Distribution.IsVanishingOn S {0}ᶜ) :
    ∃ (s : Finset (Fin m → ℕ)) (c : (Fin m → ℕ) → ComplexClifford m),
      (∀ β ∉ s, c β = 0) ∧ S = pointD s c := by
  classical
  obtain ⟨s, c₀, hS'⟩ := exists_eq_sum_rmulD_coordDerivPowD_deltaD hS hv
  refine ⟨s, fun β => if β ∈ s then c₀ β else 0, fun β hβ => ite_eq_right hβ, ?_⟩
  rw [hS', pointD]
  exact Finset.sum_congr rfl fun β hβ => by simp [hβ]

/-! ## The null-solutions of `xᵏ` and of `r^{2k}` -/

/-- **The null-solutions of `xᵏ`** (`m ≥ 1`): a continuous `S` solves `xᵏS = 0` if and only if
`S = P(∇)δ` with `∂_ξᵏP = 0`. -/
theorem vecMulD_iterate_eq_zero_iff (hm : 0 < m) (k : ℕ) {S : CliffordDist m}
    (hS : IsContinuousD S) :
    vecMulD^[k] S = 0 ↔ ∃ (s : Finset (Fin m → ℕ)) (c : (Fin m → ℕ) → ComplexClifford m),
      (∀ β ∉ s, c β = 0) ∧ diracXiCoeff^[k] c = 0 ∧ S = pointD s c := by
  constructor
  · intro h
    obtain ⟨s, c, hc, rfl⟩ := exists_eq_pointD hS
      (isVanishingOn_of_vecMulD_iterate hm k (h ▸ isVanishingOn_zero))
    obtain ⟨h1, h2⟩ := vecMulD_iterate_pointD k hc
    rw [h1, smul_eq_zero] at h
    refine ⟨s, c, hc, ?_, rfl⟩
    rcases h with h | h
    · exact absurd h (pow_ne_zero _ (by norm_num))
    · exact (pointD_eq_zero_iff h2).1 h
  · rintro ⟨s, c, hc, hk, rfl⟩
    obtain ⟨h1, h2⟩ := vecMulD_iterate_pointD k hc
    rw [h1, (pointD_eq_zero_iff h2).2 hk, smul_zero]

/-- **The null-solutions of `r^{2k}`** (`m ≥ 1`): a continuous `S` solves `r^{2k}S = 0` if and
only if `S = P(∇)δ` with `Δ_ξᵏP = 0`. -/
theorem normSqMulD_iterate_eq_zero_iff (hm : 0 < m) (k : ℕ) {S : CliffordDist m}
    (hS : IsContinuousD S) :
    normSqMulD^[k] S = 0 ↔ ∃ (s : Finset (Fin m → ℕ)) (c : (Fin m → ℕ) → ComplexClifford m),
      (∀ β ∉ s, c β = 0) ∧ lapXiCoeff^[k] c = 0 ∧ S = pointD s c := by
  constructor
  · intro h
    obtain ⟨s, c, hc, rfl⟩ := exists_eq_pointD hS
      (isVanishingOn_of_normSqMulD_iterate hm k (h ▸ isVanishingOn_zero))
    obtain ⟨h1, h2⟩ := normSqMulD_iterate_pointD k hc
    rw [h1] at h
    exact ⟨s, c, hc, (pointD_eq_zero_iff h2).1 h, rfl⟩
  · rintro ⟨s, c, hc, hk, rfl⟩
    obtain ⟨h1, h2⟩ := normSqMulD_iterate_pointD k hc
    rw [h1, (pointD_eq_zero_iff h2).2 hk]

/-! ## Homogeneous solutions -/

/-- `W^jδ` is a nonzero continuous null-solution of every `xᵏ` and every `r^{2k}`, `k ≥ 1`,
homogeneous of degree `−m − j` (`m ≥ 2`). -/
theorem iterate_fueterStepD_pow_deltaD_eq_zero_and_ne_zero (hm : 2 ≤ m) (k j : ℕ) (hk : 0 < k) :
    let W := (fueterStepD (⟨0, by omega⟩ : Fin m) ⟨1, by omega⟩ ^ j) (deltaD m)
    vecMulD^[k] W = 0 ∧ normSqMulD^[k] W = 0 ∧ IsContinuousD W ∧
      IsHomogeneousD (-(m : ℂ) - j) W ∧ W ≠ 0 := by
  intro W
  have hx : vecMulD W = 0 := vecMulD_fueterStepD_pow_deltaD _ _ j
  have hr : normSqMulD W = 0 := normSqMulD_eq_zero_of_vecMulD_eq_zero hx
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  refine ⟨by rw [Function.iterate_succ_apply, hx, iterate_map_zero vecMulD],
    by rw [Function.iterate_succ_apply, hr, iterate_map_zero normSqMulD], ?_, ?_,
    fueterStepD_pow_deltaD_ne_zero _ _ (by simp [Fin.ext_iff]) j⟩
  · exact isContinuousD_deltaD.fueterStepD_pow _ _ j
  · rw [IsHomogeneousD, eulerD_fueterStepD_pow_deltaD]
    congr 1
    ring

/-! ## Homogeneity of the right-hand side -/

/-- **`xⁿ(ES) = E(xⁿS) − n xⁿS`**. -/
theorem vecMulD_iterate_eulerD (n : ℕ) (S : CliffordDist m) :
    vecMulD^[n] (eulerD S) = eulerD (vecMulD^[n] S) - (n : ℂ) • vecMulD^[n] S := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_sub, map_smul, vecMulD_eulerD,
      Function.iterate_succ_apply']
    push_cast
    module

/-- **`r^{2n}(ES) = E(r^{2n}S) − 2n r^{2n}S`**. -/
theorem normSqMulD_iterate_eulerD (n : ℕ) (S : CliffordDist m) :
    normSqMulD^[n] (eulerD S) =
      eulerD (normSqMulD^[n] S) - (2 * n : ℂ) • normSqMulD^[n] S := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_sub, map_smul, normSqMulD_eulerD,
      Function.iterate_succ_apply']
    push_cast
    module

/-- **`xᵏ` raises the degree by `k`**: if `S` is homogeneous of degree `ν`, then `xᵏS` is
homogeneous of degree `ν + k`. -/
theorem _root_.CliffordAnalysis.IsHomogeneousD.vecMulD_iterate {ν : ℂ} {S : CliffordDist m}
    (hS : IsHomogeneousD ν S) (k : ℕ) : IsHomogeneousD (ν + k) (vecMulD^[k] S) := by
  have h := vecMulD_iterate_eulerD k S
  rw [show eulerD S = ν • S from hS, linearMap_iterate_smul vecMulD] at h
  rw [IsHomogeneousD, add_smul]
  linear_combination (norm := module) -h

/-- **`r^{2k}` raises the degree by `2k`**. -/
theorem _root_.CliffordAnalysis.IsHomogeneousD.normSqMulD_iterate {ν : ℂ} {S : CliffordDist m}
    (hS : IsHomogeneousD ν S) (k : ℕ) : IsHomogeneousD (ν + 2 * k) (normSqMulD^[k] S) := by
  have h := normSqMulD_iterate_eulerD k S
  rw [show eulerD S = ν • S from hS, linearMap_iterate_smul normSqMulD] at h
  rw [IsHomogeneousD, add_smul]
  linear_combination (norm := module) -h

end DivisionByX
